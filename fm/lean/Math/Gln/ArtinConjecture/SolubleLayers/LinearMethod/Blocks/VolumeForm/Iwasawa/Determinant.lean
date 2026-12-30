import Mathlib
noncomputable section
namespace ArtinSoluble.L.Blk.IwAux
open Function
open scoped Matrix
variable {E R S Z H : Type} [Fintype E] [DecidableEq E] [CommRing R] [CommRing S] [AddCommGroup Z] [Module R Z] [AddCommGroup H] [Module R H]

def rows (t : Option E → R) (a : E → Option E → R) : Matrix (Option E) (Option E) R := .of (Option.elim' t a)
lemma elim_update {X : Type} (t x : X) (a : E → X) (i) : Option.elim' t (update a i x) = update (Option.elim' t a) (some i) x := by
  funext j; cases j <;> simp [update_apply]
def tail (W : Z [⋀^Option E]→ₗ[R] H) (t : Z) : Z [⋀^E]→ₗ[R] H :=
  ⟨.mk' (fun a => W (Option.elim' t a)) (by simp [elim_update]) (by simp [elim_update]),
    fun _ i j e n => W.map_eq_zero_of_eq _ (i := some i) (j := some j) e (by simpa)⟩

lemma cross {r : Option E → R} {a} (h : ∀ i, r ⬝ᵥ a i = 0) (t t') : r ⬝ᵥ t * (rows t' a).det = r ⬝ᵥ t' * (rows t a).det := by
  have e := congrArg (r ⬝ᵥ ·) ((rows t' a)ᵀ.mulVec_cramer t)
  simp only [Matrix.dotProduct_mulVec, dotProduct_smul] at e
  rw [show r ᵥ* (rows t' a)ᵀ = Pi.single none (r ⬝ᵥ t') from funext (Option.forall.2 ⟨by simp; rfl, fun i => by simp; exact h i⟩), single_dotProduct,
    Matrix.cramer_transpose_apply, show (rows t' a).updateRow none t = rows t a by ext (_ | _) <;> simp [rows]] at e
  rw [e, mul_comm, smul_eq_mul, Matrix.det_transpose]

lemma det_pair {r : Option E → R} {a} (h : ∀ i, r ⬝ᵥ a i = 0) (t u) :
    (rows r u).det * (rows t a).det = r ⬝ᵥ t * (Matrix.of fun i j => u i ⬝ᵥ a j).det := by
  rw [← (rows t a).det_transpose, ← Matrix.det_mul, ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0, 0} E).symm]
  trans (Matrix.fromBlocks (.of fun i j => u i ⬝ᵥ a j) (.of fun i (_ : Unit) => u i ⬝ᵥ t) 0 (.of fun (_ _ : Unit) => r ⬝ᵥ t)).det
  · congr 1; ext (i | i) (j | j); exacts [rfl, rfl, h j, rfl]
  simp [mul_comm]

lemma mem_minors {G : Type} {r : Option E → R} {u : G → Option E → R} (h : Submodule.span R (insert r (.range u)) = ⊤) {J : Ideal R}
    (m : ∀ g : E → G, (rows r fun i => u (g i)).det ∈ J) (t) : r ⬝ᵥ t ∈ J := by
  have z : J.mkQ.compMultilinearMap (tail (Matrix.detRowAlternating (n := Option E) (R := R)) r).toMultilinearMap = 0 := by
    refine MultilinearMap.ext_of_span_eq_top (γ := fun _ => Option G) (g := fun _ => Option.elim' r u) (fun _ => by rw [Option.range_eq]; exact h) fun g => ?_
    refine (Submodule.Quotient.mk_eq_zero J (x := (rows r fun i => Option.elim' r u (g i)).det)).2 ?_
    by_cases! n : ∃ i, g i = none
    · obtain ⟨i, e⟩ := n; rw [Matrix.det_zero_of_row_eq (Option.some_ne_none i) (by ext; simp [rows, e])]; exact zero_mem _
    choose g' e using fun i => Option.ne_none_iff_exists'.1 (n i)
    simp only [e]; exact m g'
  refine J.sum_mem fun i _ => J.mul_mem_right _ ?_
  let a (j : E) : Option E → R := Pi.single (Equiv.swap none i (some j)) 1
  have o (j) : Pi.single i 1 ⬝ᵥ a j = 0 := by simp [a, Pi.single_apply, Equiv.swap_apply_eq_iff]
  have c := cross o (Pi.single i 1) r
  have d := det_pair o (Pi.single i 1) a
  rw [show (Matrix.of fun i j => a i ⬝ᵥ a j) = 1 by ext; simp [a, Pi.single_apply, Matrix.one_apply, eq_comm]] at d
  simp at c d
  have m := J.mul_mem_right (rows (Pi.single i 1) a).det ((Submodule.Quotient.mk_eq_zero J (x := (rows r a).det)).1 (DFunLike.congr_fun z a))
  rwa [c, mul_assoc, d, mul_one] at m

def Δ (t d : Option (Option E) → R) (a : E → Option (Option E) → R) : R := (rows t (Option.elim' d a)).det
lemma map_Δ (f : R →+* S) (t d) (a : E → _) : f (Δ t d a) = Δ (f ∘ t) (f ∘ d) fun i => f ∘ a i := by
  rw [Δ, Δ, f.map_det]; congr 1; ext (_ | _ | _) <;> rfl
lemma Δ_smul (c : R) (t d : Option (Option E) → R) (a : E → Option (Option E) → R) : Δ t d (fun i => c • a i) = c ^ Fintype.card E * Δ t d a :=
  ((tail (tail (Matrix.detRowAlternating (n := Option (Option E)) (R := R)) t) d).map_smul_univ (fun _ => c) a).trans (by rw [Finset.prod_const]; rfl)

lemma descend {π : Z →ₗ[R] H} (s : Surjective π) (W : Z [⋀^E]→ₗ[R] R) (h : ∀ z i, π (z i) = 0 → W z = 0) :
    ∃ V : H [⋀^E]→ₗ[R] R, ∀ z, V (π ∘ z) = W z := by
  obtain ⟨V, hV⟩ : ∃ V : (E → H) → R, ∀ z, V (π ∘ z) = W z := ⟨_, FactorsThrough.extend_apply (f := (π ∘ ·)) (g := W) (fun z y e => by
    rw [← sub_add_cancel z y, W.map_add_univ, Fintype.sum_eq_single ∅ fun s n => ?_, Finset.piecewise_empty]
    obtain ⟨i, m⟩ := Finset.nonempty_iff_ne_empty.2 n
    exact h _ i (by simpa [m, sub_eq_zero] using congrFun e i)) 0⟩
  refine ⟨⟨.mk' V ?_ ?_, fun x i j e n => ?_⟩, hV⟩
  · simp only [(s.comp_left (α := E)).forall, s.forall, ← map_add, ← comp_update, hV, W.map_update_add, implies_true]
  · simp only [(s.comp_left (α := E)).forall, s.forall, ← map_smul, ← comp_update, hV, W.map_update_smul, implies_true]
  rw [← W.map_eq_zero_of_eq (surjInv s ∘ x) (congrArg (surjInv s) e) n, ← hV]; simp [comp_def, surjInv_eq]

lemma exists_alt {π : Z →ₗ[R] H} (s : Surjective π) (c : Z →ₗ[R] Option (Option E) → R) {r d t} (ht : r ⬝ᵥ t = 1) (hd : r ⬝ᵥ d = 0) (hc : ∀ z, r ⬝ᵥ c z = 0)
    (h : ∀ z, π z = 0 → ∃ v : R, c z = v • d) : ∃ V : H [⋀^E]→ₗ[R] R, ∀ t z, r ⬝ᵥ t * V (π ∘ z) = Δ t d (c ∘ z) := by
  refine (descend s ((tail (tail Matrix.detRowAlternating t) d).compLinearMap c) fun z i e => ?_).imp fun V e t' z => ?_
  · obtain ⟨v, e⟩ := h _ e
    rw [AlternatingMap.compLinearMap_apply, ← update_eq_self i fun i => c (z i), e, AlternatingMap.map_update_smul]
    exact smul_eq_zero_of_right _ ((tail Matrix.detRowAlternating t).map_eq_zero_of_eq _ (i := none) (j := some i) (by simp) (by simp))
  rw [e]; exact (cross (a := Option.elim' d (c ∘ z)) (Option.forall.2 ⟨hd, fun _ => hc _⟩) t' t).trans (by rw [ht, one_mul]; rfl)

lemma exists_koszul [Nonempty E] {r d : Option (Option E) → R} (hd : r ⬝ᵥ d = 0) : ∃ (N : ℕ) (w : Fin N → E → Option (Option E) → R) (v : Fin N → R),
    (∀ s, (∀ i, r ⬝ᵥ w s i = 0) ∧ (∀ t, Δ t d (w s) = r ⬝ᵥ t * v s) ∧
      ∀ u, (Matrix.of fun i j => u i ⬝ᵥ Option.elim' d (w s) j).det = v s * (rows r u).det) ∧
    ∀ u t, u ⬝ᵥ d * r ⬝ᵥ t ∈ (Ideal.span (.range v)).radical := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := E))
  obtain ⟨N, ⟨q⟩⟩ := Finite.exists_equiv_fin (Option (Option E) × (E → Option (Option E)))
  replace q := q.symm
  obtain ⟨w, hw⟩ : ∃ w : Fin N → E → Option (Option E) → R, ∀ s i x, x ⬝ᵥ w s i = x ((q s).2 i) * r (q s).1 - x (q s).1 * r ((q s).2 i) :=
    ⟨fun s i => Pi.single ((q s).2 i) (r (q s).1) - Pi.single (q s).1 (r ((q s).2 i)), by simp⟩
  refine ⟨N, fun s i => r (q s).1 • w s i, fun s => r (q s).1 ^ n * Δ (Pi.single (q s).1 1) d (w s), fun s => ?_, fun u t => ?_⟩
  · have z : ∀ i, r ⬝ᵥ Option.elim' d (w s) i = 0 := Option.forall.2 ⟨hd, by simp [hw, mul_comm]⟩
    refine ⟨by simp [hw, mul_comm], fun t => ?_, fun u => ?_⟩
    · rw [Δ_smul, hn, mul_left_comm, Δ, Δ, cross z]; simp [pow_succ, mul_assoc]
    rw [mul_assoc, mul_comm (Δ ..), Δ, det_pair z]
    convert Matrix.det_mul_row (Option.elim' 1 fun _ => r (q s).1) (.of fun i j => u i ⬝ᵥ Option.elim' d (w s) j) using 1
    · congr 1; ext i (_ | j) <;> simp
    simp [hn, pow_succ, mul_assoc]
  rw [Ideal.radical_eq_sInf]; refine Ideal.mem_sInf.2 fun P ⟨le, pr⟩ => by_contra fun no => ?_
  obtain ⟨a, ha⟩ : ∃ a, r a ∉ P := not_forall.1 fun h => no (P.mul_mem_left _ (P.sum_mem fun i _ => P.mul_mem_right _ (h i)))
  have one {x y : Option (Option E) → R} {a} (m : x ⬝ᵥ y ∈ P) (n : x a ∉ P) (h : ∀ i ≠ a, y i ∈ P) (i) : y i ∈ P := by
    obtain rfl | e := eq_or_ne i a; swap; exact h i e
    rw [dotProduct, Fintype.sum_eq_add_sum_compl i, P.add_mem_iff_left (P.sum_mem fun j m => P.mul_mem_left _ (h j (by simpa using m)))] at m
    exact (pr.mem_or_mem m).resolve_left n
  obtain ⟨b, ne, hb⟩ : ∃ b ≠ a, d b ∉ P := by
    by_contra! h; exact no (P.mul_mem_right _ (P.sum_mem fun i _ => P.mul_mem_left _ (one (hd ▸ P.zero_mem) ha h i)))
  obtain ⟨c, hc⟩ : ∃ c : E → Option (Option E), ∀ j ≠ a, j ≠ b → ∃ i, c i = j :=
    have e : E ≃ ({a, b}ᶜ : Finset _) := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Finset.card_compl, Finset.card_pair ne.symm]; simp)
    ⟨fun i => e i, fun j x y => ⟨e.symm ⟨j, by simp [x, y]⟩, by simp⟩⟩
  obtain ⟨s, hs⟩ := q.surjective (a, c)
  have m := le (Ideal.subset_span ⟨s, rfl⟩); simp only [hs] at m
  have m := Ideal.Quotient.eq_zero_iff_mem.2 ((pr.mem_or_mem m).resolve_left (mt (pr.mem_of_pow_mem n) ha))
  rw [Δ, RingHom.map_det] at m
  obtain ⟨x, x0, e⟩ := Ideal.Quotient.mk_surjective.comp_left.exists.1 (Matrix.exists_mulVec_eq_zero_iff.2 m)
  have e (i) : Option.elim' (Pi.single a 1) (Option.elim' d (w s)) i ⬝ᵥ x ∈ P :=
    Ideal.Quotient.eq_zero_iff_mem.1 ((RingHom.map_dotProduct ..).trans (congrFun e i))
  have xa : x a ∈ P := by simpa using e none
  refine x0 (funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (one (x := d) (e (some none)) hb (fun j y => ?_) i))
  obtain rfl | x := eq_or_ne j a; exact xa
  obtain ⟨i, rfl⟩ := hc j x y
  have m : w s i ⬝ᵥ _ ∈ P := e (some (some i))
  rw [dotProduct_comm, hw, hs, P.sub_mem_iff_left (P.mul_mem_right _ xa)] at m
  exact (pr.mem_or_mem m).resolve_right ha
end ArtinSoluble.L.Blk.IwAux
