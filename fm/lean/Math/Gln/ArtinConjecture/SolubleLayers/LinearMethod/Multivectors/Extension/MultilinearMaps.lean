import Mathlib
noncomputable section
namespace ArtinSoluble.L.Multivectors.MultivectorExtension
open Function Submodule
variable {ι R A : Type} [CommRing R] [AddCommGroup A] [Module R A] {M P X : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [Fintype ι] [DecidableEq ι]

theorem pi_induction {Q : (∀ i, X i) → Prop} (S : ∀ i, Set (X i)) (y : ∀ i, X i) (base : ∀ x, (∀ i, x i ∈ S i) → Q x)
    (step : ∀ x i, (∀ a ∈ S i, Q (update x i a)) → Q (update x i (y i))) : Q y := by
  suffices ∀ (s : Finset ι) x, (∀ i ∈ s, x i = y i) → (∀ i ∉ s, x i ∈ S i) → Q x from this .univ y (fun _ _ => rfl) (by simp)
  intro s
  induction s using Finset.induction with
  | empty => exact fun x _ h => base x fun i => h i (by simp)
  | insert i s n ih =>
    intro x h k
    rw [← update_eq_self i x, h i (by simp)]
    refine step x i fun a ha => ih _ (fun j hj => ?_) fun j hj => ?_
    · rw [update_of_ne (ne_of_mem_of_not_mem hj n), h j (by simp [hj])]
    · rcases eq_or_ne j i with rfl | ne
      · simpa
      · rw [update_of_ne ne]; exact k j (by simp [hj, ne])

theorem eq_of_span {Z Z' : MultilinearMap R M A} (S : ∀ i, Set (M i)) (h : ∀ x, (∀ i, x i ∈ S i) → Z x = Z' x) {y : ∀ i, M i}
    (hy : ∀ i, y i ∈ span R (S i)) : Z y = Z' y :=
  pi_induction (Q := fun y => Z y = Z' y) S y h fun x i k => LinearMap.eqOn_span (f := Z.toLinearMap x i) (g := Z'.toLinearMap x i) k (hy i)

theorem ext_of_span {Z Z' : MultilinearMap R M A} (q : ∀ i, X i → M i) (sp : ∀ i, span R (.range (q i)) = ⊤)
    (h : ∀ x : ∀ i, X i, Z (fun i => q i (x i)) = Z' fun i => q i (x i)) : Z = Z' :=
  MultilinearMap.ext fun y => eq_of_span (fun i => .range (q i)) (fun x k => by choose a e using k; simpa only [e] using h a) fun i => by simp [sp]

theorem exists_descend (Z : MultilinearMap R P A) (q : ∀ i, P i →ₗ[R] M i) (hq : ∀ i, Surjective (q i))
    (h : ∀ x i, q i (x i) = 0 → Z x = 0) : ∃ Z' : MultilinearMap R M A, ∀ x : ∀ i, P i, Z' (fun i => q i (x i)) = Z x := by
  have key (x y : ∀ i, P i) : (∀ i, q i (x i) = q i (y i)) → Z x = Z y := fun e => by
    refine pi_induction (Q := fun x => Z x = Z y) (fun i => {y i}) x (fun x h => congrArg Z (funext h)) fun w i k => ?_
    rw [← k _ rfl, ← sub_eq_zero, ← Z.map_update_sub]
    exact h _ i (by simp [e])
  choose s hs using hq
  have up (x : ∀ i, M i) (i a b) (e : q i b = a) : Z (fun j => s j (update x i a j)) = Z (update (fun j => s j (x j)) i b) :=
    key _ _ fun j => by rcases eq_or_ne j i with rfl | ne <;> simp [*]
  refine ⟨.mk' (fun x => Z fun i => s i (x i)) (fun x i a b => ?_) fun x i c a => ?_, fun x => key _ _ fun i => hs _ _⟩
  · rw [up x i a _ (hs _ _), up x i b _ (hs _ _), up x i _ (s i a + s i b) (by simp [hs]), Z.map_update_add]
  · rw [up x i a _ (hs _ _), up x i _ (c • s i a) (by simp [hs]), Z.map_update_smul]

theorem exists_of_rel (F : (∀ i, X i) → A) (q : ∀ i, X i → M i) (sp : ∀ i, span R (.range (q i)) = ⊤)
    (h : ∀ x i (c : X i →₀ R), c.linearCombination R (q i) = 0 → c.linearCombination R (fun a => F (update x i a)) = 0) :
    ∃ Z : MultilinearMap R M A, ∀ x, Z (fun i => q i (x i)) = F x := by
  obtain ⟨Z, e⟩ : ∃ Z : MultilinearMap R (fun i => X i →₀ R) A, ∀ x, Z (fun i => .single (x i) 1) = F x := by
    let b := Basis.piTensorProduct fun i => Finsupp.basisSingleOne (R := R) (ι := X i)
    refine ⟨(b.constr R F).compMultilinearMap (PiTensorProduct.tprod R), fun x => .trans ?_ (b.constr_basis R F x)⟩
    rw [Basis.piTensorProduct_apply]; rfl
  refine (exists_descend Z (fun i => Finsupp.linearCombination R (q i))
    (fun i => by rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, sp]) fun y i k => ?_).imp fun Z' k x => by
      simpa [e] using k fun i => .single (x i) 1
  rcases isEmpty_or_nonempty (X i) with _ | ⟨⟨a₀⟩⟩
  · exact Z.map_coord_zero i (Subsingleton.elim _ _)
  refine eq_of_span (Z' := 0) (fun j => if j = i then {y j} else .range (Finsupp.basisSingleOne (R := R))) (fun w hw => ?_) fun j => by
    split_ifs; exacts [mem_span_singleton_self _, Module.Basis.mem_span _ _]
  have this (j) : ∃ a, j ≠ i → .single a 1 = w j := by
    rcases eq_or_ne j i with rfl | ne
    · exact ⟨a₀, by simp⟩
    · simpa [ne] using hw j
  choose x hx using this
  have : Z.toLinearMap w i = Finsupp.linearCombination R fun a => F (update x i a) := Finsupp.basisSingleOne.ext fun a => by
    simp only [Finsupp.coe_basisSingleOne, MultilinearMap.toLinearMap_apply, Finsupp.linearCombination_single, one_smul, ← e]
    exact congrArg Z (funext fun j => by rcases eq_or_ne j i with rfl | ne; exacts [by simp, by simp [ne, hx]])
  simpa [← this, ← show w i = y i by simpa using hw i] using h x i _ k

theorem exists_of_linear (F : (∀ i, X i) → A) (q : ∀ i, X i → M i) (sp : ∀ i, span R (.range (q i)) = ⊤)
    (h : ∀ x i, ∃ l : M i →ₗ[R] A, ∀ a, F (update x i a) = l (q i a)) : ∃ Z : MultilinearMap R M A, ∀ x, Z (fun i => q i (x i)) = F x :=
  exists_of_rel F q sp fun x i c k => by
    obtain ⟨l, e⟩ := h x i
    rw [funext e, ← l.map_zero, ← k, Finsupp.apply_linearCombination]; rfl

theorem alt_of_span (Z : MultilinearMap R M A) (S : ∀ i, Set (M i)) (sp : ∀ i, span R (S i) = ⊤) {a b : ι} (ne : a ≠ b)
    (e : M a →ₗ[R] M b) (he : ∀ u ∈ S a, e u ∈ S b) (add : ∀ u ∈ S a, ∀ v ∈ S a, u + v ∈ S a)
    (h : ∀ x, (∀ i, x i ∈ S i) → e (x a) = x b → Z x = 0) (x) (hx : e (x a) = x b) : Z x = 0 := by
  have one (y : ∀ i, M i) (m : y a ∈ S a) (k : e (y a) = y b) : Z y = 0 := by
    refine eq_of_span (Z' := 0) (fun j => if j = a ∨ j = b then {y j} else S j) (fun w hw => ?_) fun j => by
      split_ifs; exacts [mem_span_singleton_self _, by simp [sp]]
    have ha : w a = y a := by simpa using hw a
    have hb : w b = y b := by simpa using hw b
    refine h w (fun j => ?_) (by rw [ha, hb, k])
    by_cases c : j = a ∨ j = b
    · rcases c with rfl | rfl
      exacts [ha ▸ m, hb ▸ k ▸ he _ m]
    · simpa only [if_neg c] using hw j
  let B : M a →ₗ[R] M a →ₗ[R] A := .mk₂ R (fun u v => Z (update (update x a u) b (e v))) (by simp [update_comm ne])
    (by simp [update_comm ne]) (by simp) (by simp)
  have d (u) (m : u ∈ S a) : B u u = 0 := one _ (by simpa [ne]) (by simp [ne])
  suffices ∀ u ∈ span R (S a), B u u = 0 by simpa [B, hx] using this (x a) (by simp [sp])
  clear_value B
  have s : B + B.flip = 0 := LinearMap.ext_on (sp a) fun u hu => LinearMap.ext_on (sp a) fun v hv => by
    simpa [d u hu, d v hv] using d _ (add u hu v hv)
  intro u hu
  induction hu using span_induction with
  | mem u m => exact d u m
  | zero => simp
  | add u v _ _ hu hv => simpa [hu, hv] using LinearMap.congr_fun₂ s u v
  | smul c u _ hu => simp [hu]

section Forms
variable {k E : Type} [CommRing k] [Algebra k R] [AddCommGroup E] [Module k E] [Module k A] [IsScalarTower k R A]

def Reps (T : Set E) (forms : Set (E →ₗ[k] R)) (f : (E →ₗ[k] R) → R) {n : ℕ} (r : Fin n → R) (t : Fin n → E) : Prop :=
  (∀ j, t j ∈ T) ∧ ∀ ℓ ∈ forms, f ℓ = ∑ j, r j * ℓ (t j)

theorem exists_transfer [Module.Free R A] {E J : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    {N : ∀ i, J i → Type} [∀ i j, AddCommGroup (N i j)] [∀ i j, Module R (N i j)] (L : MultilinearMap k E A) (T : ∀ i, Set (E i))
    (forms : ∀ i, Set (E i →ₗ[k] R)) (z : ∀ i, (E i →ₗ[k] R) → MultilinearMap R (N i) R)
    (hL : ∀ t : ∀ i, E i, (∀ i, t i ∈ T i) → ∀ i (l : A →ₗ[R] R), l.restrictScalars k ∘ₗ L.toLinearMap t i ∈ forms i)
    (hz : ∀ i x, ∃ (n : ℕ) (r : Fin n → R) (t : _), Reps (T i) (forms i) (z i · x) r t) :
    ∃ Z : MultilinearMap R (fun a : Σ i, J i => N a.1 a.2) A, ∀ x, (∀ i, (∀ ℓ ∈ forms i, z i ℓ (x ⟨i, ·⟩) = 0) → Z x = 0) ∧
      ∀ (g : ι → R) (n : ι → ℕ) (r : ∀ i, Fin (n i) → R) (t : ∀ i, Fin (n i) → E i),
        (∀ i, Reps (T i) (forms i) (fun ℓ => g i * z i ℓ (x ⟨i, ·⟩)) (r i) (t i)) →
        (∏ i, g i) • Z x = ∑ j : ∀ i, Fin (n i), (∏ i, r i (j i)) • L fun i => t i (j i) := by
  let ev (i) (t : T i) (ℓ : forms i) : R := ℓ.1 t
  let Q (i) := span R (.range (ev i))
  let q (i) (t : T i) : Q i := ⟨ev i t, subset_span ⟨t, rfl⟩⟩
  obtain ⟨Z, hZ⟩ := exists_of_rel (R := R) (M := fun i => Q i) (fun t : ∀ i, T i => L (t ·)) q
    (fun i => (span_range_subtype_eq_top_iff _ _).2 rfl) fun t i c e => (Module.forall_dual_apply_eq_zero_iff R _).1 fun l => by
      have := congrArg (·.1 ⟨_, hL (t ·) (fun i => (t i).2) i l⟩) e
      simpa [Finsupp.linearCombination_apply, Finsupp.sum, q, ev, apply_update fun i (a : T i) => a.1] using this
  let y (i) : MultilinearMap R (N i) (Q i) := (MultilinearMap.pi fun ℓ : forms i => z i ℓ).codRestrict _ fun x => by
    obtain ⟨n, r, t, m, e⟩ := hz i x
    convert (∑ j, r j • q i ⟨_, m j⟩).2 using 1
    exact funext fun ℓ => by simpa [q, ev] using e ℓ ℓ.2
  refine ⟨Z.compMultilinearMap y, fun x => ⟨fun i h => Z.map_coord_zero i (Subtype.ext (funext fun ℓ => h ℓ ℓ.2)), fun g n r t h => ?_⟩⟩
  have e (i) : g i • y i (Sigma.curry x i) = ∑ j, r i j • q i ⟨_, (h i).1 j⟩ :=
    Subtype.ext (funext fun ℓ => ((h i).2 ℓ ℓ.2).trans (by simp [q, ev]))
  rw [MultilinearMap.compMultilinearMap_apply, ← Z.map_smul_univ, funext e, Z.map_sum]
  simp only [Z.map_smul_univ, hZ]

end Forms
end ArtinSoluble.L.Multivectors.MultivectorExtension
