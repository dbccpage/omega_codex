import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Polynomial
open scoped Classical
section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable (F) in
def integerRootPolynomial₂ (l : Multiset ℤ) : F[X] := (l.map fun b : ℤ => X - C (b : F)).prod
theorem integerRootPolynomial_add (l l' : Multiset ℤ) : integerRootPolynomial₂ F (l + l') = integerRootPolynomial₂ F l * integerRootPolynomial₂ F l' := by simp only [integerRootPolynomial₂, Multiset.map_add, Multiset.prod_add]
theorem integerRootPolynomial_cons (b : ℤ) (l : Multiset ℤ) : integerRootPolynomial₂ F (b ::ₘ l) = integerRootPolynomial₂ F l * (X - C (b : F)) := by simp only [integerRootPolynomial₂, Multiset.map_cons, Multiset.prod_cons, mul_comm]
theorem isCoprime_integerRootPolynomial [CharZero F] (l l' : Multiset ℤ) (d : ∀ a ∈ l, ∀ b ∈ l', a ≠ b) : IsCoprime (integerRootPolynomial₂ F l) (integerRootPolynomial₂ F l') := by
  induction l using Multiset.induction_on with
  | empty => exact isCoprime_one_left
  | cons a l ih =>
    rw [integerRootPolynomial_cons]
    refine (ih fun x m => d x (Multiset.mem_cons_of_mem m)).mul_left ?_
    replace d := d a (Multiset.mem_cons_self ..)
    clear ih
    induction l' using Multiset.induction_on with
    | empty => exact isCoprime_one_right
    | cons b l' ih =>
      rw [integerRootPolynomial_cons]
      exact (ih fun x m => d x (Multiset.mem_cons_of_mem m)).mul_right
        (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Int.cast_injective.ne (d b (Multiset.mem_cons_self ..)))).isUnit)
variable {h : Module.End F V} {W : Submodule F V} (hW : W ≤ W.comap h)
include hW in
theorem aeval_mul_apply_mem {p : F[X]} {v : V} (m : aeval h p v ∈ W) (q : F[X]) : aeval h (q * p) v ∈ W := by
  rw [map_mul]; exact aeval_apply_smul_mem_of_le_comap m q h hW
def generalisedWeightSpaceMod (S : Set ℤ) : Submodule F V where
  carrier := {v | ∃ l : Multiset ℤ, (∀ b ∈ l, b ∈ S) ∧ aeval h (integerRootPolynomial₂ F l) v ∈ W}
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := fun c v ⟨l, a, b⟩ => ⟨l, a, by rw [map_smul]; exact W.smul_mem _ b⟩
  add_mem' := fun ⟨l, a, b⟩ ⟨l', a', b'⟩ => ⟨l + l', fun x m => (Multiset.mem_add.1 m).elim (a x) (a' x), by
    rw [map_add, integerRootPolynomial_add]; exact add_mem (mul_comm (integerRootPolynomial₂ F l') _ ▸ aeval_mul_apply_mem hW b _) (aeval_mul_apply_mem hW b' _)⟩
variable {hW} {S T : Set ℤ} {v : V}
theorem mem_generalisedWeightSpaceMod_of_mem (m : v ∈ W) : v ∈ generalisedWeightSpaceMod hW S := ⟨0, by simp, by simpa [integerRootPolynomial₂] using m⟩
theorem aeval_integerRootPolynomial_cons (l : Multiset ℤ) (b : ℤ) : aeval h (integerRootPolynomial₂ F (b ::ₘ l)) v = aeval h (integerRootPolynomial₂ F l) (h v - b • v) := by
  rw [integerRootPolynomial_cons, map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, Int.cast_smul_eq_zsmul]
theorem mem_generalisedWeightSpaceMod_of_sub_smul_mem {b : ℤ} (o : b ∈ S) (m : h v - b • v ∈ generalisedWeightSpaceMod hW S) : v ∈ generalisedWeightSpaceMod hW S :=
  m.elim fun l a => ⟨b ::ₘ l, fun x n => (Multiset.mem_cons.1 n).elim (· ▸ o) (a.1 x), by rw [aeval_integerRootPolynomial_cons]; exact a.2⟩
theorem generalisedWeightSpaceMod_induction (Q : V → Prop) (q0 : ∀ v ∈ W, Q v) (q1 : ∀ b ∈ S, ∀ v, h v - b • v ∈ generalisedWeightSpaceMod hW S → Q (h v - b • v) → Q v) (m : v ∈ generalisedWeightSpaceMod hW S) : Q v := by
  obtain ⟨l, a, b⟩ := m
  induction l using Multiset.induction_on generalizing v with
  | empty => exact q0 v (by simpa [integerRootPolynomial₂] using b)
  | cons x l ih =>
    rw [aeval_integerRootPolynomial_cons] at b
    have a' := fun y m => a y (Multiset.mem_cons_of_mem m)
    exact q1 x (a x (Multiset.mem_cons_self ..)) v ⟨l, a', b⟩ (ih a' b)
theorem generalisedWeightSpaceMod_mono {W' : Submodule F V} {hW' : W' ≤ W'.comap h} (a : W ≤ W') (s : S ⊆ T) : generalisedWeightSpaceMod hW S ≤ generalisedWeightSpaceMod hW' T := fun _ ⟨l, x, y⟩ => ⟨l, fun b m => s (x b m), a y⟩
theorem apply_mem_generalisedWeightSpaceMod_Ici_add_two (n : ℤ) (m : ℕ) (a : Module.End F V) (aW : W ≤ W.comap a) (z : ∀ v, (fun a => h * a - a * h - 2 • a)^[m] a v ∈ W) (o : v ∈ generalisedWeightSpaceMod hW (Set.Ici n)) :
    a v ∈ generalisedWeightSpaceMod hW (Set.Ici (n + 2)) := by
  induction m generalizing a v with
  | zero => exact mem_generalisedWeightSpaceMod_of_mem (z v)
  | succ m ih =>
    refine generalisedWeightSpaceMod_induction (S := Set.Ici n) (fun v => a v ∈ generalisedWeightSpaceMod hW (Set.Ici (n + 2))) (fun v o => mem_generalisedWeightSpaceMod_of_mem (aW o)) (fun b s v g q => mem_generalisedWeightSpaceMod_of_sub_smul_mem (b := b + 2) (Int.add_le_add_right (show n ≤ b from s) 2) ?_) o
    have := add_mem q (ih (h * a - a * h - 2 • a) (fun y o => Submodule.mem_comap.2 <| by
      simpa only [LinearMap.sub_apply, Module.End.mul_apply, two_smul, LinearMap.add_apply] using W.sub_mem (W.sub_mem (x := h (a y)) (y := a (h y)) (hW (aW o)) (aW (hW o))) (nsmul_mem (S := W) (x := a y) (aW o) 2)) z (mem_generalisedWeightSpaceMod_of_sub_smul_mem s g))
    convert this using 1
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, Module.End.mul_apply, add_smul, two_smul, LinearMap.add_apply]
    abel
variable [CharZero F]
theorem mem_of_mem_rootSubspace_disjoint (d : Disjoint S T) (m : v ∈ generalisedWeightSpaceMod hW S) (n : v ∈ generalisedWeightSpaceMod hW T) : v ∈ W := by
  obtain ⟨l, a, b⟩ := m
  obtain ⟨l', a', b'⟩ := n
  obtain ⟨p, q, e⟩ := isCoprime_integerRootPolynomial (F := F) l l' fun x m y n e => Set.disjoint_left.1 d (a x m) (e ▸ a' y n)
  have := add_mem (aeval_mul_apply_mem hW b p) (aeval_mul_apply_mem hW b' q)
  rwa [← LinearMap.add_apply, ← map_add, e, map_one] at this
theorem rootSubspace_le_sup_inter_compl (S T : Set ℤ) : generalisedWeightSpaceMod hW S ≤ generalisedWeightSpaceMod hW (S ∩ T) ⊔ generalisedWeightSpaceMod hW (S ∩ Tᶜ) := by
  rintro v ⟨l, a, b⟩
  obtain ⟨p, q, e⟩ := isCoprime_integerRootPolynomial (F := F) (l.filter (· ∉ T)) (l.filter (· ∈ T)) fun x m y n e => (Multiset.mem_filter.1 m).2 (e ▸ (Multiset.mem_filter.1 n).2)
  rw [← Multiset.filter_add_not (· ∈ T) l, integerRootPolynomial_add] at b
  refine Submodule.mem_sup.2 ⟨aeval h (p * _) v, ⟨l.filter (· ∈ T), fun x m => (Multiset.mem_filter.1 m).imp_left (a x), ?_⟩, aeval h (q * _) v,
    ⟨l.filter (· ∉ T), fun x m => (Multiset.mem_filter.1 m).imp_left (a x), ?_⟩, by rw [← LinearMap.add_apply, ← map_add, e, map_one]; rfl⟩
  · rw [← Module.End.mul_apply, ← map_mul, mul_left_comm]; exact aeval_mul_apply_mem hW b p
  · rw [← Module.End.mul_apply, ← map_mul, mul_left_comm, mul_comm (integerRootPolynomial₂ F (l.filter (· ∉ T)))]; exact aeval_mul_apply_mem hW b q
variable [FiniteDimensional F V] {r : ℕ} {w : Fin r → ℤ} (ch : h.charpoly = ∏ i, (X - C (w i : F)))
include ch
omit [CharZero F] in
theorem mem_rootSubspace (v : V) : v ∈ generalisedWeightSpaceMod (h := h) bot_le (Set.range w) := ⟨Finset.univ.val.map w, by simp, by
  rw [integerRootPolynomial₂, Multiset.map_map]
  change aeval h (∏ i, (X - C (w i : F))) v ∈ _
  rw [← ch, LinearMap.aeval_self_charpoly]; exact zero_mem _⟩
theorem finrank_generalisedWeightSpaceMod (S : Set ℤ) : Module.finrank F (generalisedWeightSpaceMod (h := h) bot_le S) ≤ Nat.card {i | w i ∈ S} := by
  have k : ∀ s : Finset ℤ, Module.finrank F (generalisedWeightSpaceMod (h := h) bot_le s) ≤ (Finset.univ.filter (w · ∈ s)).card := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (Submodule.finrank_mono (t := ⊥) fun v m => generalisedWeightSpaceMod_induction (· ∈ ⊥) (fun _ => id) (by simp) m).trans (by simp)
    | insert b s n ih =>
      have e : Module.finrank F (h.maxGenEigenspace b) = (Finset.univ.filter (w · = b)).card := by
        rw [LinearMap.finrank_maxGenEigenspace_eq, ch, ← count_roots, show ∏ i, (X - C (w i : F)) = ((Finset.univ.val.map fun i => (w i : F)).map fun a => X - C a).prod by rw [Multiset.map_map]; rfl,
          roots_multiset_prod_X_sub_C, Multiset.count_map]
        simp only [Int.cast_inj, eq_comm (a := b)]; rfl
      have l : generalisedWeightSpaceMod (h := h) bot_le (insert b s : Finset ℤ) ≤ h.maxGenEigenspace b ⊔ generalisedWeightSpaceMod (h := h) bot_le s := (rootSubspace_le_sup_inter_compl _ {b}).trans (sup_le_sup
        (fun v m => generalisedWeightSpaceMod_induction (· ∈ h.maxGenEigenspace b) (fun _ m => bot_le (a := h.maxGenEigenspace b) m) (by
          rintro _ ⟨-, rfl⟩ v - o
          obtain ⟨k, o⟩ := (Module.End.mem_maxGenEigenspace ..).1 o
          exact (Module.End.mem_maxGenEigenspace ..).2 ⟨k + 1, by rw [pow_succ, Module.End.mul_apply, ← o]; simp [Int.cast_smul_eq_zsmul]⟩) m)
        (generalisedWeightSpaceMod_mono le_rfl fun x m => (Finset.mem_insert.1 m.1).resolve_left m.2))
      refine (Submodule.finrank_mono l).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ((add_le_add e.le ih).trans_eq ?_))
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun i _ (a : w i = b) (c : w i ∈ s) => n (a ▸ c)), ← Finset.filter_or]
      simp only [Finset.mem_insert]
  refine (Submodule.finrank_mono fun v m => ?_).trans ((k ((Finset.univ.image w).filter (· ∈ S))).trans_eq ?_)
  · obtain ⟨x, a, y, b, rfl⟩ := Submodule.mem_sup.1 (rootSubspace_le_sup_inter_compl _ S (mem_rootSubspace ch v))
    obtain rfl : y = 0 := mem_of_mem_rootSubspace_disjoint disjoint_compl_right ((Submodule.add_mem_iff_right _ (generalisedWeightSpaceMod_mono le_rfl Set.inter_subset_right a)).1 m) (generalisedWeightSpaceMod_mono le_rfl Set.inter_subset_right b)
    rw [add_zero]
    exact generalisedWeightSpaceMod_mono le_rfl (fun z o => by simpa using o) a
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp
end
theorem finrank_le_card_of_approximation {R ι : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Fintype ι] {r : ℕ} (x : R) (k : ∀ d, (∀ c, x ^ c ∣ d) → d = 0) (N : Submodule R (Fin r → R))
    (a : ∀ c : ℕ, ∃ u : ι → Fin r → R, N ≤ Submodule.span R (Set.range u) ⊔ LinearMap.range (LinearMap.lsmul R _ (x ^ c))) : Module.finrank R N ≤ Fintype.card ι := by
  obtain ⟨n, bM, bN, f, d, e⟩ := N.smithNormalForm (Pi.basisFun R (Fin r))
  rw [Module.finrank_eq_card_basis bN]
  by_contra! l
  refine Finset.prod_ne_zero_iff.2 (fun i _ z => bN.ne_zero i (Subtype.ext (by rw [e, z, zero_smul]; rfl))) (k (∏ i, d i) fun c => ?_)
  obtain ⟨u, a⟩ := a c
  have : ∀ i, ∃ (t : ι → R) (y : Fin r → R), ∑ l, t l • u l + x ^ c • y = d i • bM (f i) := fun i => by
    obtain ⟨_, p, _, ⟨y, rfl⟩, o⟩ := Submodule.mem_sup.1 (a (bN i).2)
    obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 p
    exact ⟨t, y, o.trans (e i)⟩
  choose t y o using this
  let A : Matrix (Fin n) (Fin n) R := Matrix.of t * Matrix.of fun l i => bM.repr (u l) (f i)
  have z : A.det = 0 := by_contra fun z => l.not_ge ((Matrix.rank_of_det_ne_zero z).ge.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)))
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← Matrix.det_diagonal, ← map_zero (Ideal.Quotient.mk _), ← z, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i i'
  refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨bM.repr (y i) (f i'), ?_⟩)
  have := congrArg (bM.repr · (f i')) (o i)
  simp only [map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, bM.repr_self, Finsupp.single_apply, f.apply_eq_iff_eq] at this
  simp only [A, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
  rw [sub_eq_iff_eq_add', this]; simp
section
variable {F R V V₀ : Type} [Field F] [CommRing R] [AddCommGroup V] [Module R V]
theorem mem_sup_range_lsmul_pow (x : R) (U : Submodule R V) (Q : ℕ → V → Prop) (s : ∀ d v, Q (d + 1) v → ∃ u ∈ U, ∃ v', Q d v' ∧ v = u + x • v') (d : ℕ) (v : V) (q : Q d v) :
    v ∈ U ⊔ LinearMap.range (LinearMap.lsmul R V (x ^ d)) := by
  induction d generalizing v with
  | zero => exact Submodule.mem_sup_right ⟨v, by simp⟩
  | succ d ih =>
    obtain ⟨u, m, v', q', rfl⟩ := s d v q
    obtain ⟨y, a, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (ih v' q')
    exact Submodule.mem_sup.2 ⟨u + x • y, add_mem m (U.smul_mem _ a), _, ⟨z, rfl⟩, by simp [pow_succ', mul_smul, add_assoc]⟩
variable [CharZero F] [Algebra F R] [Module F V] [IsScalarTower F R V] [AddCommGroup V₀] [Module F V₀] [FiniteDimensional F V₀]
theorem integerRootPoly_main (x : R) (xi : ∀ v v' : V, x • v = x • v' → v = v') (π : V →ₗ[F] V₀) (ps : Function.Surjective π) (pk : ∀ v, π v = 0 ↔ ∃ e, x • e = v) (h : Module.End F V) (f : Module.End F V₀)
    (hp : ∀ v, π (h v) = f (π v)) (j : ℕ) (hx : ∀ v, h (x • v) = x • (h v - j • v)) (ft : ∀ v, v ∈ generalisedWeightSpaceMod (h := f) bot_le Set.univ) (ν : Module.End R V) (c k : ℕ)
    (z : ∃ m, ∀ v, ∃ e, x ^ (c + 1) • e = (fun a => h * a - a * h - 2 • a)^[m] (ν.restrictScalars F) v) :
    ∃ u : Fin (Module.finrank F (generalisedWeightSpaceMod (h := f) bot_le (Set.Iio (-k)))) ⊕ Fin (Module.finrank F (generalisedWeightSpaceMod (h := f) bot_le (Set.Ici k))) → V,
      LinearMap.range (ν ^ k) ≤ Submodule.span R (Set.range u) ⊔ LinearMap.range (LinearMap.lsmul R V (x ^ (c + 1))) := by
  let W : ℕ → Submodule F V := fun d => (LinearMap.range (LinearMap.lsmul R V (x ^ d))).restrictScalars F
  have w : ∀ d v, v ∈ W (d + 1) ↔ ∃ e ∈ W d, x • e = v := fun d v => ⟨fun ⟨e, o⟩ => ⟨_, ⟨e, rfl⟩, by simpa [pow_succ', mul_smul] using o⟩,
    fun ⟨_, ⟨e, rfl⟩, o⟩ => ⟨e, by simpa [pow_succ', mul_smul] using o⟩⟩
  have hW : ∀ d, W d ≤ (W d).comap h := fun d => by
    induction d with
    | zero => exact fun v _ => ⟨h v, by simp⟩
    | succ d ih =>
      intro v m
      obtain ⟨e, n, rfl⟩ := (w d v).1 m
      exact (w d _).2 ⟨_, (W d).sub_mem (x := h e) (ih n) (nsmul_mem n j), (hx e).symm⟩
  have hb : ∀ (b : ℤ) v, h (x • v) - b • x • v = x • (h v - (b + j) • v) := fun b v => by rw [hx, smul_comm b, ← smul_sub, add_smul, natCast_zsmul, sub_sub, add_comm]
  have red : ∀ d S v, v ∈ generalisedWeightSpaceMod (hW (d + 1)) S → π v ∈ generalisedWeightSpaceMod (h := f) bot_le S := fun d S v => generalisedWeightSpaceMod_induction (π · ∈ generalisedWeightSpaceMod (h := f) bot_le S)
    (fun v m => mem_generalisedWeightSpaceMod_of_mem ((pk v).2 (((w d v).1 m).imp fun _ => And.right))) fun b s v _ q => mem_generalisedWeightSpaceMod_of_sub_smul_mem s (by rwa [map_sub, hp, map_zsmul] at q)
  have top : ∀ d v, v ∈ generalisedWeightSpaceMod (hW d) Set.univ := fun d => by
    induction d with
    | zero => exact fun v => mem_generalisedWeightSpaceMod_of_mem ⟨v, by simp⟩
    | succ d ih =>
      refine fun v => generalisedWeightSpaceMod_induction (fun y => ∀ v, π v = y → v ∈ generalisedWeightSpaceMod (hW (d + 1)) Set.univ) (fun y m v o => ?_)
        (fun b s y _ q v o => mem_generalisedWeightSpaceMod_of_sub_smul_mem s (q _ (by rw [map_sub, hp, map_zsmul, o]))) (ft (π v)) v rfl
      obtain ⟨e, rfl⟩ := (pk v).1 (o.trans m)
      exact generalisedWeightSpaceMod_induction (x • · ∈ generalisedWeightSpaceMod (hW (d + 1)) Set.univ) (fun v m => mem_generalisedWeightSpaceMod_of_mem ((w d _).2 ⟨v, m, rfl⟩)) (fun b _ v _ q => mem_generalisedWeightSpaceMod_of_sub_smul_mem (b := b - j) trivial (by rwa [hb, sub_add_cancel])) (ih e)
  have div : ∀ d n v, x • v ∈ generalisedWeightSpaceMod (hW (d + 1)) (Set.Ici n) → v ∈ generalisedWeightSpaceMod (hW d) (Set.Ici n) := fun d n v m =>
    generalisedWeightSpaceMod_induction (fun y => ∀ v, x • v = y → v ∈ generalisedWeightSpaceMod (hW d) (Set.Ici n)) (fun y m v o => ((w d y).1 m).elim fun e a => mem_generalisedWeightSpaceMod_of_mem (xi e v (a.2.trans o.symm) ▸ a.1))
      (fun b s y _ q v o => mem_generalisedWeightSpaceMod_of_sub_smul_mem (b := b + j) (show n ≤ _ by have : n ≤ b := s; omega) (q _ (by rw [← hb, o]))) m v rfl
  have lift : ∀ S, ∃ u : Fin (Module.finrank F (generalisedWeightSpaceMod (h := f) bot_le S)) → V, (∀ i, u i ∈ generalisedWeightSpaceMod (hW (c + 1)) S) ∧ ∀ v, π v ∈ generalisedWeightSpaceMod (h := f) bot_le S → ∃ y ∈ Submodule.span F (Set.range u), ∃ e, x • e = v - y := fun S => by
    have : ∀ y : generalisedWeightSpaceMod (h := f) bot_le S, ∃ v ∈ generalisedWeightSpaceMod (hW (c + 1)) S, π v = y := fun y => by
      obtain ⟨v, o⟩ := ps y
      obtain ⟨a, m, b, n, rfl⟩ := Submodule.mem_sup.1 (rootSubspace_le_sup_inter_compl _ S (top (c + 1) v))
      rw [Set.univ_inter] at m n
      rw [map_add] at o
      have : π b = 0 := mem_of_mem_rootSubspace_disjoint disjoint_compl_right ((Submodule.add_mem_iff_right _ (red c _ _ m)).1 (o ▸ y.2)) (red c _ _ n)
      exact ⟨a, m, by rwa [this, add_zero] at o⟩
    choose g a b using this
    let B := Module.finBasis F (generalisedWeightSpaceMod (h := f) bot_le S)
    refine ⟨g ∘ B, fun _ => a _, fun v m => ⟨∑ i, B.repr ⟨_, m⟩ i • g (B i), Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), (pk _).1 ?_⟩⟩
    have := congrArg Subtype.val (B.sum_repr ⟨_, m⟩)
    simp only [map_sub, map_sum, map_smul, b, sub_eq_zero]
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using this.symm
  obtain ⟨u, u1, u2⟩ := lift (Set.Iio (-k))
  obtain ⟨u', u1', u2'⟩ := lift (Set.Ici k)
  obtain ⟨m, z⟩ := z
  have nk : ∀ (i : ℕ) n v, v ∈ generalisedWeightSpaceMod (hW (c + 1)) (Set.Ici n) → (ν ^ i) v ∈ generalisedWeightSpaceMod (hW (c + 1)) (Set.Ici (n + 2 * i)) := fun i n v o => by
    induction i with
    | zero => simpa using o
    | succ i ih =>
      have := apply_mem_generalisedWeightSpaceMod_Ici_add_two _ m (ν.restrictScalars F) (by rintro _ ⟨e, rfl⟩; exact ⟨ν e, (map_smul ν _ _).symm⟩) z ih
      rw [pow_succ', Nat.cast_succ, mul_add, ← add_assoc, mul_one]; exact this
  have an : ∀ {d e}, d ≤ e → W e ≤ W d := fun l => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le l
    rintro _ ⟨y, rfl⟩
    exact ⟨x ^ t • y, by simp only [LinearMap.lsmul_apply, pow_add, mul_smul]⟩
  refine ⟨Sum.elim ((ν ^ k) ∘ u) u', LinearMap.range_le_iff_comap.2 (top_unique fun v _ => SetLike.le_def.1 (sup_le le_rfl ?_) (mem_sup_range_lsmul_pow x _ (fun _ _ => True) (fun _ v _ => ?_) (c + 1) v trivial))⟩
  · rintro _ ⟨e, rfl⟩; exact Submodule.mem_sup_right ⟨(ν ^ k) e, (map_smul (ν ^ k) _ _).symm⟩
  obtain ⟨a, o, b, n, rfl⟩ := Submodule.mem_sup.1 (rootSubspace_le_sup_inter_compl _ (Set.Ici (-k)) (top (c + 1) v))
  rw [Set.univ_inter] at o n
  obtain ⟨y, s, e, q⟩ := u2 b (red c _ _ (Set.compl_Ici (a := -(k : ℤ)) ▸ n))
  refine ⟨a + y, add_mem ?_ (Submodule.span_le.2 ?_ (Submodule.span_subset_span F R _ s)), e, trivial, by rw [q]; abel⟩
  · refine mem_sup_range_lsmul_pow x _ (fun d v => d ≤ c + 1 ∧ v ∈ generalisedWeightSpaceMod (hW d) (Set.Ici k)) (fun d v ⟨l, g⟩ => ?_) (c + 1) _ ⟨le_rfl, by convert nk k _ a o using 3; ring⟩
    obtain ⟨y, s, e, q⟩ := u2' v (red d _ _ g)
    refine ⟨y, Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩) (Submodule.span_subset_span F R _ s), e, ⟨by omega, div d _ e ?_⟩, by rw [q]; abel⟩
    rw [q]
    exact sub_mem g (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact generalisedWeightSpaceMod_mono (an l) le_rfl (u1' i)) s)
  · rintro _ ⟨i, rfl⟩; exact Submodule.mem_sup_left (Submodule.subset_span ⟨.inl i, rfl⟩)
end
theorem ranksBoundedByWeights_holds : RanksBoundedByWeights := by
  intro F _ _ r j k h H ν w hh ch z
  let f := (H.map PowerSeries.constantCoeff).mulVecLin
  have cf : f.charpoly = ∏ i, (X - C (w i : F)) := (Matrix.charpoly_mulVecLin _).trans ch
  let π : (Fin r → PowerSeries F) →ₗ[F] Fin r → F := (PowerSeries.coeff 0).compLeft _
  have pa : ∀ v i, π v i = PowerSeries.constantCoeff (v i) := fun v i => PowerSeries.coeff_zero_eq_constantCoeff_apply _
  have dv : ∀ (a : PowerSeries F) (v : Fin r → PowerSeries F), (∀ i, a ∣ v i) ↔ ∃ e, a • e = v := fun a v =>
    ⟨fun o => by choose e o using o; exact ⟨e, funext fun i => (o i).symm⟩, by rintro ⟨e, rfl⟩ i; exact ⟨e i, rfl⟩⟩
  have pw : (ν ^ k).mulVecLin = (ν.mulVecLin : Module.End _ _) ^ k := by
    clear z; induction k with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih => rw [pow_succ, pow_succ, Matrix.mulVecLin_mul, ih]; rfl
  refine (finrank_le_card_of_approximation PowerSeries.X (fun d o => PowerSeries.ext fun n => PowerSeries.X_pow_dvd_iff.1 (o (n + 1)) n n.lt_succ_self) _ fun c =>
    (integerRootPoly_main PowerSeries.X (fun v v' o => smul_right_injective _ PowerSeries.X_ne_zero o) π (fun y => ⟨fun i => PowerSeries.C (y i), funext fun i => by simp [pa]⟩)
      (fun v => by rw [← dv]; simp only [funext_iff, pa, PowerSeries.X_dvd_iff, Pi.zero_apply]) h f (fun v => funext fun i => ?_) j (fun v => funext fun i => ?_)
      (fun v => generalisedWeightSpaceMod_mono le_rfl (Set.subset_univ _) (mem_rootSubspace cf v)) ν.mulVecLin c k ((z (c + 1)).imp fun m o v => (dv _ _).1 (o v))).imp fun u o => ?_).trans ?_
  · simp [pa, hh, f, Matrix.mulVec, dotProduct]
  · simp only [hh, Matrix.mulVec_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Derivation.leibniz, PowerSeries.derivative_X]
    rw [nsmul_eq_mul]; ring
  · rw [pw]
    refine o.trans (sup_le_sup_left ?_ _)
    rintro _ ⟨y, rfl⟩
    exact ⟨(PowerSeries.X : PowerSeries F) • y, by simp only [LinearMap.lsmul_apply, pow_succ, mul_smul]⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact add_le_add (finrank_generalisedWeightSpaceMod cf _) (finrank_generalisedWeightSpaceMod cf _)
end ProPGrothendieck.VirtuallySolubleAction
