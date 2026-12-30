import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {ι κ : Type} [Fintype ι] [Fintype κ]
def kaP (a : ι → ℚ_[p]) (c : ι → ℂ_[p]) : ℂ_[p] := ∑ i, a i • c i
omit [Fintype κ] in
theorem baseChange_mulVec_apply_eq_row_form (M : Matrix κ ι ℚ_[p]) (c : ι → ℂ_[p]) (k) : (bc M *ᵥ c) k = kaP (M k) c := by simp [kaP, mulVec, dotProduct, Algebra.smul_def]
theorem kaP_bc_mulVec (a : κ → ℚ_[p]) (M : Matrix κ ι ℚ_[p]) (c : ι → ℂ_[p]) : kaP a (bc M *ᵥ c) = kaP (a ᵥ* M) c := by
  simp only [kaP, baseChange_mulVec_apply_eq_row_form, vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm
variable [DecidableEq ι] [DecidableEq κ]
theorem rational_relation_mulVec_of_stable {Γ : Type} [Monoid Γ] [TopologicalSpace Γ] {χ w} {ν : Fam p Γ} (nt : IsNaturalTensorDerivation χ w ν) {r : Γ →* Matrix ι ι ℚ_[p]} {r' : Γ →* Matrix κ κ ℚ_[p]}
    (cr : Continuous r) (cr' : Continuous r') (S : (ι → ℂ_[p]) → (κ → ℂ_[p]) → Prop) (st : ∀ e c c', S c c' → S (bc (r e) *ᵥ c) (bc (r' e) *ᵥ c'))
    (a a') (h : ∀ c c', S c c' → kaP a c = kaP a' c') {c c'} (m : S c c') : kaP a (ν ι r *ᵥ c) = kaP a' (ν κ r' *ᵥ c') := by
  let R : Submodule ℚ_[p] ((ι → ℚ_[p]) × (κ → ℚ_[p])) :=
    { carrier := {a | ∀ c c', S c c' → kaP a.1 c = kaP a.2 c'}
      zero_mem' := fun _ _ _ => by simp [kaP]
      add_mem' := fun u v c c' m => by simpa [kaP, add_smul, Finset.sum_add_distrib] using congrArg₂ (· + ·) (u c c' m) (v c c' m)
      smul_mem' := fun t _ u c c' m => by simpa [kaP, mul_smul, Finset.smul_sum] using congrArg (t • ·) (u c c' m) }
  let b := Module.finBasis ℚ_[p] R
  let f (e : Γ) : R →ₗ[ℚ_[p]] R := ((r e).vecMulLinear.prodMap (r' e).vecMulLinear).restrict fun x u c c' m =>
    (kaP_bc_mulVec _ _ _).symm.trans ((u _ _ (st e c c' m)).trans (kaP_bc_mulVec _ _ _))
  let s : Γ →* Matrix _ _ ℚ_[p] :=
    { toFun e := (LinearMap.toMatrix b b (f e))ᵀ
      map_one' := by rw [show f 1 = .id from LinearMap.ext fun x => Subtype.ext (by simp [f])]; simp
      map_mul' e e' := by rw [show f (e * e') = f e' * f e from LinearMap.ext fun x => Subtype.ext (Prod.ext
        (show _ ᵥ* r _ = (_ ᵥ* r e) ᵥ* r e' by rw [map_mul, vecMul_vecMul]) (show _ ᵥ* r' _ = (_ ᵥ* r' e) ᵥ* r' e' by rw [map_mul, vecMul_vecMul])), LinearMap.toMatrix_mul, transpose_mul] }
  have se : ∀ e j, s e j = b.repr (f e (b j)) := fun e j => funext fun i => LinearMap.toMatrix_apply b b _ _ _
  have cs : Continuous s := continuous_matrix fun j i => by
    simp only [se]
    exact (b.coord i).continuous_of_finiteDimensional.comp
      (((continuous_const.matrix_vecMul cr).prodMk (continuous_const.matrix_vecMul cr')).subtype_mk _)
  have k : ∀ x : R, x.1.1 = b.repr x ᵥ* of (fun j => (b j).1.1) ∧ x.1.2 = b.repr x ᵥ* of fun j => (b j).1.2 := fun x => by
    have := congrArg Subtype.val (b.sum_repr x).symm
    rw [Submodule.coe_sum] at this
    rw [vecMul_eq_sum, vecMul_eq_sum]
    exact ⟨(congrArg Prod.fst this).trans Prod.fst_sum, (congrArg Prod.snd this).trans Prod.snd_sum⟩
  obtain ⟨k1, k2⟩ := k ⟨(a, a'), h⟩
  generalize b.repr ⟨(a, a'), h⟩ = x at k1 k2
  rw [show a = _ from k1, show a' = _ from k2, ← kaP_bc_mulVec, ← kaP_bc_mulVec, mulVec_mulVec, mulVec_mulVec,
    (nt.2 _ _ r s cr cs).1 (of fun j => (b j).1.1) (.of_forall fun e => funext fun j => (k (f e (b j))).1.trans (by rw [← se]; rfl)),
    (nt.2 _ _ r' s cr' cs).1 (of fun j => (b j).1.2) (.of_forall fun e => funext fun j => (k (f e (b j))).2.trans (by rw [← se]; rfl)), ← mulVec_mulVec, ← mulVec_mulVec]
  congr 2
  exact funext fun j => (baseChange_mulVec_apply_eq_row_form _ _ _).trans (((b j).2 _ _ m).trans (baseChange_mulVec_apply_eq_row_form _ _ _).symm)
def kaK (ρ : X.E →* Matrix ι ι ℚ_[p]) : X.E →* Matrix (ι × ι) (ι × ι) ℚ_[p] where
  toFun e := ρ e ⊗ₖ ρ e
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, mul_kronecker_mul]
def kaG (φ : ι → X.Q → ℚ_[p]) (c : ι × ι → ℂ_[p]) (x y : X.Q) : ℂ_[p] := kaP (fun i => φ i.1 x * φ i.2 y) c
variable {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]}
theorem continuous_tensor_square_rep (t : TransformsBy ρ φ) : Continuous (kaK ρ) := continuous_matrix fun i j => (t.1.matrix_elem i.1 j.1).mul (t.1.matrix_elem i.2 j.2)
theorem combination_baseChange_mulVec_eq_action (t : TransformsBy ρ φ) (e c q) : cb φ (bc (ρ e) *ᵥ c) q = cb φ c (X.κ e⁻¹ q) :=
  (kaP_bc_mulVec (φ · q) _ _).trans (congrArg (kaP · c) (funext fun i => by simp only [(t.2 i).2, vecMul, dotProduct, mul_comm]))
theorem tensor_combination_mulVec_eq_action (t : TransformsBy ρ φ) (e c x y) : kaG φ (bc (kaK ρ e) *ᵥ c) x y = kaG φ c (X.κ e⁻¹ x) (X.κ e⁻¹ y) :=
  (kaP_bc_mulVec _ _ _).trans (congrArg (kaP · c) (funext fun i => by
    simp only [(t.2 _).2, vecMul, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_comm _ _).trans (mul_mul_mul_comm _ _ _ _)))
omit [DecidableEq ι] in
theorem tensor_combination_of_pure_tensor (a b : ι → ℂ_[p]) (x y) : kaG φ (fun i => a i.1 * b i.2) x y = cb φ a x * cb φ b y := by
  simp only [kaG, kaP, cb, Fintype.sum_prod_type, Finset.sum_mul_sum, smul_mul_smul_comm]
omit [DecidableEq κ] in
theorem exists_tensor_combination_leibniz {w ν T} (nt : IsNaturalTensorDerivation X.χ w ν) (o : IsInducedOperator ν T) (t : TransformsBy ρ φ) {u v : κ → X.F} (h : ∀ k, (∃ a, u k = cb φ a) ∧ ∃ a, v k = cb φ a) :
    ∃ c, (kaG φ c = fun x y => ∑ k, u k x * v k y) ∧ kaG φ (ν _ (kaK ρ) *ᵥ c) = fun x y => ∑ k, (T (u k) x * v k y + u k x * T (v k) y) := by
  choose a ha using fun k => (h k).1
  choose b hb using fun k => (h k).2
  have s : ∀ (c : κ → ι × ι → ℂ_[p]) x y, kaG φ (∑ k, c k) x y = ∑ k, kaG φ (c k) x y := fun c x y => by
    simp only [kaG, kaP, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_comm
  refine ⟨∑ k, fun i => a k i.1 * b k i.2, funext₂ fun x y => by simp only [s, tensor_combination_of_pure_tensor, ha, hb], funext₂ fun x y => ?_⟩
  rw [mulVec_sum, s, (nt.2 _ _ ρ ρ t.1 t.1).2 (kaK ρ) fun _ => rfl]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ha, hb, o _ _ _ t, o _ _ _ t, ← tensor_combination_of_pure_tensor, ← tensor_combination_of_pure_tensor]
  refine .trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_add_distrib
  rw [← smul_add]
  congr 1
  rw [add_mulVec, Pi.add_apply]
  congr 1 <;> simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm]
theorem operator_apply_mul_eq_sum_leibniz (an : LogarithmConvergenceBounds) {w ν T} {O : Subgroup X.Q} {c} {κ : Type} [Fintype κ] {u v : κ → X.F} (nt : IsNaturalTensorDerivation X.χ w ν) (o : IsInducedOperator ν T) (oO : IsOpen (O : Set X.Q))
    (h : ∀ k, IsKilledByAugmentationPower O c (u k) ∧ IsKilledByAugmentationPower O c (v k)) (f) (hf : IsKilledByAugmentationPower O c f) (d : ∀ x y, f (x * y) = ∑ k, u k x * v k y) (x y) :
    T f (x * y) = ∑ k, (T (u k) x * v k y + u k x * T (v k) y) := by
  obtain ⟨_, ρ, φ, t, -, e, -⟩ := ((an p X).2 O c oO).2.2
  obtain ⟨c, c1, c2⟩ := exists_tensor_combination_leibniz nt o t fun k => ⟨e _ (h k).1, e _ (h k).2⟩
  obtain ⟨a, rfl⟩ := e f hf
  rw [o _ _ _ t, ← congrFun₂ c2]
  exact rational_relation_mulVec_of_stable nt t.1 (continuous_tensor_square_rep t) (fun a c => ∀ x y, cb φ a (x * y) = kaG φ c x y) (fun e a c m x y => by rw [combination_baseChange_mulVec_eq_action t, tensor_combination_mulVec_eq_action t, map_mul, m]) _ _
    (fun _ _ m => m x y) fun x y => c1 ▸ d x y
end ProPGrothendieck.SurfaceGroupOuterActions.B
