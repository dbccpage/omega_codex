import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.RationalRelations

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open scoped Kronecker
open ProPGrothendieck.SurfaceGroupOuterActions.B (kaP baseChange_mulVec_apply_eq_row_form kaP_bc_mulVec rational_relation_mulVec_of_stable)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def kaK (ρ : X.E →* Matrix ι ι ℚ_[p]) : X.E →* Matrix (ι × ι) (ι × ι) ℚ_[p] where
  toFun e := ρ e ⊗ₖ ρ e
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, mul_kronecker_mul]
def kaG (φ : ι → X.Q → ℚ_[p]) (c : ι × ι → ℂ_[p]) (x y : X.Q) : ℂ_[p] := kaP (fun i => φ i.1 x * φ i.2 y) c
variable {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]}
theorem continuous_tensorSquare_rep (t : TransformsBy₂ ρ φ) : Continuous (kaK ρ) := continuous_matrix fun i j => (t.1.matrix_elem i.1 j.1).mul (t.1.matrix_elem i.2 j.2)
theorem combination_rep_mulVec_eq_action_inv (t : TransformsBy₂ ρ φ) (e c q) : cb φ (bc (ρ e) *ᵥ c) q = cb φ c (X.κ e⁻¹ q) :=
  (kaP_bc_mulVec (φ · q) _ _).trans (congrArg (kaP · c) (funext fun i => by simp only [(t.2 i).2, vecMul, dotProduct, mul_comm]))
theorem tensorCombination_rep_mulVec (t : TransformsBy₂ ρ φ) (e c x y) : kaG φ (bc (kaK ρ e) *ᵥ c) x y = kaG φ c (X.κ e⁻¹ x) (X.κ e⁻¹ y) :=
  (kaP_bc_mulVec _ _ _).trans (congrArg (kaP · c) (funext fun i => by
    simp only [(t.2 _).2, vecMul, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_comm _ _).trans (mul_mul_mul_comm _ _ _ _)))
omit [DecidableEq ι] in
theorem tensorCombination_mul_eq_mul (a b : ι → ℂ_[p]) (x y) : kaG φ (fun i => a i.1 * b i.2) x y = cb φ a x * cb φ b y := by
  simp only [kaG, kaP, cb, Fintype.sum_prod_type, Finset.sum_mul_sum, smul_mul_smul_comm]
omit [DecidableEq κ] in
theorem exists_tensorCombination_leibniz {w ν T} (nt : IsNaturalTensorDerivation X.χ w ν) (o : IsOperatorOfFamily ν T) (t : TransformsBy₂ ρ φ) {u v : κ → X.F} (h : ∀ k, (∃ a, u k = cb φ a) ∧ ∃ a, v k = cb φ a) :
    ∃ c, (kaG φ c = fun x y => ∑ k, u k x * v k y) ∧ kaG φ (ν _ (kaK ρ) *ᵥ c) = fun x y => ∑ k, (T (u k) x * v k y + u k x * T (v k) y) := by
  choose a ha using fun k => (h k).1
  choose b hb using fun k => (h k).2
  have s : ∀ (c : κ → ι × ι → ℂ_[p]) x y, kaG φ (∑ k, c k) x y = ∑ k, kaG φ (c k) x y := fun c x y => by
    simp only [kaG, kaP, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_comm
  refine ⟨∑ k, fun i => a k i.1 * b k i.2, funext₂ fun x y => by simp only [s, tensorCombination_mul_eq_mul, ha, hb], funext₂ fun x y => ?_⟩
  rw [mulVec_sum, s, (nt.2 _ _ ρ ρ t.1 t.1).2 (kaK ρ) fun _ => rfl]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ha, hb, o _ _ _ t, o _ _ _ t, ← tensorCombination_mul_eq_mul, ← tensorCombination_mul_eq_mul]
  refine .trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_add_distrib
  rw [← smul_add]
  congr 1
  rw [add_mulVec, Pi.add_apply]
  congr 1 <;> simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm]
theorem coderivation_apply_mul_eq_sum (an : LogarithmConvergenceBounds₂) {w ν T} {O : Subgroup X.Q} {c} {κ : Type} [Fintype κ] {u v : κ → X.F} (nt : IsNaturalTensorDerivation X.χ w ν) (o : IsOperatorOfFamily ν T) (oO : IsOpen (O : Set X.Q))
    (h : ∀ k, IsKilledByIteratedDifferences O c (u k) ∧ IsKilledByIteratedDifferences O c (v k)) (f) (hf : IsKilledByIteratedDifferences O c f) (d : ∀ x y, f (x * y) = ∑ k, u k x * v k y) (x y) :
    T f (x * y) = ∑ k, (T (u k) x * v k y + u k x * T (v k) y) := by
  obtain ⟨_, ρ, φ, t, -, e, -⟩ := ((an p X).2 O c oO).2.2
  obtain ⟨c, c1, c2⟩ := exists_tensorCombination_leibniz nt o t fun k => ⟨e _ (h k).1, e _ (h k).2⟩
  obtain ⟨a, rfl⟩ := e f hf
  rw [o _ _ _ t, ← congrFun₂ c2]
  exact rational_relation_mulVec_of_stable nt t.1 (continuous_tensorSquare_rep t) (fun a c => ∀ x y, cb φ a (x * y) = kaG φ c x y) (fun e a c m x y => by rw [combination_rep_mulVec_eq_action_inv t, tensorCombination_rep_mulVec t, map_mul, m]) _ _
    (fun _ _ m => m x y) fun x y => c1 ▸ d x y
end ProPGrothendieck.SurfaceGroupOuterActions.K
