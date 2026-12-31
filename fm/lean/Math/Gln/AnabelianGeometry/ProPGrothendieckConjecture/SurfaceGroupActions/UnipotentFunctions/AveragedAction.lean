import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismExtensionTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.JordanDecomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.TransformationFormula
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom isZeroExtendedHom_dite mul_aeval_eq_aeval_mul_of_semiconj invariantHomomorphismsExtend_holds)
private theorem comb_mulVec_eq_comb_action_inv {p : ℕ} [Fact p.Prime] {X : Fr p} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} (t : TransformsBy₂ ρ φ) (e : X.E) (c : ι → ℂ_[p]) (x : X.Q) :
    cb φ (bc (ρ e) *ᵥ c) x = cb φ c (X.κ e⁻¹ x) := by
  simp only [cb, (t.2 _).2 e x, mulVec, dotProduct, map_apply, Finset.sum_smul, Finset.smul_sum, ← Algebra.smul_def, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]
theorem av_of_ha : LayerCohomologyBasis → AV := by
  classical
  intro ha p _ X g fu ι κ _ _ _ _ ρ φ N ρ' φ' O w Θ t m t' m' le nt q j
  obtain ⟨s, inj, su, z⟩ := ha.2 p X ι ρ φ N t m
  obtain ⟨nm, -, i1, cm⟩ := z g fu
  obtain ⟨-, inj', su', z'⟩ := ha.2 p X κ ρ' φ' O t' m'
  have i2 := (z' g fu).2.2.1
  have ho : ∀ k, IsZeroExtendedHom O (φ' k) := fun k => (m'.2.2 _).1 (Submodule.subset_span ⟨k, rfl⟩)
  have : Finite (X.Q ⧸ N) := N.quotient_finite_of_isOpen s.1
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (O ⧸ N.subgroupOf O)
  choose r hr using fun k => (Submodule.mem_span_range_iff_exists_fun ℚ_[p]).1 ((m.2.2 _).2 (isZeroExtendedHom_dite s.1 (h := fun x : N => φ' k x) ((ho k).1.comp continuous_subtype_val)
    fun u v => (ho k).2.2 _ (le u.2) _ (le v.2)))
  let R : Matrix ι κ ℚ_[p] := of fun i k => r k i
  have ex : ∀ c c', (∀ y ∈ N, cb φ c y = cb φ c' y) → c = c' := fun c c' e => inj (funext fun y => (em (y ∈ N)).elim (e y) fun n =>
    (((su _).1 ⟨c, rfl⟩).2.1 y n).trans (((su _).1 ⟨c', rfl⟩).2.1 y n).symm)
  have a : ∀ c, ∀ y ∈ N, cb φ (bc R *ᵥ c) y = cb φ' c y := fun c y n => by
    have : ∀ k, φ' k y = ∑ i, r k i * φ i y := fun k => by simpa [n] using (congrFun (hr k) y).symm
    simp only [cb, this, R, mulVec, dotProduct, map_apply, of_apply, Finset.sum_smul, Finset.smul_sum, ← Algebra.smul_def, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have b : ∀ e, bc R * bc (ρ' e) = bc (ρ e) * bc R := fun e => toLin'.injective (LinearMap.ext fun c => ex _ _ fun y n => by
    simp only [toLin'_apply, ← mulVec_mulVec]
    rw [a _ y n, comb_mulVec_eq_comb_action_inv t, comb_mulVec_eq_comb_action_inv t', a _ _ (s.2 _ y n)])
  have b' := (nt.2 κ ι ρ' ρ t'.1 t.1).1 R (.of_forall fun e => map_injective (algebraMap ℚ_[p] ℂ_[p]).injective (by simpa only [Matrix.map_mul] using b e))
  let P := ∑ x : O ⧸ N.subgroupOf O, bc (ρ (X.j (g x.out)))
  have v : ∀ y : O, bc (ρ (X.j (g y))) * P = P := fun y => by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (MulAction.toPerm y) _ _ fun x => ?_
    have := i1 _ (Subgroup.mem_subgroupOf.1 <| QuotientGroup.eq.1 ((MulAction.Quotient.coe_smul_out _ y x).trans (QuotientGroup.out_eq' _).symm))
    rw [← Matrix.map_mul, ← map_mul, ← map_mul, ← map_mul, ← mul_one (ρ _), ← this, ← map_mul, ← map_mul, ← map_mul]
    congr 4
    simp [mul_assoc]
  choose S hS using fun c => show ∃ c', bc R *ᵥ c' = P *ᵥ c by
    obtain ⟨h, ⟨h1, h2⟩, -⟩ := invariantHomomorphismsExtend_holds X.Q ℂ_[p] N O _ s.1 nm le ((su _).1 ⟨P *ᵥ c, rfl⟩) fun y n x => by
      conv_rhs => rw [← v ⟨y, n⟩⁻¹, ← mulVec_mulVec, comb_mulVec_eq_comb_action_inv t, ← map_inv, ← map_inv, (fu.2.2 1 _).2]
      simp
    obtain ⟨c', rfl⟩ := (su' _).2 h1
    exact ⟨c', ex _ _ fun y n => (a _ y n).trans (h2 y n)⟩
  let S' : Matrix κ ι ℂ_[p] := of fun k i => S (Pi.single i 1) k
  have e1 : bc R * S' = P := Matrix.ext fun i k => (congrFun (hS (Pi.single k 1)) i).trans (by simp)
  have e2 : S' * bc R = (N.relIndex O : ℂ_[p]) • 1 := toLin'.injective (LinearMap.ext fun c => inj' ((invariantHomomorphismsExtend_holds X.Q ℂ_[p] N O _ s.1 nm le ((su _).1 ⟨P *ᵥ bc R *ᵥ c, rfl⟩) fun y n x => by
      conv_rhs => rw [← v ⟨y, n⟩⁻¹, ← mulVec_mulVec, comb_mulVec_eq_comb_action_inv t, ← map_inv, ← map_inv, (fu.2.2 1 _).2]
      simp).unique ⟨(su' _).1 ⟨_, rfl⟩, fun y n => by rw [← a _ y n, toLin'_apply, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, e1]⟩ ⟨(su' _).1 ⟨_, rfl⟩, fun y n => by
      rw [← a _ y n, toLin'_apply, mulVec_mulVec, mulVec_mulVec, Matrix.sum_mul, Matrix.mul_smul, Matrix.mul_one]
      simp [← b, i2, Subgroup.relIndex, Subgroup.index, Nat.cast_smul_eq_nsmul]⟩))
  have e3 := mul_aeval_eq_aeval_mul_of_semiconj b' (Polynomial.X ^ j)
  simp only [Polynomial.aeval_X_pow] at e3
  rw [finsum_eq_sum_of_fintype, ← smul_eq_mul, ← trace_smul, ← one_mul (bc _ * _), ← smul_mul_assoc, ← e2, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, b, Matrix.mul_assoc _ (bc R),
    e3, Matrix.mul_assoc, Matrix.mul_assoc, e1, Finset.mul_sum, Finset.mul_sum, trace_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_mul, map_mul, map_mul, bc, bc, bc, Matrix.map_mul, mul_assoc, ((cm w Θ nt _).pow_right j).eq]
end ProPGrothendieck.SurfaceGroupOuterActions.K
