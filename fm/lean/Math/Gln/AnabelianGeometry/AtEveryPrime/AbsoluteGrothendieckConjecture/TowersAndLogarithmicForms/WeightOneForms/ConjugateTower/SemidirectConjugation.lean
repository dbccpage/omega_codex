import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.SemidirectConjugation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X)

theorem continuous_arithAction_apply_atEveryPrime (u : A.G1) : Continuous fun y : X.F => A.ρ1 u y :=
  A.cont.comp (continuous_const.prodMk continuous_id)

def omKAtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : X.F ≃* X.F := (A.ρ1 f.right).trans (MulAut.conj f.left)

theorem kernelConj_apply_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : omKAtEveryPrime A f v = f.left * A.ρ1 f.right v * f.left⁻¹ := rfl

theorem arithAction_apply_inv_atEveryPrime (u : A.G1) (y : X.F) : A.ρ1 u (A.ρ1 u⁻¹ y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem arithAction_inv_apply_atEveryPrime (u : A.G1) (y : X.F) : A.ρ1 u⁻¹ (A.ρ1 u y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

theorem conj_inl_eq_inl_kernelConj_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) :
    f * SemidirectProduct.inl v * f⁻¹ = SemidirectProduct.inl (omKAtEveryPrime A f v) := by
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.left_inl,
      SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, arithAction_apply_inv_atEveryPrime, kernelConj_apply_atEveryPrime]
  · simp

theorem kernelConj_symm_apply_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) :
    (omKAtEveryPrime A f).symm v = A.ρ1 f.right⁻¹ (f.left⁻¹ * v * f.left) := by
  apply (omKAtEveryPrime A f).injective
  rw [MulEquiv.apply_symm_apply, kernelConj_apply_atEveryPrime, arithAction_apply_inv_atEveryPrime]
  group

theorem inv_conj_inl_eq_inl_kernelConj_symm_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) :
    f⁻¹ * SemidirectProduct.inl v * f = SemidirectProduct.inl ((omKAtEveryPrime A f).symm v) := by
  have h := conj_inl_eq_inl_kernelConj_atEveryPrime A f ((omKAtEveryPrime A f).symm v)
  rw [MulEquiv.apply_symm_apply] at h
  rw [← h]
  group

theorem continuous_kernelConj₂_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : Continuous (omKAtEveryPrime A f) :=
  (continuous_const.mul (continuous_arithAction_apply_atEveryPrime A f.right)).mul continuous_const

theorem continuous_kernelConj_symm_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : Continuous (omKAtEveryPrime A f).symm := by
  have : ((omKAtEveryPrime A f).symm : X.F → X.F) = fun v => A.ρ1 f.right⁻¹ (f.left⁻¹ * v * f.left) :=
    funext (kernelConj_symm_apply_atEveryPrime A f)
  rw [this]
  exact (continuous_arithAction_apply_atEveryPrime A _).comp ((continuous_const.mul continuous_id).mul continuous_const)

theorem semidirect_conj_right₄_atEveryPrime (f e : ArithSemidirectProduct₂AtEveryPrime A) : (f * e * f⁻¹).right = f.right * e.right * f.right⁻¹ := by simp

theorem semidirect_conj_left₃_atEveryPrime (f e : ArithSemidirectProduct₂AtEveryPrime A) :
    (f * e * f⁻¹).left = omKAtEveryPrime A f e.left * (f.left * A.ρ1 (f * e * f⁻¹).right f.left⁻¹) := by
  rw [semidirect_conj_right₄_atEveryPrime]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.mul_right,
    kernelConj_apply_atEveryPrime, map_mul, MulAut.mul_apply, arithAction_apply_inv_atEveryPrime]
  group

theorem arithSemidirect_inl_injective_atEveryPrime : Function.Injective (SemidirectProduct.inl : X.F → ArithSemidirectProduct₂AtEveryPrime A) :=
  SemidirectProduct.inl_injective

theorem om_openSubgroupNhds_atEveryPrime (S : Set A.G1) (hS : IsOpen S) (h1 : (1 : A.G1) ∈ S) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ W → u ∈ S := by
  have ho : IsOpen (Subtype.val '' S : Set (padicAbsGaloisGroup p)) := A.G1_open.isOpenMap_subtype_val S hS
  have hm : (Subtype.val '' S : Set (padicAbsGaloisGroup p)) ∈ 𝓝 (1 : padicAbsGaloisGroup p) := ho.mem_nhds ⟨1, h1, rfl⟩
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).1 hm
  have := hE
  refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun u hu => ?_⟩
  obtain ⟨u0, hu0, he⟩ := hsub hu
  rwa [Subtype.ext he] at hu0

theorem exists_open_subgroup_mul_action_inv_mem_atEveryPrime (y : X.F) (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ W → y * A.ρ1 u y⁻¹ ∈ N := by
  refine om_openSubgroupNhds_atEveryPrime A {u | y * A.ρ1 u y⁻¹ ∈ N} ?_ ?_
  · exact hN.preimage (continuous_const.mul (A.cont.comp (continuous_id.prodMk continuous_const)))
  · show y * A.ρ1 1 y⁻¹ ∈ N
    rw [map_one, MulAut.one_apply, mul_inv_cancel]
    exact N.one_mem

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
