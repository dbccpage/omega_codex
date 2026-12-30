import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Homomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Action

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X)

def ConjugateCharacterRelAtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v, (omKAtEveryPrime A f v ∈ V' ↔ v ∈ V) ∧ w' (omKAtEveryPrime A f v) = chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w v

theorem additive_conj_eq₃_atEveryPrime (V : Subgroup X.F) (w : X.F → ℂ_[p]) (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v')
    (j a : X.F) (hj : j ∈ V) (ha : a ∈ V) : w (j * a * j⁻¹) = w a := by
  have h1 : w 1 = 0 := by
    have := hw 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    linear_combination -this
  have h2 := hw j hj j⁻¹ (V.inv_mem hj)
  rw [mul_inv_cancel, h1] at h2
  rw [hw _ (V.mul_mem hj ha) _ (V.inv_mem hj), hw _ hj _ ha]
  linear_combination -h2

theorem weightOne_of_conjugateCharacterRel_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w')
    (hVo : IsOpen (V : Set X.F)) (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) : w' ∈ WeightOneHomomorphismsAtEveryPrime A V' := by
  have hV' : ∀ v', v' ∈ V' ↔ (omKAtEveryPrime A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  have hw' : ∀ v', w' v' = chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm v') := fun v' => by
    rw [← (hr _).2, MulEquiv.apply_symm_apply]
  obtain ⟨hc, ha, U, hU, hU1⟩ := hw
  refine ⟨?_, fun v1 h1 v2 h2 => ?_, ?_⟩
  · have hg : Continuous fun y : ℂ_[p] => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • y :=
      continuous_const.mul (galoisExtendCompletion_continuous (omSAtEveryPrime f))
    refine ContinuousOn.congr (f := fun v' => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm v')) ?_
      fun v' _ => hw' v'
    exact hg.comp_continuousOn (hc.comp (continuous_kernelConj_symm_atEveryPrime A f).continuousOn fun v' hv' => (hV' v').1 hv')
  · rw [hw', hw', hw', map_mul, ha _ ((hV' _).1 h1) _ ((hV' _).1 h2), absGalois_smul_add, mul_add]
  · let N : Subgroup X.F := V.comap (A.ρ1 f.right⁻¹).toMonoidHom
    have hN : IsOpen (N : Set X.F) := hVo.preimage (continuous_arithAction_apply_atEveryPrime A _)
    obtain ⟨W, hW, hW1⟩ := exists_open_subgroup_mul_action_inv_mem_atEveryPrime A f.left⁻¹ N hN
    refine ⟨U.comap (MulAut.conj (omSAtEveryPrime f)⁻¹).toMonoidHom ⊓ W,
      (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW, fun u hu v' hv' => ?_⟩
    have hv : (omKAtEveryPrime A f).symm v' ∈ V := (hV' v').1 hv'
    have hu0 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) ∈ U := by
      have h := hu.1
      have h' : (omSAtEveryPrime f)⁻¹ * (u : padicAbsGaloisGroup p) * (omSAtEveryPrime f)⁻¹⁻¹ ∈ U := h
      rw [inv_inv] at h'
      simpa [omSAtEveryPrime] using h'
    obtain ⟨k1, k2⟩ := hU1 _ hu0 _ hv
    have hj : A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left) ∈ V := by
      have h := hW1 u hu.2
      rw [inv_inv] at h
      exact h
    have key : (omKAtEveryPrime A f).symm (A.ρ1 u v') = A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left) *
        A.ρ1 (f.right⁻¹ * u * f.right) ((omKAtEveryPrime A f).symm v') * (A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left))⁻¹ := by
      have e1 : v' = omKAtEveryPrime A f ((omKAtEveryPrime A f).symm v') := (MulEquiv.apply_symm_apply _ _).symm
      conv_lhs => rw [e1]
      simp only [kernelConj_symm_apply_atEveryPrime, kernelConj_apply_atEveryPrime, map_mul, map_inv, MulAut.mul_apply]
      group
    refine ⟨?_, ?_⟩
    · rw [hV', key]; exact V.mul_mem (V.mul_mem hj k1) (V.inv_mem hj)
    · rw [hw', key, additive_conj_eq₃_atEveryPrime V w ha _ _ hj k1, k2, hw', absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul,
        absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul]
      have e2 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) = (omSAtEveryPrime f)⁻¹ * u * omSAtEveryPrime f := by simp [omSAtEveryPrime]
      rw [e2, chi_inv_mul_mul_conj, show omSAtEveryPrime f * ((omSAtEveryPrime f)⁻¹ * (u : padicAbsGaloisGroup p) * omSAtEveryPrime f) = u * omSAtEveryPrime f by group]
      ring

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
