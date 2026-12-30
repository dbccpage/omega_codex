import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.LinearForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Homomorphisms

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X)

theorem galoisPart_inv_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) : omSAtEveryPrime f⁻¹ = (omSAtEveryPrime f)⁻¹ := by simp [omSAtEveryPrime]

theorem kernelConj_inv_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (x : X.F) : omKAtEveryPrime A f⁻¹ x = (omKAtEveryPrime A f).symm x := by
  apply SemidirectProduct.inl_injective (φ := A.ρ1)
  rw [← conj_inl_eq_inl_kernelConj_atEveryPrime, inv_inv, inv_conj_inl_eq_inl_kernelConj_symm_atEveryPrime]

theorem conjugateCharacterRel_symm_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w') :
    ConjugateCharacterRelAtEveryPrime A f⁻¹ V' V w' w := by
  intro v'
  have h := hr ((omKAtEveryPrime A f).symm v')
  rw [MulEquiv.apply_symm_apply] at h
  rw [kernelConj_inv_atEveryPrime, galoisPart_inv_atEveryPrime, h.2, chi_inv_mul_inv_smul_chi_mul_smul]
  exact ⟨h.1.symm, rfl⟩

theorem isOpen_of_conjugateCharacterRel₆_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : IsOpen (V' : Set X.F) := by
  have e : (V' : Set X.F) = (omKAtEveryPrime A f).symm ⁻¹' (V : Set X.F) := by
    ext v'
    have h := (hr ((omKAtEveryPrime A f).symm v')).1
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  rw [e]
  exact hV.preimage (continuous_kernelConj_symm_atEveryPrime A f)

theorem weightOne_iff_of_conjugateCharacterRel_atEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : w' ∈ WeightOneHomomorphismsAtEveryPrime A V' ↔ w ∈ WeightOneHomomorphismsAtEveryPrime A V :=
  ⟨weightOne_of_conjugateCharacterRel_atEveryPrime A f⁻¹ V' V w' w (conjugateCharacterRel_symm_atEveryPrime A f V V' w w' hr) (isOpen_of_conjugateCharacterRel₆_atEveryPrime A f V V' w w' hr hV),
    weightOne_of_conjugateCharacterRel_atEveryPrime A f V V' w w' hr hV⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
