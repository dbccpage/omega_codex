import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Homomorphisms

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} (A : Arith X)

theorem galoisPart_inv (f : ArithSemidirectProduct₂ A) : omS f⁻¹ = (omS f)⁻¹ := by simp [omS]

theorem kernelConj_inv (f : ArithSemidirectProduct₂ A) (x : X.F) : omK A f⁻¹ x = (omK A f).symm x := by
  apply SemidirectProduct.inl_injective (φ := A.ρ1)
  rw [← conj_inl_eq_inl_kernelConj, inv_inv, inv_conj_inl_eq_inl_kernelConj_symm]

theorem absGalois_one_smul (a : ℂ_[p]) : (1 : padicAbsGaloisGroup p) • a = a := one_smul _ a

theorem chi_inv_mul_inv_smul_chi_mul_smul (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) : chi p σ⁻¹ * σ⁻¹ • (chi p σ * σ • a) = a := by
  rw [absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul, inv_mul_cancel, absGalois_one_smul, ← mul_assoc, chi_inv_mul_chi₂, one_mul]

theorem form_chi_mul_smul (σ : padicAbsGaloisGroup p) {h : ℕ} (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (fun i => chi p σ * σ • c i) a = chi p σ * σ • form c a := by
  simp only [form]
  rw [show σ • (∑ i, GaussFieldAbelConverse.zc p (a i) * c i) = ∑ i, σ • (GaussFieldAbelConverse.zc p (a i) * c i) from
    map_sum (galoisExtendCompletion σ) _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [absGalois_smul_mul, smul_zc_eq_self]
  ring

theorem conjugateCharacterRel_symm (f : ArithSemidirectProduct₂ A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w') :
    ConjugateCharacterRel A f⁻¹ V' V w' w := by
  intro v'
  have h := hr ((omK A f).symm v')
  rw [MulEquiv.apply_symm_apply] at h
  rw [kernelConj_inv, galoisPart_inv, h.2, chi_inv_mul_inv_smul_chi_mul_smul]
  exact ⟨h.1.symm, rfl⟩

theorem isOpen_of_conjugateCharacterRel₆ (f : ArithSemidirectProduct₂ A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : IsOpen (V' : Set X.F) := by
  have e : (V' : Set X.F) = (omK A f).symm ⁻¹' (V : Set X.F) := by
    ext v'
    have h := (hr ((omK A f).symm v')).1
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  rw [e]
  exact hV.preimage (continuous_kernelConj_symm A f)

theorem weightOne_iff_of_conjugateCharacterRel (f : ArithSemidirectProduct₂ A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : w' ∈ WeightOneHomomorphisms A V' ↔ w ∈ WeightOneHomomorphisms A V :=
  ⟨weightOne_of_conjugateCharacterRel A f⁻¹ V' V w' w (conjugateCharacterRel_symm A f V V' w w' hr) (isOpen_of_conjugateCharacterRel₆ A f V V' w w' hr hV),
    weightOne_of_conjugateCharacterRel A f V V' w w' hr hV⟩

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
