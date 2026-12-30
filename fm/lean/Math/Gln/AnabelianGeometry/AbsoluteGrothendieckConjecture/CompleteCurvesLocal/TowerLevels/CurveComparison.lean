import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.RegularForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.FunctionFieldGenus

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem aeval_homogeneous_eq_zero_iff {k M M' Ω : Type} [Field k] [Field M] [Algebra k M] [Field M'] [Algebra k M'] [Field Ω] [Algebra k Ω]
    {n : ℕ} (g : Fin n → M) (g' : Fin n → M') (φ : M →ₐ[k] Ω) (φ' : M' →ₐ[k] Ω) {a a' : Ω} (ha : a ≠ 0)
    (ha' : a' ≠ 0) (h : ∀ j, a' * φ (g j) = a * φ' (g' j)) {d : ℕ} {f : MvPolynomial (Fin n) k}
    (hf : f.IsHomogeneous d) : MvPolynomial.aeval g f = 0 ↔ MvPolynomial.aeval g' f = 0 := by
  have key : a' ^ d * φ (MvPolynomial.aeval g f) = a ^ d * φ' (MvPolynomial.aeval g' f) := by
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def,
      MvPolynomial.aeval_def, ← AbsoluteGrothendieck.TowerFormsPoints.S8.eval2_const_mul_of_isHomogeneous _ hf, ← AbsoluteGrothendieck.TowerFormsPoints.S8.eval2_const_mul_of_isHomogeneous _ hf]
    congr 1
    exact funext h
  constructor
  · intro h0
    rw [h0, map_zero, mul_zero] at key
    exact (map_eq_zero φ').mp ((mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ ha))
  · intro h0
    rw [h0, map_zero, mul_zero] at key
    exact (map_eq_zero φ).mp ((mul_eq_zero.mp key).resolve_left (pow_ne_zero _ ha'))

theorem curveUniqueness_of_ratioField (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (hF : FixedElementsStatement p) (hL : LevelStatement p) : CurveUniqueness p := by
  intro X A hP T T' h1 h2 h1' h2' N hN
  obtain ⟨N1, a1, a2, a3⟩ := hF X A T h1 h2
  obtain ⟨N2, b1, b2, b3⟩ := hF X A T' h1' h2'
  have hW : IsOpen ((N ⊓ N1 ⊓ N2 : Subgroup X.F) : Set X.F) := (hN.inter a1).inter b1
  have : Finite (X.F ⧸ (N ⊓ N1 ⊓ N2)) := Subgroup.quotient_finite_of_isOpen _ hW
  have : (N ⊓ N1 ⊓ N2).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨V, hV, hn, hle⟩ : ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V.Normal ∧ V ≤ N ⊓ N1 ⊓ N2 :=
    ⟨(N ⊓ N1 ⊓ N2).normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ hW)), inferInstance, Subgroup.normalCore_le _⟩
  have c1 : V ≤ N1 := fun v hv => (hle hv).1.2
  have c2 : V ≤ N2 := fun v hv => (hle hv).2
  refine ⟨V, hV, fun v hv => (hle hv).1.1, ?_⟩
  obtain ⟨m, w, Ω, _, _, _, _, θ, Y, hS, hθ, hY, hz⟩ := hP V hV hn
  have := (hG X A T.toPre0 V hV).1
  have := (hG X A T'.toPre0 V hV).1
  choose g hg using fun j => exists_om₃ hG hO T hV (hS.1 j)
  choose g' hg' using fun j => exists_om₃ hG hO T' hV (hS.1 j)
  obtain ⟨-, ⟨y, hy⟩, d1⟩ := hL X A T V m w Ω θ Y g hV (c1.trans a2) (a3 V hV hn c1) hS hθ hY hg
    fun io => hz T g io hg
  obtain ⟨-, -, d2⟩ := hL X A T' V m w Ω θ Y g' hV (c2.trans b2) (b3 V hV hn c2) hS hθ hY hg'
    fun io => hz T' g' io hg'
  obtain ⟨io, la, e1, e2⟩ := d1 y hy
  obtain ⟨io', la', e1', e2'⟩ := d2 y hy
  intro n u z z' hu d f hf
  refine aeval_homogeneous_eq_zero_iff z z' io io' e1 e1' (fun j => ?_) hf
  obtain ⟨c, hc⟩ := hS.2 _ (hu j).1
  rw [form_eq_sum_of_class_eq_sum hG hO T hV hS.1 hg (hu j).1 (hu j).2.1 hc, form_eq_sum_of_class_eq_sum hG hO T' hV hS.1 hg' (hu j).1 (hu j).2.2 hc]
  exact proportional_sum g g' io io' la la' y e2 e2' c

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
