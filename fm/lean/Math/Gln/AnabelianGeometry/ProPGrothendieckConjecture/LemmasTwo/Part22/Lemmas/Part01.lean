import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part22.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.CurvesBelowTowersStatements
open AbsoluteGrothendieck.CurveSurfaceGroup (FixesMaxProPUnramifiedExtension)
theorem isTorsionFree_of_field_algebra₂ (F E : Type) [Field F] [Field E] [Algebra F E] : Module.IsTorsionFree F E := inferInstance
theorem isAlgClosure_of_isAlgClosed_of_isAlgebraic₂ (F E : Type) [Field F] [Field E] [Algebra F E] [IsAlgClosed E] [Algebra.IsAlgebraic F E] : IsAlgClosure F E := ⟨inferInstance, inferInstance⟩
theorem openCurveMarkedExtension_holds : OpenCurveMarkedExtension := by
  intro p _ K Ω P E _ _ _ _ _ _ _ _ _ _ _ j π 𝓘 _ ji πs kr G n1
  obtain ⟨Ω', _, _, _, M, C, θ, h, i, ⟨cv, hc, hs, hk, nc, rfl⟩, -, is, ij, iθ⟩ := G
  let k := algebraicClosure K Ω'
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  obtain ⟨⟨g, gn⟩, ha, fx, hin, ψ, S, c1, -, ψ1, mS, nu⟩ := geometricGroup_comparison p K Ω' M C cv
  have : Module.IsTorsionFree (GeometricFunctionField M) Ω' := isTorsionFree_of_field_algebra₂ _ _
  have : IsAlgClosure (GeometricFunctionField M) Ω' := isAlgClosure_of_isAlgClosed_of_isAlgebraic₂ _ _
  let _ : Algebra M (GeometricFunctionField M) := (geometricFunctionFieldInclusion M).toAlgebra
  have : Normal M (GeometricFunctionField M) := by
    let N : IntermediateField M Ω' := (GeometricFunctionField M).toSubfield.toIntermediateField fun x => (geometricFunctionFieldInclusion M x).2
    have : Normal M N := IntermediateField.normal_iff_forall_map_le'.2 fun σ => by
      rintro _ ⟨x, m, rfl⟩
      refine (fx _).2 fun s => ?_
      have := (fx x).1 m ⟨σ⁻¹ * s.1 * σ, (mem_Ge_iff_fixes_algebraic _ _).2 fun z a => by simp [(mem_Ge_iff_fixes_algebraic _ _).1 s.2 _ (isAlgebraic_algEquiv_apply M σ a)]⟩
      simpa using congrArg σ this
    exact this
  obtain ⟨_, _, _, -⟩ := gn
  have : IsScalarTower M (GeometricFunctionField M) Ω' := .of_algebraMap_eq fun _ => rfl
  let D : FunctionFieldGaloisData := { k := k, M := GeometricFunctionField M, Ω := Ω', L := M, kp := fun γ c => ⟨⟨γ c.1, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply M γ (mem_algebraicClosure_iff.1 c.2))⟩, rfl⟩ }
  exact markedExtension_of_curve_over_closed_constants j π ji πs kr D θ h i (fun z => ⟨fun m => ⟨⟨z, m⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩)
    (fun z => ⟨fun a => ⟨⟨z, mem_algebraicClosure_iff.2 a⟩, rfl⟩, by rintro ⟨c, rfl⟩; exact mem_algebraicClosure_iff.1 c.2⟩)
    ψ c1 ψ1 S (fun O V e => by rw [mS, ← e, ValuationSubring.comap_comap]; rfl) nu hin hc hs hk nc is ij iθ n1
theorem openCurveMarkedExtension_statement : OpenCurveMarkedExtension := openCurveMarkedExtension_holds
end ProPGrothendieck.MotivicMarkedExtensions
