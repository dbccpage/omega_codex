import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.StandardFrame
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.SplitPlaceLevels
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace SplitPlaceFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem rat_inj {A : Arc (E := E) (StandardMatrixAlgebra E (n + 1)) (n + 1)} (q : HermitianMatrixFrame A) (qe : q.e = e0 E (n + 1)) (u : Pl E)
    (b : UnitarySubgroupOfUnits (StandardMatrixAlgebra E (n + 1))) (h : pG q u (rationalUnitaryInclusion b) = 1) : b = 1 := by
  let f : E →+* Fv E u := (AutomorphicRepresentationsGL.ev u).comp (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  have e1 : (cp u (q.e (rationalUnitaryInclusion b).1)).val = b.1.val.map f := by
    have : (q.e (rationalUnitaryInclusion b).1).val = b.1.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
      rw [qe]; exact e0_rat b.1
    show (q.e (rationalUnitaryInclusion b).1).val.map (AutomorphicRepresentationsGL.ev u) = _
    rw [this]; rfl
  have e2 : b.1.val.map f = (1 : StandardMatrixAlgebra E (n + 1)).map f := by
    rw [← e1, Matrix.map_one _ (map_zero f) (map_one f)]
    exact congrArg Units.val h
  exact Subtype.ext (Units.ext (Matrix.map_injective f.injective e2))
end SplitPlaceFrame
open SplitPlaceFrame SimpleTraceFormula.SpectralComparison in
theorem seed (h : LocalInputs₃) : Seed := by
  intro E _ _ n hB l D w hw
  have hn : 0 < n + 1 := Nat.succ_pos n
  have S : SoftAt (A0 E n) := h.2.2.2.2.1 E (StandardMatrixAlgebra E (n + 1)) (n + 1) (A0 E n) hn
  have hs : ∀ i a, (A0 E n).sg i a = 1 := fun _ _ => rfl
  have hM : IsSmoothAdmissibleUnitarisable D.M := D.tr.1
  have sc := SimpleTraceFormula.simpleSupercuspidal_types E w (n + 1) (SimpleTraceFormula.SpectralComparison.mv (n + 1) w) hn
  obtain ⟨t⟩ := sc.1
  obtain ⟨U, oU, hU, hpJ, hjU, hin⟩ := lvl_ex D.q hw S hs (rat_inj D.q D.qe) t.J t.op t.le
  obtain ⟨m, m0, eig, fix⟩ := form_ex D.q hw l D.af t oU hU hpJ hjU hin
  obtain ⟨Y, ρ, h1, h2, h3, c, h4⟩ := cons_ex D.q hw hM t m0 eig fix
  obtain ⟨-, a, -⟩ := ((sc.2 t).2.2 ρ h3.1).2 c h4
  exact ⟨Y, ρ, h1, h2, h3, a⟩
end UnitaryTraceFormula
