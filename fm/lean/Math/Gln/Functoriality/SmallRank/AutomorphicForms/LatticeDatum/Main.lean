import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.MultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.CuspidalTestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.CuspFormsFromIsobaric
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (GA Cusp)
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open MatrixAlgebraLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
theorem spectralComparison_latticeDatum (hB : SimpleTraceFormula.CuspidalModelComparison) (hA : SimpleTraceFormula.UnitaryComponentDeterminesModule) (hSM : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (hG : BaseChangeAndInduction.Glob) (hMS : RankinSelbergTheory.ArchimedeanComponentProperty) (hH : RankinSelbergTheory.H2) (h5 : Wt.W5)
    {S : Sym (A0 E n).ArchimedeanGLProduct A' ι κ} {w : S.CoefficientSystem δ} {s₀ : (A0 E n).ArchimedeanGLProduct} {M : AutomorphicComparison.Rp (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → d.g.π.E)} {I : Module.End ℂ M.Y} (hM : IsHarm d.g w s₀ M i I) :
    IsSpectralComparison d.g M i d.cor := by
  have hs : ∀ Pi Pi' : Cusp E (Fin (n + 1)), Pi.Unitary → Pi'.Unitary → (∀ v, AutomorphicRepresentationsGL.IsIsomorphicRep (Pi.loc v) (Pi'.loc v)) → Pi = Pi' :=
    fun Pi Pi' _ _ h => SimpleTraceFormula.strongMultiplicityOne_of_isobaric₄ hSM hG _ _ Pi Pi' (Filter.Eventually.of_forall h)
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have b := hB E (n + 1) (Real.log 2) d.μ d.D (d.hD _) (Nat.succ_pos _) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
  obtain ⟨-, b2, b3, b4, -, b6, -, -, -⟩ := b
  have un : ∀ Zs Pi, d.cor Zs Pi → Pi.Unitary := fun Zs Pi h => b2 Pi h.1
  have ex : ∀ Zs, d.g.π.IrrSub Zs → ∃ Pi, d.cor Zs Pi := fun Zs h => (b3 Zs).1 h
  refine { ex := ex, irr := ?_, fn := ?_, inj := ?_, surj := ?_, loc := ?_, smo := ?_, inf := ?_, same := ?_, occ := ?_,
           orth := b6, θ := ?_ }
  · exact fun Zs Pi h => ⟨(b3 Zs).2 ⟨Pi, h⟩, un _ _ h⟩
  · rintro Zs Pi Pi' ⟨t, rfl⟩ ⟨t', e⟩
    exact b4 _ _ t t' e
  · rintro Zs Zs' Pi ⟨t, rfl⟩ ⟨t', rfl⟩
    rfl
  · exact fun Pi u c => ⟨d.Zs Pi, clTriv Pi u c, rfl⟩
  · rintro Zs Pi ⟨t, rfl⟩ N hN hE w
    exact loc d hB hM Pi t N hN hE w
  · exact fun Zs Zs' h h' N hN hE hE' => strong_multiplicity_one_subspace d hB hM hs Zs Zs' h h' N hN hE hE'
  · rintro Zs Pi ⟨t, rfl⟩ X hX j Y hY u₀ hu φ hφ
    exact clInf d hB hA hMS Pi t X hX j Y hY u₀ hu φ hφ
  · rintro Zs Zs' Pi Pi' a ⟨t, rfl⟩ ⟨t', rfl⟩ hw hw' X hX
    exact clSame d hB hA hH h5 Pi Pi' a t t' hw hw' X hX
  · rintro Zs Pi ⟨t, rfl⟩ X hX j
    exact clOcc d hB hA Pi t X hX j
  · rintro I₀ hI Zs Pi ⟨t, rfl⟩
    exact clTh d hB I₀ hI Pi t
end UnitaryTraceFormula
