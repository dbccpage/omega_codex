import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part10
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part11
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille_bundled (h : UnitOrbitalIntegralBasics) : ConjugatePlaceComponent := conjugatePlaceReduction_holds (in0 h) localTraceProperties_holds (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1).glob
namespace DefiniteGroupConsequences
variable (h : UnitOrbitalIntegralBasics) (f : UnitaryFundamentalLemma) (c : RationalClassesInAdelicClass) (s : TwistedSpectralExpansion)
include h f c s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 : SpectralInputs := ⟨in0 h, hL0, transfer_properties, sEP, bOX, hCT, euler, localTraceProperties_holds, iND, pOS, fR0, gPK, gD, mu, unitaryEllipticCount_of_orbitalBasics h c, trans h f,
  hPK (in0 h) hL0 localTraceProperties_holds (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1).smo (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1).glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2 s, sYS (in0 h) hL0 sEP (twistedEllipticCount_of_orbitalBasics h), (BundledImplications.L.BundledGaloisRepImplications.strongMultiplicityOneSplit_holds₃ hGA1), (BundledImplications.L.BundledGaloisRepImplications.twistAux₂ hGA1),
  (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1).glob, SimpleTraceFormula.supercuspidalCoefficients_holds⟩
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.key : Key := kEY ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 hGA1) h f c s)
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.up : Up := uP ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.key hGA1) h f c s)
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.down : Down := descentOfInputs_holds ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.key hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.up hGA1) h f c s) (seed (in0 h))
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.ev2 : EvenRankOccurrence := eV2 ((BundledImplications.L.BundledGaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille_bundled hGA1) h) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.key hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.up hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.down hGA1) h f c s) fRM (gp h)
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galois_dual_and_conj : GaloisRepresentationsOfDefiniteForms ∧ GaloisRepresentationsOfCuspForms :=
  galoisDefiniteReduction_of_conjugatePlaceComponent ((BundledImplications.L.BundledGaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille_bundled hGA1) h) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.up hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.down hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.ev2 hGA1) h f c s) (fs h) galoisLimitsAndTwists_holds (BundledImplications.L.BundledGaloisRepImplications.galoisOddRankSupercuspidal_holds₂ hGA1) galoisAlgebraicCharacter_holds mU2 eXC
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galW : WeakGaloisRepresentationsOfCuspForms := (BundledImplications.L.BundledGaloisRepImplications.galW_of hGA1) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galois_dual_and_conj hGA1) h f c s).2
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galoisTotallyRealSelfDual_holds₄ : GaloisTotallyRealSelfDual := (BundledImplications.L.BundledGaloisRepImplications.galoisTotallyRealSelfDual_of₂ hGA1) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galois_dual_and_conj hGA1) h f c s).2
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.upIrr : UpIrr := ascentIrreducibleReduction_of_conjugatePlaceComponent ((BundledImplications.L.BundledGaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille_bundled hGA1) h) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.up hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.mem hGA1) (BundledImplications.L.BundledGaloisRepImplications.strongMultiplicityOneSplit_holds₃ hGA1)) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galW hGA1) h f c s) galoisAlgebraicCharacter_holds galoisLimitsAndTwists_holds
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galoisPrincipalSeriesSplit_holds₄ : GaloisPrincipalSeriesSplit := (BundledImplications.L.BundledGaloisRepImplications.galoisPrincipalSeriesSplit_of₂ hGA1) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galW hGA1) h f c s)
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galDall : GaloisDefiniteAllForms := galoisDefiniteAllReduction_holds ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 hGA1) h f c s) ((BundledImplications.L.BundledGaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille_bundled hGA1) h) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.up hGA1) h f c s) (fs h) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galW hGA1) h f c s)
end DefiniteGroupConsequences
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Classical
open NumberField IsDedekindDomain Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity.ShimuraVarietyDatum
include hGA1 in
open UnitaryTraceFormula UnitaryBaseChange AutomorphicRepresentationsGL WeilDeligneTheory UnitarySimilitudeShimura UnitarySimilitudeShimura.HeckePolynomialTransfer in
theorem _root_.BundledImplications.L.BundledCrystallinity.ShimuraVarietyDatum.exists_galoisRep_crystalline_split (h : GaloisRepAtSplitPlaces) : AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp k (Fin N)) (s : Pl k), UnitarySimilitudeShimura.Base k E₀ →
    UnitaryLift.Unr k → Odd N → 1 < N → Coh 0 P → SphIn P → cP s ≠ s → AutomorphicRepresentationsGL.SC (P.loc s) →
    ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r ∧
      ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → UnitarySimilitudeShimura.SplitE E₀ w → (P.loc w).Sph → UnitarySimilitudeShimura.CrisBox (N - 1) k v.P r := by
  intro k _ _ p _ ι E₀ N P s hB hU hO h1 hCoh hSph hs hSC
  obtain ⟨un, cs, w0⟩ := hCoh
  have I : AutomorphicTensorProduct.In := (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1)
  have hN : 0 < N := by omega
  obtain ⟨C⟩ := AutomorphyLiftingStatement.adConjExists k
  let S : Finset (Pl k) := {s, conjPlace k s}
  have hS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) ∧ conjPlace k w ≠ w ∧ conjPlace k w ∈ S := fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨hSC, hs, by simp [S]⟩
    · obtain rfl := Finset.mem_singleton.1 hw
      refine ⟨by rw [cPl_eq]; exact supercuspidal_conjugatePlace I cs hN hSC, ?_, by simp [S, cPl_cPl]⟩
      rw [cPl_cPl]; exact hs.symm
  obtain ⟨B, _, _, _, _, _, hD, ⟨A⟩⟩ := TameTaylorWilesSystems.exB k N C S hU hO h1 ⟨s, by simp [S]⟩ fun w hw => (hS w hw).2
  have soft := AutomorphicTensorProduct.ubsoft k B N C S A hU hO h1 hD
  obtain ⟨F, hF⟩ := soft.2.1
  have H : DefiniteUnitaryGroup.FrameFacts F := F.facts
  have scS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) := fun w hw => (hS w hw).1
  have nS : ∀ w, (P.loc w).Sph → w ∉ S := fun w hsw hw =>
    SupercuspidalBaseChange.not_sph I.glob h1 (SupercuspidalBaseChange.cuspidal_class_of_supercuspidal (scS w hw)) hsw
  obtain ⟨π', c1, c2, c3, c4⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.UB_unitaryBaseChangeDescent k B N C S A hU hO h1 hD (weightZero₃ A) P un cs w0 scS hSph
  have const := const_T H c1
  have mo := AutomorphicTensorProduct.TensorProductFromCohomology.unitary_multiplicity_one_holds k B N C S A hU hO h1 hD _ const (fun w hw => ⟨_, localJacquetLanglandsComponent_map_Tm (c3 w hw)⟩)
    (fun w hw => ⟨_, hF w hw, fixed_map_linearEquiv (c4 w hw _ (hF w hw))⟩)
  obtain ⟨r, r1, r2, r3, r4⟩ := h k E₀ B N C S _ p ι hB hU hO h1 hD const mo.1 mo.2
  refine ⟨r, ⟨r1, r2, fun w v hw hsp' => ?_⟩, fun w v hw hsp' hsph => ?_⟩
  · have hsph : (P.loc w).Sph := by
      by_contra h
      exact hw (Or.inr h)
    have hwp : (p : 𝓞 k) ∉ w.asIdeal := fun h => hw (Or.inl h)
    obtain ⟨ψ, σ, α, c, hα, e⟩ := point I hO h1 c2 hD (nS _ hsph) (split_of hsp') hsph
    have := (r4 w v ψ _ hsp' (hpoly_of_comp H (split_of hsp') ψ (comp_T c) hα)).1
      fun h => hwp ((UnitarySimilitudeShimura.Cg.nat_over v p).2 h)
    rw [← e] at this
    have hq : (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) = (SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) := by
      obtain ⟨m, hm⟩ := hO
      have e1 : (N - 1) / 2 = m := by omega
      have e2 : ((N : ℂ) - 1) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
      rw [e1, e2, Complex.cpow_natCast]
    have e' : NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)) =
        ((AutomorphicTensorProduct.sat (P.loc w)).map fun a => X - Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) * a)).prod := by
      simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, hq]
    change HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))
    rw [e']
    exact this
  · obtain ⟨ψ, σ, α, c, hα, e⟩ := point I hO h1 c2 hD (nS _ hsph) (split_of hsp') hsph
    exact (r4 w v ψ _ hsp' (hpoly_of_comp H (split_of hsp') ψ (comp_T c) hα)).2 ((UnitarySimilitudeShimura.Cg.nat_over v p).1 hw)
end Crystallinity.ShimuraVarietyDatum
namespace Crystallinity
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.crystallineOfSupercuspidalPlace_of_splitPlaces₂ (h : GaloisRepAtSplitPlaces) : CrystallineOfSupercuspidalPlace := fun k _ _ p _ ι E₀ n P s hB hU hE h0 hC hS hs hSC =>
  (BundledImplications.L.BundledCrystallinity.ShimuraVarietyDatum.exists_galoisRep_crystalline_split hGA1) h k p ι E₀ (n + 1) P s hB hU hE.add_one (by omega) hC hS hs hSC
end Crystallinity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.locc' : ConjugatePlaceComponent := (BundledImplications.L.BundledGaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille_bundled hGA1) unitOrbitalIntegralBasics_holds
namespace SpectralExpansionConsequences
variable (s : TwistedSpectralExpansion)
include s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 : SpectralInputs := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.in1 hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.key : Key := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.key hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.up : Up := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.up hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.down : Down := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.down hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galC : GaloisRepresentationsOfCuspForms := ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galois_dual_and_conj hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s).2
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galW : WeakGaloisRepresentationsOfCuspForms := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galW hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galoisTotallyRealSelfDual_holds₅ : GaloisTotallyRealSelfDual := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galoisTotallyRealSelfDual_holds₄ hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.upIrr : UpIrr := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.upIrr hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galoisPrincipalSeriesSplit_holds₅ : GaloisPrincipalSeriesSplit := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galoisPrincipalSeriesSplit_holds₄ hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galDall : GaloisDefiniteAllForms := (BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescent.galDall hGA1) unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
end SpectralExpansionConsequences
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace Crystallinity
include hGA1 hCRe in
theorem _root_.BundledImplications.L.BundledCrystallinity.crystalline_of_supercuspidal_place : CrystallineOfSupercuspidalPlace := (BundledImplications.L.BundledCrystallinity.crystallineOfSupercuspidalPlace_of_splitPlaces₂ hGA1) hCRe
end Crystallinity
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResidualFieldFrobenius
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct UnitaryTraceFormula.RamifiedTwistIsobaric
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.quadratic_base_change_weight_zero (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (s σ η)
    (C : CycExt k k' 2 s σ η) (N : ℕ) (P : Cusp k (Fin N)) (hN : 0 < N) (rc : P.IsRegularAlgebraicConjSelfDual)
    (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ (P.Wt 0 → P'.Wt 0) ∧ ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
      (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w) := by
  obtain ⟨v, hs, x, hx, hne⟩ := hv
  have I : AutomorphicTensorProduct.In := (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1)
  have O : TotallyRealFunctoriality.Open := (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1)
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := rc.1
  refine ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩,
    fun h0 => UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' h0, fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
include hGA1 in
open UnitaryTraceFormula in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.base_change_step_weight_zero {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {R T : Finset ℕ}
    {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} (q : IsQuadraticStep k R T X e k' m δ η) {N : ℕ} (hN : 0 < N)
    {Pi : Cusp k (Fin N)} (hRA : Pi.IsRegularAlgebraicConjSelfDual) (hT : ∀ l ∈ T, l.Prime)
    (hcov : ∀ w : AdelicSymplecticBasics.Pl k, ¬ (Pi.loc w).Sph → ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin N)), Pi'.IsRegularAlgebraicConjSelfDual ∧ (Pi.Wt 0 → Pi'.Wt 0) ∧ ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph →
      (Pi'.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi'.loc w) = (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und h w))).map (· ^ AutomorphicTensorProduct.fd h w) := by
  obtain ⟨s, σ, C⟩ := q.cyc
  obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
  have hv : (Pi.loc v).Sph := by
    by_contra hv
    obtain ⟨l, hl, hlv⟩ := hcov v hv
    have hlm : l ≠ m := fun h => q.pr.2 (h ▸ hl)
    have cop : Nat.Coprime l m := (Nat.coprime_primes (hT l hl) q.pr.1).2 hlm
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
    have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
      have h2 : (a : 𝓞 k) * (l : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
      rw [← h2]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hlv) (v.asIdeal.mul_mem_left _ hmv)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨P', h1, h0, h2⟩ := (BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.quadratic_base_change_weight_zero hGA1) k k' s σ η C N Pi hN hRA ⟨v, hv, x, hx, hne⟩
  exact ⟨C.le, P', h1, h0, h2⟩
end ResidualFieldFrobenius
end Crystallinity
end
end
