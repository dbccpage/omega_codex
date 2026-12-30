import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.UnitaryGroupDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.AscentDescent

open scoped Matrix Classical NumberField Topology UnitaryBaseChange SimpleTraceFormula LocalHarmonicAnalysis
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces Kw)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG FixesSphericalVector)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (IsIrreducibleSubrepresentation rationalUnitaryInclusion)
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
open AutomorphyLifting.U (IsGaloisRepresentationOfConstituent)
namespace T
def Gal : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (n : ℕ) (ι : Ql l ≃+* ℂ)
  (lw : AlgebraicWeight₂ (A0 K n)) (D : DefiniteUnitaryForms₂ lw), IsDefiniteUnitaryBaseField l (n + 1) K →
  (∀ π, IsConjSelfDualSphericalInert lw.a π → ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ D.IsUnitaryBaseChange₃ Y π) ∧ ∀ Y, IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
    (∀ π, D.IsUnitaryBaseChange₃ Y π → IsConjSelfDualSphericalInert lw.a π ∧ ∃ r, IsGaloisRepresentationOfConstituent ι D Y r (fun w => π.loc w) ∧ IsAttachedHalfExponent π ι (hf (n + 1)) r) ∧
    ((¬ ∃ π, D.IsUnitaryBaseChange₃ Y π) → ∃ r σ, IsGaloisRepresentationOfConstituent ι D Y r σ ∧ ¬ Irr (CharactersWithLocalConditions.Gal K) (gen r))
def Asm : Prop := U.T.Soft → U.T.Coef → U.T.Span → U.T.Loc → U.T.Glob → Gal → U.T.SphericalHeckeEigenvalueIsotypic → U.T.WeightsAndFormSpacesExist → UnitaryFormsExistEveryRank
end T
namespace GaloisAscentDescent
variable {K : Fld} [NumberField K] [IsCMField K] {n l : ℕ} [Fact l.Prime]

theorem hp_eq {π : Cusp K (Fin (n + 1))} {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (h : Ov w P) (hP : P.IsMaximal) :
    hp π (hf (n + 1)) P hP = UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (π.loc w)) := by
  have e := S1.place_eq_of_over h hP
  have q := S1.residueCard_eq_absNorm₁₀ h
  simp only [hp, UnitaryTraceFormula.NormalizedHeckePolynomial]
  rw [e, q]
  have e2 : SymplecticTransfer.qv w = Ideal.absNorm w.asIdeal := rfl
  have e3 : (((hf (n + 1) : ℤ) : ℂ)) / 2 = (((n + 1 : ℕ) : ℂ) - 1) / 2 := by
    simp [hf]
  rw [e2, Complex.ofReal_natCast, e3]

variable {ι : Ql l ≃+* ℂ} {lw : AlgebraicWeight₂ (A0 K n)} (D : DefiniteUnitaryForms₂ lw)

theorem conjSelfDualSphericalInert_and_attached_of_baseChange (g0 : GaloisRepresentationExistsEveryRank) (hB : IsDefiniteUnitaryBaseField l (n + 1) K) {Y : Submodule ℂ D.M.Y} {π : Cusp K (Fin (n + 1))}
    (hb : D.IsUnitaryBaseChange₃ Y π) : IsConjSelfDualSphericalInert lw.a π ∧ ∃ r, IsGaloisRepresentationOfConstituent ι D Y r (fun w => π.loc w) ∧ IsAttachedHalfExponent π ι (hf (n + 1)) r := by
  obtain ⟨hc, hs, hl⟩ := hb
  have i0 := U.UnitaryFieldDictionary.isConjSelfDualSphericalInert_of_cohomological hB.fd hc hs
  obtain ⟨⟨r, at', ss⟩, cm⟩ := g0 l (n + 1) K ι π (Nat.succ_pos n) hB.fd i0.conjSelfDual₂ ⟨_, hc.2.2⟩
  obtain ⟨pol, lg⟩ := cm r at' ss
  refine ⟨i0, r, ⟨at'.1, ss, pol, fun P hP ns => ?_, hl, fun w P _ ov lP sp => ?_⟩, at'⟩
  · have nl : (l : Zb) ∉ P := fun m => ns (hB.ell P hP m).1
    exact ((lg P hP nl).1 (i0.inert P hP ns)).1
  · rw [← hp_eq ov ov.1]
    exact (lg P ov.1 lP).1 ⟨ov.1, by rwa [S1.place_eq_of_over ov ov.1]⟩
end GaloisAscentDescent

theorem gal (g0 : GaloisRepresentationExistsEveryRank) (hD : UnitaryTraceFormula.Down) (hG : UnitaryTraceFormula.GaloisDefiniteAllForms) (hI : UnitaryTraceFormula.UpIrr) (hL : U.T.Loc) : T.Gal := by
  intro l _ K _ _ n ι lw D hB
  refine ⟨fun π h => hD K n (U.baseField_conditions_and_split_over_ell hB).1 lw D π (U.UnitaryFieldDictionary.coh_of h) (U.UnitaryFieldDictionary.sphIn_of hB.fd h), fun Y hY sY =>
    ⟨fun π hb => GaloisAscentDescent.conjSelfDualSphericalInert_and_attached_of_baseChange D g0 hB hb, U.UnitaryFieldDictionary.exists_reducible_galoisRepresentation_of_no_baseChange D hG hI hL hB hY sY⟩⟩
end AutomorphyLifting.E
