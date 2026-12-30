import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.EigenclassLemmas
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology latticeCoefficientCohomology Form HasFormDegree)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist (twist_map)
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN SymmetricSpaceGL₂ ιN δN A0 LatticeDatumChoices₃ loI)
open scoped ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.t5_a2i
attribute [local instance] loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem wt_red (hH : ArtinGalois.RCt.HighestWeightDataExist) {wt : (E →+* ℂ) → Fin (n + 1) → ℤ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GLq E (n + 1)) V} (hw : ArtinGalois.RCt.IsWt wt ρ) :
    ∃ (l : ArtinGalois.RCt.WeightWithModels E (n + 1)) (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ),
      l.Uni ∧ l.a = wt ∧ ArtinGalois.RCt.IsAlgebraicRepresentationGL W ∧ (∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) ∧
      ∃ e : V ≃ₗ[ℂ] (l.δ → ℂ), ∀ γ v, e (ρ γ v) = matRep W γ (e v) := by
  obtain ⟨l₀, e₀, ha, he⟩ := hw
  obtain ⟨-, l, P, P', hla, hPP, hPP', hPe, hU⟩ := (hH E (n + 1)).2 l₀
  obtain ⟨⟨W, hW, hWe⟩, -⟩ := (hH E (n + 1)).2 l
  refine ⟨l, W, hU, hla.trans ha, hW, hWe, e₀.trans (Matrix.toLin'OfInv hPP' hPP), fun γ v => ?_⟩
  show P *ᵥ e₀ (ρ γ v) = W γ *ᵥ (P *ᵥ e₀ v)
  have e1 : e₀ (ρ γ v) = Matrix.of (l₀.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) *ᵥ e₀ v := by
    funext p
    rw [he γ v p]; rfl
  rw [e1, Matrix.mulVec_mulVec, hPe, hWe, Matrix.mulVec_mulVec]
variable [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem eig_Y (u : GeneralLinearDatum₂ l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hLS : ArtinGalois.RCt.IsLevelOutsideGL L S) {T : Type} [CommRing T]
    [Algebra ℂ T] {a : L.Act T} {a' : (pulledBackGeneralLinearLevel L).Act T} {x : ℝ} (hc' : OperatorCoefficientsRelated (-x) a a') {Pi : Cusp E (Fin (n + 1))}
    (y : ∀ w, (Pi.loc w).Y) (eW : ∀ w, (Pi.loc w).Y ≃ₗ[ℂ] ((Pi.twAbs (x : ℂ)).loc w).Y)
    (eW1 : ∀ w r z, ((Pi.twAbs (x : ℂ)).loc w).π.asAlgebraHom r (eW w z) =
      eW w ((Pi.loc w).π.asAlgebraHom (twist ((nuH E (n + 1) x).comp (localToAdelicGL w)) r) z)) {Y : u.M.Y}
    (YE : ∀ t w r (s : ℂ), MonoidAlgebra.mapDomain (eN E n) t - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal →
      ((Pi.twAbs (x : ℂ)).loc w).π.asAlgebraHom r (eW w (y w)) = s • eW w (y w) → u.M.π.asAlgebraHom t Y = s • Y)
    (t : T) (w : Pl E) (r : MonoidAlgebra ℂ (GLv (Fin (n + 1)) w)) (s : ℂ)
    (hr : a.op t - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal)
    (hs : (Pi.loc w).π.asAlgebraHom r (y w) = s • y w) : u.M.π.asAlgebraHom (a'.op t) Y = s • Y := by
  refine YE (a'.op t) w (twist ((nuH E (n + 1) (-x)).comp (localToAdelicGL w)) r) s ?_ ?_
  · rw [map_op hc', ← twist_map, ← map_sub]
    exact twist_ideal L _ (nu_lev hLS _) hr
  · have hinv : (nuH E (n + 1) (-x)).comp (localToAdelicGL w) = ((nuH E (n + 1) x).comp (localToAdelicGL w))⁻¹ := by
      ext g
      rw [nu_neg]; rfl
    rw [eW1, hinv, AutomorphicCohomology.CharacterTwistCohomology.twist_inv, hs, map_smul]
end ArtinGaloisProofs.t5_a2i
