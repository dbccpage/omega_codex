import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.TwistedEigenvalues
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.EigensystemData
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev localComponentGL)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology latticeCoefficientCohomology tN principalLevel₂ TS heckeEigensystemOfHom IsSph parabolicRationalPoints Flags)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated dies_of_linearEquiv₂ dies_ker_prod dies_fst_of_prod dies_snd_of_prod)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist (twist_map twist_dbl map_finsum_inj ideal_mono op_comp pull_ideal)
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN SymmetricSpaceGL₂ ιN δN A0 LatticeDatumChoices₃ loI IsStandardCuspSystem₂)
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGaloisProofs.t5_a2i (nu_loc nu_lev nu_prod groupIso_apply_inverse inverse_apply_groupIso eN_injective₂ eN_surjective₂ map_op tw_iso)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.t5_top
attribute [local instance] loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem dies_cohomology_parabolicSubgroup (hF : AutomorphicCohomology.Flat) (hCalc : AutomorphicCohomology.Calc) (hD : AutomorphicCohomology.DeRhamIsomorphism) (hCoh : AutomorphicCohomology.CohIso) (hZ : AutomorphicCohomology.ZSplit) (hTw : AutomorphicCohomology.TwChar)
    (hN : ArtinGalois.ArchimedeanStandardDatum.CohomologyStatementTotallyComplex) (u : GeneralLinearDatum₂ l) (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ) (hWa : ArtinGalois.RCt.IsAlgebraicRepresentationGL W)
    (hWe : ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) {L : Level ℂ (GLa E (n + 1))}
    {S : Finset (Pl E)} (hLS : ArtinGalois.RCt.IsLevelOutsideGL L S) {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (a' : (pulledBackGeneralLinearLevel L).Act T)
    (hc : OperatorCoefficientsRelated (-l.ex / 2) a a') (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T)
    (hs : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 (n + 1), ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j))
    (hI : ¬ ArtinGalois.RCt.IsIsobaricSystem (n + 1) 2 S fun v j => θ (s v j)) (σ : Finset ℕ) (hσ : ArtinGalois.RCt.ParabolicCohomologyVanishing₂ E (n + 1) 2 σ)
    {Δ : Subgroup (GiN E n × GfN E n)} (hΔ : ∀ x, x ∈ Δ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) σ) (j : ℕ) :
    LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w Δ a' j) := by
  have hLS' : AutomorphicCohomology.IsProductLevelGL L S := ⟨hLS.prod, hLS.ker⟩
  obtain ⟨m, m0, hLP', hle, hχ⟩ := ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.sph_lev L S hLS'
  have hLP : ArtinGalois.RCt.IsLevelOutsideGL (principalLevel₂ (n + 1) m) S := ⟨hLP'.prod, hLP'.ker⟩
  obtain ⟨b, hb⟩ := ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.sph_act (principalLevel₂ (n + 1) m) S hLP'
  have hC := hN hCoh hZ hTw E n l u
  obtain ⟨oL, cL, -, -⟩ := hC L S hLS
  obtain ⟨oP, cP, -, hP⟩ := hC (principalLevel₂ (n + 1) m) S hLP
  obtain ⟨b', hb', hcoh⟩ := hP _ b
  obtain ⟨disc, e0', e1'⟩ := hcoh σ Δ W hWe hΔ
  let s' : {v : Pl E // v ∉ S} × Fin (n + 1) → T := fun p => s p.1.1 (p.2.val + 1)
  let θ₀ : TS S (n + 1) →ₐ[ℂ] ℂ := θ.comp (MvPolynomial.aeval s')
  have hI' : ¬ ArtinGalois.RCt.IsIsobaricSystem (n + 1) 2 S (heckeEigensystemOfHom θ₀) := fun h => hI (iso_congr (fun v hv k hk => by
    obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
    have hh : v ∉ S ∧ 1 ≤ k ∧ k ≤ n + 1 := ⟨hv, k1, k2⟩
    rw [heckeEigensystemOfHom, dif_pos hh]
    simp only [θ₀, AlgHom.comp_apply, MvPolynomial.aeval_X, s']
    congr 2
    omega) h)
  have D := fun k => hσ S m b l.δ W θ₀ k m0 hb hWa hI'
  have key : LocalisationVanishes (RingHom.ker θ₀) (latticeCoefficientCohomology u.w Δ b' j) := by
    cases j with
    | zero => obtain ⟨f⟩ := e0'; exact dies_of_linearEquiv₂ _ f.symm (D 0)
    | succ j => obtain ⟨f⟩ := e1' j; exact dies_of_linearEquiv₂ _ f.symm (dies_ker_prod θ₀ (D _) (D _))
  obtain ⟨t, ht, hk⟩ := key
  have hL' : ∀ x, x ∈ (principalLevel₂ (E := E) (n + 1) m).ideal → x ∈ L.ideal := fun x hx => ideal_mono hle (fun u => hχ u) hx
  have hab : a.op (MvPolynomial.aeval s' t) - b.op t ∈ L.ideal := op_comp hL' a b s' (fun p => by
    have e1 : ArtinGalois.RCt.IsSphericalHeckeOperatorGL a p.1.1 (p.2.val + 1) (s' p) := hs _ p.1.2 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have e2 := hL' _ (hb p)
    have := sub_mem e1 e2
    rwa [sub_sub_sub_cancel_right] at this) t
  refine ⟨MvPolynomial.aeval s' t, fun e => ht e, fun x => ?_⟩
  exact AutomorphicCohomology.HeckeLevelKilling.lvl_kill u.w u.groupStructure₃ hCalc hF hD u.lie.star disc oL oP cL cP (L := pulledBackGeneralLinearLevel L) (L' := pulledBackGeneralLinearLevel (principalLevel₂ (n + 1) m))
    (fun x hx => hle hx) (fun v => (hχ ⟨_, v.2⟩).symm) a' b' _ t j (cmp_ops hc hb' (nu_lev hLS _) hab) hk x
theorem mem_par (u : GeneralLinearDatum₂ l) {C : Cusps (SymmetricSpaceGL₂ E n) (latticeImage u.d.g) (KfN E n) n} {F : Flags C} (hCu : IsStandardCuspSystem₂ u.d C F)
    (σ : Finset (Fin n)) (hσ : σ.Nonempty) (x : GiN E n × GfN E n) : x ∈ parabolicRationalPoints (latticeImage u.d.g) (F.par σ) ↔
      x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) (σ.image fun j => j.val + 1) := by
  have e : x ∈ parabolicRationalPoints (latticeImage u.d.g) (F.par σ) ↔ x ∈ u.Γ ∧ x.1 ∈ (F.par σ).P := Iff.rfl
  rw [e, F.mem σ hσ]
  refine and_congr_right fun _ => ?_
  simp only [hCu.par, standardParabolic, Subgroup.mem_iInf, Finset.mem_image]
  constructor
  · rintro h i _ ⟨j, hj, rfl⟩
    exact h j hj i
  · intro h j hj i
    exact h i _ ⟨j, hj, rfl⟩
end ArtinGaloisProofs.t5_top
