import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.HighestWeightData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalUniqueness
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.ParameterInduction
open ArtinGalois.RCt
open AutomorphicCohomology (cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology coefficientModule TS principalLevel₂ heckeEigensystemOfHom IsSph CohIso)

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}
theorem iso_mono {S : Finset (Pl E)} {c : Pl E → ℕ → ℂ} (h : IsIsobaricSystem N 2 S c) : IsIsobaricSystem N 1 S c := by
  obtain ⟨B, hB, r⟩ := h
  exact ⟨B, by omega, r⟩
theorem iso_of (o : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (hh : UnitaryTraceFormula.HeckePreservesSpherical) (lo : UnitaryTraceFormula.LocalTraceProperties) (hN : 0 < N) {L : Level ℂ (GLa E N)} {S : Finset (Pl E)} {T : Type}
    [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T) (hL : IsLevelOutsideGL L S)
    (hs : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, IsSphericalHeckeOperatorGL a v j (s v j)) {Pi : Cusp E (Fin N)} {wt : (E →+* ℂ) → Fin N → ℤ}
    (hw : Pi.Wt wt) (hloc : LocEig a θ Pi) : IsIsobaricSystem N 1 S (fun v j => θ (s v j)) := by
  refine ⟨{AutomorphicTensorProduct.cf Pi hN}, by simp, by simp [AutomorphicTensorProduct.rank], ?_, fun v hv => ?_⟩
  · intro π hπ
    rw [Multiset.mem_singleton] at hπ
    subst hπ
    show (Pi.twAbs (((N : ℂ) - N) / 2)).IsRegularAlgebraic
    rw [sub_self, zero_div, AutomorphicRepresentationsGL.twAbs_zero]
    exact ⟨wt, hw⟩
  obtain ⟨y, y0, hfix, heig⟩ := hloc v
  obtain ⟨J, -, hK, hJ⟩ := hL.prod
  obtain ⟨J', -, hJ', hχ⟩ := hL.ker
  have hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), (Pi.loc v).π k y = y := by
    intro k hk
    have m1 : localToAdelicGL v k ∈ L.K := by
      rw [hK]; exact AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J (by rw [hJ v hv]; exact hk)
    have m2 : localToAdelicGL v k ∈ prodGL J' := AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J' (by rw [hJ' v hv]; exact hk)
    rw [hfix k m1, hχ ⟨_, m1⟩ m2]
    simp
  have good : (Pi.loc v).Good := (LocalHarmonicAnalysis.locAll.1 E N Pi v).1.1
  have sph : (Pi.loc v).Sph := ⟨y, y0, hy⟩
  refine ⟨?_, fun k hk => ?_⟩
  · intro π hπ
    rw [Multiset.mem_singleton] at hπ
    subst hπ
    exact sph
  have hf : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k)).Finite := (hh o E v N (UnitaryTraceFormula.tk v N k)).1
  have e1 := heig (s v k) (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k))
    (by rw [← AutomorphicCohomology.DoubleCosetOrbitIsotypic.dbl_map _ _ _ hf]; exact hs v hv k hk)
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ hf] at e1
  have Lc := (lo o hh E N v hN (Pi.loc v) good).2.2.2.2.2.2.2 sph
  have e2 := Lc.2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) k (Finset.mem_Icc.1 hk).2
  have e3 : AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf Pi hN} v = AutomorphicTensorProduct.sat (Pi.loc v) := by simp [AutomorphicTensorProduct.satI]
  rw [e3]
  exact smul_left_injective ℂ y0 (e1.symm.trans e2)

theorem dies_cohomology_parabolic (hCI : CohIso) {σ : Finset ℕ} (hσ : standardParabolic E N σ = ⊤) {L : Level ℂ (GLa E N)} {T : Type} [CommRing T]
    [Algebra ℂ T] (a : L.Act T) (m : Ideal T) {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ) (k : ℕ)
    (h : LocalisationVanishes m (coefficientCohomology a (matRep W) (rationalToAdelicGL₅ E N) k)) :
    LocalisationVanishes m (coefficientCohomology a (matRep (W.comp (standardParabolic E N σ).subtype)) ((rationalToAdelicGL₅ E N).comp (standardParabolic E N σ).subtype) k) := by
  let e : standardParabolic E N σ ≃* GLq E N := (MulEquiv.subgroupCongr hσ).trans Subgroup.topEquiv
  obtain ⟨ψ⟩ := hCI.1 T _ _ e (coefficientModule a (matRep (W.comp (standardParabolic E N σ).subtype)) ((rationalToAdelicGL₅ E N).comp (standardParabolic E N σ).subtype))
    (coefficientModule a (matRep W) (rationalToAdelicGL₅ E N)) (LinearEquiv.refl T _) (fun γ x => rfl) k
  obtain ⟨t, ht, hk⟩ := h
  exact ⟨t, ht, fun x => ψ.injective (by rw [map_smul, hk, map_zero])⟩
theorem dies_cohomology_of_algebraic (hCI : CohIso) (hW : HighestWeightDataExist) {L : Level ℂ (GLa E N)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)
    (θ : T →ₐ[ℂ] ℂ) (k : ℕ) (hl : ∀ (l : WeightWithModels E N) (Wl : GLq E N →* Matrix l.δ l.δ ℂ),
      (∀ γ, Wl γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) →
      LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a (matRep Wl) (rationalToAdelicGL₅ E N) k))
    {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ) (hA : IsAlgebraicRepresentationGL W) :
    LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a (matRep W) (rationalToAdelicGL₅ E N) k) := by
  obtain ⟨r, l, p, s, hsum, hps⟩ := (hW E N).1 δ W hA
  have hex : ∀ j, ∃ Wl : GLq E N →* Matrix (l j).δ (l j).δ ℂ,
      ∀ γ, Wl γ = Matrix.of ((l j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) := fun j => by
    obtain ⟨⟨W', -, h⟩, -⟩ := (hW E N).2 (l j)
    exact ⟨W', h⟩
  choose Wl hWl using hex
  have hp : ∀ j γ x, (p j).mulVecLin (matRep W γ x) = matRep (Wl j) γ ((p j).mulVecLin x) := fun j γ x => by
    simp only [Matrix.mulVecLin_apply, AutomorphicCohomology.SphericalHeckeSystem.matRep_apply, Matrix.mulVec_mulVec, hWl j γ, (hps j γ).1]
  have hs : ∀ j γ x, (s j).mulVecLin (matRep (Wl j) γ x) = matRep W γ ((s j).mulVecLin x) := fun j γ x => by
    simp only [Matrix.mulVecLin_apply, AutomorphicCohomology.SphericalHeckeSystem.matRep_apply, Matrix.mulVec_mulVec, hWl j γ, (hps j γ).2]
  let P := fun j => AutomorphicCohomology.SphericalHeckeSystem.fnHom a (rationalToAdelicGL₅ E N) (matRep W) (matRep (Wl j)) (p j).mulVecLin (hp j)
  let Sx := fun j => AutomorphicCohomology.SphericalHeckeSystem.fnHom a (rationalToAdelicGL₅ E N) (matRep (Wl j)) (matRep W) (s j).mulVecLin (hs j)
  have hx : ∀ x : ArithmeticGroupCohomology.Fn a (δ → ℂ), ∑ j, (Sx j).hom ((P j).hom x) = x := fun x => ArithmeticGroupCohomology.Fn.ext fun g => by
    have e := map_sum (AutomorphicCohomology.SphericalHeckeSystem.evH a (δ → ℂ) g) (fun j => (Sx j).hom ((P j).hom x)) Finset.univ
    refine e.trans ?_
    show ∑ j, (s j) *ᵥ ((p j) *ᵥ x.val g) = x.val g
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
  obtain ⟨f, hf⟩ := hCI.2.1 T (GLq E N) (Fin r) (coefficientModule a (matRep W) (rationalToAdelicGL₅ E N)) (fun j => coefficientModule a (matRep (Wl j)) (rationalToAdelicGL₅ E N))
    P Sx hx k
  have hd : ∀ j, ∃ t : T, t ∉ RingHom.ker θ ∧ ∀ x : coefficientCohomology a (matRep (Wl j)) (rationalToAdelicGL₅ E N) k, t • x = 0 :=
    fun j => hl (l j) (Wl j) (hWl j)
  choose t ht hk using hd
  refine ⟨∏ j, t j, fun hm => ?_, fun x => hf ?_⟩
  · rw [RingHom.mem_ker, map_prod] at hm
    obtain ⟨j, -, e⟩ := Finset.prod_eq_zero_iff.1 hm
    exact ht j (RingHom.mem_ker.2 e)
  · rw [map_smul, map_zero]
    funext j
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ j)
    rw [Pi.smul_apply, e, mul_comm, mul_smul, hk j, smul_zero]
    rfl
theorem principalLevel_isLevel (o : UnitaryTraceFormula.LocalOrbitalIntegralBasics) {m : Pl E → ℕ} {S : Finset (Pl E)} (hm : ∀ v ∉ S, m v = 0) : IsLevelOutsideGL (principalLevel₂ (E := E) N m) S := by
  have J : IsLev fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) := by
    refine ⟨fun w => ⟨((o E w N).2.2.2.2.2.1 (m w)).1, (Subgroup.closure_le _).2 fun g hg => hg.1⟩, ?_⟩
    refine S.finite_toSet.subset fun w hw => ?_
    by_contra c
    exact hw (by
      show UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) = _
      rw [hm w c]; exact (o E w N).2.2.2.2.1)
  have K : ∀ w ∉ S, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) = SymplecticTransfer.IntegralGLSubgroup w (Fin N) := fun w hw => by
    rw [hm w hw]; exact (o E w N).2.2.2.2.1
  exact ⟨⟨_, J, rfl, K⟩, ⟨_, J, K, fun x _ => rfl⟩⟩
theorem isWt_of (l : WeightWithModels E N) (Wl : GLq E N →* Matrix l.δ l.δ ℂ)
    (h : ∀ γ, Wl γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) : IsWt l.a (matRep Wl) := by
  refine ⟨l, LinearEquiv.refl ℂ _, rfl, fun γ v p => ?_⟩
  show (Wl γ *ᵥ v) p = _
  rw [h γ]
  rfl
variable (E N) in
def sOf (S : Finset (Pl E)) (v : Pl E) (k : ℕ) : TS S N :=
  if h : v ∉ S ∧ 1 ≤ k ∧ k ≤ N then MvPolynomial.X (⟨v, h.1⟩, ⟨k - 1, by omega⟩) else 0
theorem sOf_sys {S : Finset (Pl E)} (θ : TS S N →ₐ[ℂ] ℂ) : (fun v j => θ (sOf E N S v j)) = heckeEigensystemOfHom θ := by
  funext v j
  unfold sOf heckeEigensystemOfHom
  split_ifs <;> simp
theorem sOf_sph {S : Finset (Pl E)} {L : Level ℂ (GLa E N)} (a : L.Act (TS S N)) (ha : IsSph a) :
    ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, IsSphericalHeckeOperatorGL a v j (sOf E N S v j) := by
  intro v hv j hj
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  have e : sOf E N S v j = MvPolynomial.X (⟨v, hv⟩, ⟨j - 1, by omega⟩) := dif_pos ⟨hv, h1, h2⟩
  have q : IsSphericalHeckeOperatorGL a v (j - 1 + 1) (MvPolynomial.X (⟨v, hv⟩, ⟨j - 1, by omega⟩)) := ha (⟨v, hv⟩, ⟨j - 1, by omega⟩)
  rw [Nat.sub_add_cancel h1] at q
  rw [e]
  exact q

theorem parDAll_of (hW : HighestWeightDataExist) (hP : Step) (hT : TopOf) : ParDAll := by
  intro E _ _ N₀ hN₀
  have Q : ∀ N, 0 < N → ∀ σ, ParabolicCohomologyVanishing₂ E N 1 σ := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN σ
      have hTopE := hT E N hN (fun σ h => hP E N (fun N' hlt hp σ => ih N' hlt hp σ) σ h)
      intro S m a δ _ _ W θ k hm ha hA hn
      by_cases hσ : ∃ j ∈ σ, 0 < j ∧ j < N
      · exact hP E N (fun N' hlt hp σ => ih N' hlt hp σ) σ hσ S m a δ W θ k hm ha hA (fun h => hn (iso_mono h))
      · refine dies_cohomology_parabolic AutomorphicCohomology.cohIso_holds (AutomorphicCohomology.SphericalHeckeSystem.parS_eq_top_of_not_exists E N σ hσ) a _ W k
          (dies_cohomology_of_algebraic AutomorphicCohomology.cohIso_holds hW a θ k (fun l Wl hWl => ?_) W hA)
        by_contra hnd
        have hLv := principalLevel_isLevel (N := N) UnitaryTraceFormula.os0 hm
        obtain ⟨-, Pi, hPi, hloc⟩ := hTopE l.a _ (matRep Wl) (principalLevel₂ N m) S (TS S N) a θ (sOf E N S) k (isWt_of l Wl hWl) hLv
          (sOf_sph a ha) hnd (fun h => hn (by rw [← sOf_sys]; exact iso_mono h))
        exact hn (by
          have := iso_of UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 UnitaryTraceFormula.localTraceProperties_holds hN a θ (sOf E N S) hLv (sOf_sph a ha) hPi hloc
          rwa [sOf_sys] at this)
  exact ⟨fun σ => Q N₀ hN₀ σ, fun σ hσ => hP E N₀ (fun N' _ hp σ => Q N' hp σ) σ hσ⟩
end ArtinGaloisProofs.ParameterInduction
