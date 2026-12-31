import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.ModuliDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.IntegralModel
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.Main
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace Crystallinity.ShimuraVarietyDatum
open UnitaryShimuraModels UnitaryShimuraModels.ModelsAtPlaces UnitarySimilitudeShimura UnitarySimilitudeShimura.B1

theorem over_structureMap {k : Fld} [NumberField k] {D : Dat k} {w : Pl k} (l : Loc D w) : l.LiesOverPlace₃ (sW w) := fun x hx =>
  (IsLocalization.AtPrime.to_map_mem_maximal_iff (UnitarySimilitudeShimura.LocalizedIntegers w) w.asIdeal x).2 hx

variable (c : UnitaryAlgebraSetting)

theorem proj_at (dq : DivisionPlaceOverPrime) (sp : ShProjE) (sp0 : UnitaryShimuraModels.ShProj) (sat : PELDatumExistence.Sat c.b)
    (stab : ∀ u, conjPlace c.k u ≠ u → PELDatumExistence.Stab c.b u) {w : Pl c.k} {ψ : Spl c.B c.D.N w} {l : Loc c.D w} {i : Lev c.D}
    (hl : c.b.IsLoc l ψ) (hs : SplitE c.E₀ w) (hi : l.Good i) (S : Sh i (sW w)) : UnitaryShimuraModels.IsProj S.f := by
  by_cases far : Far c.S w
  · exact PointsWithModels.proj hi S sp0 far
  · obtain ⟨s, hsS⟩ := c.dat.ne
    have : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 c.k) ∈ w.asIdeal ∧ (p : 𝓞 c.k) ∈ s.asIdeal := by
      by_contra h
      exact far ⟨s, hsS, fun p hp hw hps => h ⟨p, hp, hw, hps⟩⟩
    obtain ⟨p, hp, hpw, hps⟩ := this
    obtain rfl : p = l.p := prime_eq hp l.prime hpw l.p_mem
    obtain ⟨cc, h1, h2⟩ := dq c.k c.E₀ c.B c.C c.S c.I.φ c.D c.b w l ψ s c.base c.one_lt c.dat sat stab hs hl hsS hps
    haveI := PointsWithModels.localRing_dvr w
    haveI := PointsWithModels.charZero_ow w
    haveI := PointsWithModels.auxiliary_finiteness w
    exact sp _ c.D w l cc i _ _ S (PointsWithModels.toLocalRing_injective w) (PointsWithModels.ok_of_good₂ w l hi) h1 h2 (over_structureMap l)

theorem first (hBD : PELDatumDictionary) (hMo : ModelExP) (hMC : ModelConj) (hSh : ShEx) (dq : DivisionPlaceOverPrime) (sp : ShProjE) (sp0 : UnitaryShimuraModels.ShProj)
    (sat : PELDatumExistence.Sat c.b) (stab : ∀ u, conjPlace c.k u ≠ u → PELDatumExistence.Stab c.b u) (T : UnitarySimilitudeShimura.Tower c.C c.I) (lk : ShimuraTowerIdentification₂ c T)
    (w : Pl c.k) (ψ : Spl c.B c.D.N w) (K₁ : Subgroup (UnitarySimilitudeGroupType c.B c.C)) (hs : SplitE c.E₀ w)
    (ho : IsOpen (K₁ : Set (UnitarySimilitudeGroupType c.B c.C))) (hc : IsCompact (K₁ : Set (UnitarySimilitudeGroupType c.B c.C))) (hg : GoodAt c.E₀ K₁ ψ) :
    ∃ K ≤ K₁, T.sm K ∧ GoodAt c.E₀ K ψ ∧ Nonempty (Model T c.E₀ K ψ) := by
  have top : IsTopologicalGroup (UnitarySimilitudeGroupType c.B c.C) := UnitarySimilitudeShimura.AdelicSimilitudeGroup.tg
  obtain ⟨-, -, -, -, d5⟩ := hBD c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base
  obtain ⟨l, ψ₀, hl⟩ := c.loc w hs ⟨ψ⟩
  obtain ⟨-, -, -, -, e5, e6, e7⟩ := d5 w l ψ₀ hl hs
  obtain ⟨h, hA, hcw⟩ := e7 ψ
  obtain ⟨i, hi, hle⟩ := e6 _ (isOpen_conjSubgroup₂ h⁻¹ ho) (good_conj hA hcw hg)
  obtain ⟨S⟩ := (hSh c.k c.D i (LocalizedIntegers w) (sW w) (GenericFibreUniqueness.injective_toLocalRing w) (admissible_of_good c l hi)).1
  obtain ⟨M₀, -⟩ := hMo c T lk w l ψ₀ i S hl hs (proj_at c dq sp sp0 sat stab hl hs hi S) hi
  obtain ⟨gd, M', -⟩ := hMC c.k c.E₀ c.B c.D.N c.C c.I T (c.b.K i) w ψ₀ ψ h M₀ (sm_level_of_shimuraTowerIdentification c lk i) hcw
  refine ⟨cj h (c.b.K i), fun x hx => ?_, (lk.sm _).2 ⟨i, h, rfl⟩, gd (e5 i hi), ⟨M'⟩⟩
  rw [mem_conjSubgroup₂] at hx
  have := hle hx
  rw [mem_conjSubgroup₂, inv_inv] at this
  simpa [mul_assoc] using this

theorem shVarE_of (hUN : UnitarySimilitudeShimura.AbelianUniformisation) (hBr : ExistsSaturatedStableDatum) (hBD : PELDatumDictionary) (hTw : TowerEx) (hMo : ModelExP)
    (hMC : ModelConj) (hAf : AffEx) (hMW : InfinitelyManySplitPlaces) (hSh : ShEx) (sp0 : UnitaryShimuraModels.ShProj) (dq : DivisionPlaceOverPrime) (sp : ShProjE) : ShVarE := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S base _ odd one dat
  let φ₀ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨D, b, rfl, sat, stab, hloc, hdiv⟩ := hBr k E₀ B N C S φ₀ base one dat
  obtain ⟨ψ, h1, h2⟩ := dat.definite (φ₀.comp (algebraMap k Qb))
  let I : UnitarySimilitudeShimura.Inf k B D.N := ⟨φ₀, ψ, ⟨h1, h2⟩⟩
  obtain ⟨sg, hsg, u1, u2⟩ := hUN
  let c : UnitaryAlgebraSetting := { k := k, E₀ := E₀, B := B, C := C, S := S, D := D, I := I, b := b, base := base, one_lt := one,
                                     odd := odd, dat := dat, loc := hloc, div := hdiv, sg := sg, hsg := hsg, un1 := u1, un2 := u2 }
  obtain ⟨T, ⟨lk⟩⟩ := hTw c
  have hMo' : ModelEx := fun c T L w l ψ i S loc spl far hi =>
    hMo c T L w l ψ i S loc spl (PointsWithModels.proj hi S sp0 far) hi
  exact ⟨I, T, fun w ψ K₁ hs ho hc hg => first c hBD hMo hMC hSh dq sp sp0 sat stab T lk w ψ K₁ hs ho hc hg,
    (ModelsAtPlaces.core c hBD hMo' hMC hAf hMW hSh T lk).2⟩

open UnitaryShimuraModels.Done in
theorem modelExP : ModelExP :=
  modelExP_of ⟨⟨moduliObjectBaseChange_holds, shEx, levelStructureCalculus_holds₂, entry, relCalc, modelUniquenessDescent_holds, specL_holds, clos_holds⟩, redCalc, wSpec, igCalc, igRed,
    liftUniq, liftEx, locAlg_holds⟩ existsLocalSetting_holds shSmooth (genPure_of perEx) genFib heckeMap glue_holds₂ pelDatumDictionary_holds₂ corrEx
    lieMdl lieScalEx towerPointCalculus_holds unIff

open UnitaryShimuraModels.Done in
theorem shVarE (h1 : DivisionPlaceOverPrime) (h2 : ShProjE) : ShVarE :=
  shVarE_of UnitarySimilitudeShimura.un existsSaturatedStableDatum₂ pelDatumDictionary_holds₂
    (tower_exists shEx heckeMap genFib (genSmooth_of perEx pelDatumDictionary_holds₂) glue_holds₂ relCalc act entry levelStructureCalculus_holds₂ pelDatumDictionary_holds₂ towerPointCalculus_holds
      uniformisationExists_holds₂ unIff cmPointsAlgebraic_holds₂)
    modelExP modelConj_holds
    (affEx_of_hodgeBundleAmple shEx shProj hodgeBundleExists_holds₂ perEx (UnitarySimilitudeShimura.amp UnitarySimilitudeShimura.poincareSeriesOnBall_holds) ampleSpread_holds hasse genFib (genSmooth_of perEx pelDatumDictionary_holds₂)
      shimuraFieldBaseChange_holds moduliObjectBaseChange_holds)
    manyW_holds shEx shProj h1 h2
end Crystallinity.ShimuraVarietyDatum
