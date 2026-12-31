import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Assembly
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.IwahoriLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.BigImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.DegreeOnePlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.ResidualPotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.UnramifiedField
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.TracesAndEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SphericalAtResidualPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.BigImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.UnipotentMatrices
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.GlobalRingFibre
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.CoprimeOrderLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.AdjointModule
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.UnramifiedFamily
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.OrdinaryFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.MultisetTilings
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.FlatLift
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DeterminantOnDisc
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CompatibleSystems
section
namespace TotallyRealModularity
theorem formT : FormOfRepresentationOverModel := formTOf RamanujanSelberg.tr weightTwoIffInfinitesimalCharacter_holds cc upC (toWeightTwoOfLowering_holds GT.main low)
theorem pairT : Pair := pairOf CyclicBaseChange.T.op.aiW CyclicBaseChange.T.op.bcW adj trEq' baseChangeInductionTraces_holds
theorem memT : Mem := memOf CyclicBaseChange.T.op.aiW CyclicBaseChange.T.op.bcW adj (CyclicBaseChange.bcF CyclicBaseChange.T.op.core.gl) trEq' baseChangeInductionTraces_holds
theorem exactnessAtSplitPlacesAndInfinity_holds : ExactnessAtSplitPlacesAndInfinity := exaOf LocalLanglandsCorrespondence.Top.theoremC BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (CyclicBaseChange.bcF CyclicBaseChange.T.op.core.gl)
theorem cycD : CyclicDescentTotallyReal := cycDOf SolubleTowers.M.ac LocalLanglandsCorrespondence.Top.theoremC CyclicBaseChange.T.op.aiW CyclicBaseChange.T.op.bcW adj (CyclicBaseChange.bcF CyclicBaseChange.T.op.core.gl) trEq' baseChangeInductionTraces_holds
theorem eg2 (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) : DisjointFieldsGaloisDescent := rankTwoAutomorphyOfInputs_holds g CyclicBaseChange.T.op.aiW bcX (cuspCMOf chebotarevDegreeOne_holds) pairT memT exactnessAtSplitPlacesAndInfinity_holds cc
theorem solD (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) : SolubleDescentTotallyReal := solDOf g cycD cc
theorem residual_potential_modularity_totallyReal (M : ModularityTotallyRealSubfields) (A : CurveA) : ResidualPotentialModularityTotallyReal := residualPotModularityImplication_holds A M (iwahoriLevelBaseChange_holds CyclicBaseChange.tb0) inertia_preserves_SL2_holds splitAbsorbingFieldTower_holds solB cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds gm
theorem fm2 (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (L : UnramifiedLiftingStep) : FontaineMazurRankTwo₂ :=
  fontaineMazurUnramifiedImplication_holds (potentialModularityImplication_holds (residual_potential_modularity_totallyReal M A) L RankTwoModularityLifting.uni inertia_preserves_SL2_holds adequate_conj_SL2_holds) (eg2 g) (solD g) inertia_preserves_SL2_holds adequate_conj_SL2_holds
theorem sphL (M : ModularityTotallyRealSubfields) (A : CurveA) (L : UnramifiedLiftingStep) : SphericalAtResidualPrime :=
  sphLOf (residual_potential_modularity_totallyReal M A) L RankTwoModularityLifting.uni inertia_preserves_SL2_holds adequate_conj_SL2_holds LocalLanglandsCorrespondence.Top.theoremC BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ adj trEq' bcX (cuspCMOf chebotarevDegreeOne_holds)
theorem fontaineMazurOrd_of_modularity (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (S : ShapeO) (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrd :=
  fontaineMazurOrdImplication_holds O (fm2 M g A L) S potOf formT mdlEx lat
theorem serreOrd (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (S : ShapeO) (L : UnramifiedLiftingStep) (K : LiftF) : SerreOrd :=
  serreOf K (fm2 M g A L) S potOf formT mdlEx
theorem fontaineMazurOrdL_of_modularity (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (S : ShapeO) (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrdinaryLevelPrimeToP :=
  fontaineMazurOrdLatticeImplication_holds O (fm2 M g A L) (sphL M A L) S potOf formT mdlEx lat
theorem serreOrdL (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (S : ShapeO) (L : UnramifiedLiftingStep) (K : LiftF) : SerreOrdinaryLevelPrimeToP :=
  serreLOf K (fm2 M g A L) (sphL M A L) S potOf formT mdlEx
end TotallyRealModularity
end
section
namespace TotallyRealModularity.KhareWintenbergerLifts
theorem kw : T.KhareWintenbergerFixedDet₂ := khareWintenberger_implication TotallyRealModularity.glob TotallyRealModularity.ad0 TotallyRealModularity.pres TotallyRealModularity.cnt (obsOf PolarisedDeformation.GreenbergWilesCohomology.obstruction_bound_odd)
end TotallyRealModularity.KhareWintenbergerLifts
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (Lim Pt van V One Cls AreUniversalLocalLifts IsGeometricallyIrreducibleSet quotientKrullDim)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies TotallyRealModularity.KhareWintenbergerLifts
noncomputable section
namespace TotallyRealModularity

theorem liftOf' (Sh : ShapeO) (Po : UniformUnramifiedFieldImplication) : KhareWintenbergerLifts.T.LiftOf := by
  rintro ⟨C₁, hPMR⟩ keep ⟨C₂, hBig⟩ kw lA lB dich ⟨C₃, hLL⟩ ⟨C₄, hFU⟩
  refine ⟨C₁ + C₂ + C₃ + C₄ + 5, ?_⟩
  intro l _ F r tF hC spl res ord
  have lp : l.Prime := Fact.out
  have l5 : 5 ≤ l := by omega
  have fF := tF.1
  have uF : UnramIn l F := Pg.unramIn_of_SplC spl
  have pp : IsPotentiallyPeuRamifiee F r := Po Sh l F r (by omega) fF spl res ord
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  let i : ZMod l →+* kl l := ZMod.castHom (dvd_refl l) (kl l)
  obtain ⟨hr, Nr, fNr, kr⟩ := res.fz
  obtain ⟨B₁, hB₁⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  have unrF : ∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → Unram F P r := fun P m o g hg => kr g ⟨hg.2, hB₁ P m o hg.1⟩
  let B₀ := B₁.erase l
  obtain ⟨K, E₀, nK, U, π, hM, hU1, hU2, -⟩ := hPMR l F F F ι r B₀ tF (by omega) uF res pp (by simp [B₀]) fF fF
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  let s : Rep 2 (ZMod l) := dual r
  let ρb : Rep 2 (kl l) := push i s
  have hs : IsHom (Gal F) s := LocalLiftingRing.IsHom.dual hr
  have hb : IsHom (Gal F) ρb := LocalLiftingRing.IsHom.push i hs
  have s1 : ∀ g, r g = 1 → s g = 1 := fun g => DecompositionGroupFamilies.dual_one
  have hb1 : ∀ g, s g = 1 → ρb g = 1 := fun g h => by simp [ρb, push, h]
  have hd : ∀ g ∈ Gal F, eb l g * (s g).val.det = 1 := fun g hg => by rw [← res.det g hg]; exact dual_det g
  choose R₀ hR₀ using fun g => exists_map_residue_eq (ρb g)
  have hR : red R₀ = ρb := funext hR₀
  have dualL : ∀ H, DualRed H R₀ r := fun H => ⟨i, 1, fun g _ => by
    rw [hR]; simp only [inv_one, Units.val_one, one_mul, mul_one]; rfl⟩
  have bs := hM.bs
  have imaginaryQuadratic₂ : ImaginaryQuadratic E₀ := by
    obtain ⟨-, ⟨d, δ, hd, h2, e⟩, -⟩ := bs
    exact ⟨d, δ, by omega, h2, e⟩
  have fE := imaginaryQuadratic₂.fd
  have gL : GalOver F (K ⊔ E₀) := Pg.go_sup hM.gal fun g _ h hh => Pg.conj_mem_galois_imaginaryQuadratic imaginaryQuadratic₂ g hh
  have uL := Pg.unramIn_sup hM.unr (Pg.unramIn_of_SplC hM.spl)
  obtain ⟨rL, -, c, hc, e1, e2⟩ := keep l F (K ⊔ E₀) r l5 inferInstance gL uL res
  obtain ⟨bg, -⟩ := hBig l (K ⊔ E₀) R₀ r (by omega) rL (dualL _)
  rw [hR] at bg
  have cg := hM.cg R₀ (dualL _)
  rw [hR] at cg
  have tr0 : (ρb c).val.trace = 0 := by
    have := Pg.red_tr (dualL (Gal (K ⊔ E₀))) hc e2
    rwa [hR] at this
  obtain ⟨E₁, f₁, hE₁⟩ := hFU l K E₀ ι U π ρb bs (by omega) hM.unr hM.spl hM.lv hM.lev cg (hb.mono (Gal_anti hM.gal.1)) bg
    ⟨c, hc, Pg.eps_neg e1, tr0⟩ fun P h g hg => hb1 _ (s1 _ (hM.triv P h g hg))
  obtain ⟨T, rT, nT, mem, cov⟩ := T_ex (l := l) fF B₀
  obtain ⟨E, le1, fE', lg⟩ := E_ex fF E₁ f₁ T
  have hX : ∀ g, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g := fun g => exists_map_residue_eq_map fE' i (s g)
  have ovr : ∀ H : Subgroup G, H ≤ Gal F → Over E H ρb := fun H h => ⟨hb.mono h, ⟨Nr, fNr, fun g hg hN => hb1 _ (s1 _ (kr g ⟨h hg, hN⟩))⟩,
    fun g _ a b => by
      obtain ⟨X, e⟩ := hX g
      exact ⟨X.val a b, by rw [← e]; rfl⟩⟩
  have out : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P ∧ Off B₁ P := fun P m o => by
    have nl : (l : Zb) ∉ P := fun h => cov P m (.inl h) o
    refine ⟨nl, fun p hp pp h => ?_⟩
    by_cases e : p = l
    · exact nl (e ▸ h)
    · exact cov P m (.inr fun o' => o' p (Finset.mem_erase.2 ⟨e, hp⟩) pp h) o
  have rd : ResidualDeformationData F T E ρb := ⟨by omega, tF, fE', rT, nT, fun P m o => (out P m o).1, ovr _ le_rfl, fun g hg => by
      have e : (ρb g).val.det = i (s g).val.det := (RingHom.map_det i (s g).val).symm
      rw [e, residue_cyclotomic_eq_map i g, ← map_mul, hd g hg, map_one],
    fun P m o g hg => hb1 _ (s1 _ (unrF P m (out P m o).2 g hg)),
    Pg.irr_mono bg.1 (inf_le_inf_right _ (Gal_anti gL.1))⟩
  choose Rv ρv hU using fun P : T => LocalLiftingRing.univEx l 2 E (loc F P.1) ρb fE' (LocalLiftingRing.goodLoc l F P.1 lp fF (rT.1 _ P.2)) (ovr _ inf_le_right)
  let e : T → ℕ := fun P => if (l : Zb) ∈ P.1 then 4 else 3
  have fam : ∀ P : T, ∃ Z : Set (Pt (Rv P)), (IsGeometricallyIrreducibleSet _ Z ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ Z) ∧ dI (loc F P.1) (Rv P) (ρv P) ≤ van _ Z) ∧
      ((l : Zb) ∈ P.1 → ∀ y ∈ V _ (van _ Z), ∀ σ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) σ → TameTaylorWilesSystems.Box 2 1 F P.1 σ) ∧
      ((l : Zb) ∉ P.1 → ∀ y ∈ Z, ∀ g ∈ Ine P.1 ⊓ Gal F, s g = 1 → ((ρv P g).val.map y - 1) ^ 2 = 0) := fun P => by
    have m := rT.1 _ P.2
    by_cases lP : (l : Zb) ∈ P.1
    · obtain ⟨Z, a, b, c', d⟩ := hLL l E F P.1 i r (Rv P) (ρv P) (by omega) fF m lP (spl P m lP) fE' (lg P P.2)
        ⟨hr.mono inf_le_right, Nr, fNr, fun g hg => kr g ⟨hg.1.2, hg.2⟩⟩ (fun g hg => res.det g hg.2) (ord P m lP) (hU P)
      have he : e P = 4 := if_pos lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c'⟩, fun _ => d, fun h => absurd lP h⟩
    · have away : TameTaylorWilesSystems.Away l F P.1 := ⟨fF, m, lP⟩
      have fz : EllipticTateModule.IsOpenKernelHom (loc F P.1) s := ⟨hs.mono inf_le_right, Nr, fNr, fun g hg => s1 _ (kr g ⟨hg.1.2, hg.2⟩)⟩
      have dh : ∀ g ∈ loc F P.1, eb l g * (s g).val.det = 1 := fun g hg => hd g hg.2
      have fm : KhareWintenbergerLifts.T.Fam F P.1 s (Rv P) (ρv P) := (dich l F P.1 s l5 away fz dh).elim
        (fun h => lA l E F P.1 i s _ _ l5 away fE' fz dh (hU P) h) (fun h => lB l E F P.1 i s _ _ l5 away fE' fz dh (hU P) h)
      obtain ⟨Z, a, b, c', d⟩ := fm
      have he : e P = 3 := if_neg lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c'⟩, fun h => absurd h lP, fun _ => d⟩
  choose Z h1 h2 h3 using fam
  have fK : FiniteDimensional ℚ K := inferInstance
  have cnt : 3 * T.card + Module.finrank ℚ F ≤ ∑ P, e P := by
    have a := card_T fF rT (fun P m h => cov P m (.inl h)) spl
    have b : ∑ P, e P = _ := sum_e (l := l) T
    omega
  obtain ⟨σ, hσ, dσ, uσ, pσ⟩ := kw l E F T ρb rd Rv ρv Z e hU h1 cnt
    (fin_F fE' fK inferInstance hM.gal.1 hs hb (fun g _ => hX g) (fun g _ => hb1 g) rT.1 hM.lv.max hM.lv.ne
      (fun P m h => cov P m (.inl h))
      (fun P m nU nl P' a sm => by
        obtain ⟨x, -, rfl⟩ := sm
        rcases mem P' a with h | h
        · exact nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
        · exact nU (hU1 _ m fun o => h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 o)))
      (fun P h g hg => s1 _ (hM.triv P h g hg)) hU
      (fun P lP y hy σ p => h2 P lP y (fun a ha => PolarisedDeformation.ca1.mem_van.1 ha y hy) σ p) h3 (hE₁ E le1 fE'))
  refine ⟨σ, hσ.1, ⟨insert l B₀, fun P m o => uσ P m fun P' a sm => ?_⟩, dσ, fun P m lP => ?_, res, ⟨i, 1, fun g hg => ?_⟩⟩
  · obtain ⟨x, -, rfl⟩ := sm
    rcases mem P' a with h | h
    · exact o l (Finset.mem_insert_self _ _) lp ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
    · exact h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 fun p hp pp => o p (Finset.mem_insert_of_mem hp) pp)
  · have hO := cov P m (.inl lP)
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
    obtain ⟨P₀, a, x, hx, rfl⟩ := hO
    obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
    have lP₀ : (l : Zb) ∈ P₀ := (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 lP
    have hom := hσ.1.1
    refine box_tr fF (rT.1 _ a) lP₀ (fun z hz => conj_mem le_rfl hx hz) (h2 ⟨P₀, a⟩ lP₀ y hy _ hp) (X := σ x * γ⁻¹) fun z hz => ?_
    have zF : z ∈ Gal F := hz.2
    simp only [cj]
    rw [hom _ (mul_mem (inv_mem hx) zF) _ hx, hom _ (inv_mem hx) _ zF, AutomorphyLiftingStatement.IsHom.inv hom hx]
    group
  · rw [hσ.2 g hg]
    simp only [inv_one, Units.val_one, one_mul, mul_one]
    rfl
end TotallyRealModularity
end
end
section
namespace TotallyRealModularity.KhareWintenbergerLifts
theorem locA : T.PrimeToLInertiaFamily := TotallyRealModularity.locAOf' TameTaylorWilesSystems.L.kWloc TotallyRealModularity.minEx TotallyRealModularity.retr
theorem locL (c : T.LocalCrystallineLift) : T.ResidualPrimeLocalFamily := TotallyRealModularity.locLOf TameTaylorWilesSystems.L.fLirr PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimEq TotallyRealModularity.retr c
theorem liftF_of_potentialModularity (Sh : ShapeO) (Po : UniformUnramifiedFieldImplication) (pm : ResidualPotentialModularityTotallyReal) (k : UnramifiedExtensionKeepsSLTwo) (b : AdequacyOfBigResidualImage) (c : T.LocalCrystallineLift) (f : T.FinitenessInCharacteristicL) : LiftF :=
  TotallyRealModularity.liftOf' Sh Po pm k b kw locA locB inertiaDichotomy_holds (locL c) f
end TotallyRealModularity.KhareWintenbergerLifts
end
section
namespace TotallyRealModularity
theorem liftF2_of (Sh : ShapeF) (pm : ResidualPotentialModularityFlat) (k : UnramifiedExtensionKeepsSLTwo) (b : AdequacyOfBigResidualImage) (c : LocalCrystallineLiftSplit) (f : KhareWintenbergerLifts.T.FinitenessInCharacteristicL) : LiftF2 :=
  FlatLocalFamily.flat_globalLift_of_local Sh pm k b KhareWintenbergerLifts.kw KhareWintenbergerLifts.locA KhareWintenbergerLifts.locB KhareWintenbergerLifts.inertiaDichotomy_holds
    (FlatLocalFamily.flatLocalFamilyImplication_holds TameTaylorWilesSystems.L.fLirr PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimEq TotallyRealModularity.retr c) f
end TotallyRealModularity
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big)
open EllipticTateModule (IsOpenKernelHom ez um IsEllipticCurveOver GoodAt TorIso Cen E₁ SplC IsComplexConjugation₄ tf Tate du md)
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem off_smul)
open TotallyRealModularity.PotentialModularityFields₂
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FlatPotentialModularity
open SolubleFieldChebotarev
variable {l : ℕ} [Fact l.Prime]

theorem stage2 (ch : ChebotarevDegreeOne₂) (se : CMCurveTorsionFieldSoluble) {N F X : Fld} (fN : FiniteDimensional ℚ N) (uN : UnramIn l N)
    (cA : ∀ (F : Fld) (r : Rep 2 (ZMod l)) (S : Finset (Ideal Zb)), TR F → UnramIn l F → IsOpenKernelHom (Gal F) r →
      (∀ g ∈ Gal F, (r g).val.det = eb l g) →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal N ∧ Fl F P r) →
      (∀ P ∈ S, P.IsMaximal ∧ (l : Zb) ∉ P ∧ (2 : Zb) ∉ P ∧ TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r) →
      ∃ (F' : Fld) (A : WeierstrassCurve Qb), GalOver F F' ∧ TR F' ∧ IsEllipticCurveOver F' A ∧ TorIso F' (Gal F') A r ∧
        (∀ P ∈ S, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∃ a, GoodAt F' A (g • P) a) ∧
        ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal F' ∧ ∃ a, GoodAt F' A P a)
    {r : Rep 2 (ZMod l)} (B₀ : Finset ℕ) (l2 : l ≠ 2) (tF : TR F) (uF : UnramIn l F) (res : IsBigResidualCyclotomicDet F r) (pp : IsPotentiallyFlat F r)
    (fX : FiniteDimensional ℚ X) : ∃ E k A S, CurveAuxiliaryPlacesData F E k X B₀ r A S := by
  obtain ⟨N', fN', uN', pp⟩ := pp
  obtain ⟨E, sE, tE, uE, lE⟩ := exists_soluble_totallyReal_unramified_absorbing tF uF (fd_sup fN fN') (unram_sup uN uN')
  have gE : GalOver F E := WeilDeligneTheory.SolStep.galOver sE
  have sT := (se l F l2 tF).1
  obtain ⟨hr, Nr, fNr, kr⟩ := res.fz
  obtain ⟨Y, fY, le, nY, -⟩ := exists_normal' (fd_sup (fd_sup fX tE.1) (fd_sup sT.2.1 fNr))
  have EY : E ≤ Y := (le_sup_right.trans le_sup_left).trans le
  have kY : ∀ g ∈ Gal Y, r g = 1 := fun g hg =>
    kr g ⟨Gal_anti (gE.1.trans EY) hg, Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg⟩
  obtain ⟨T, aT, cT⟩ := exT ch (insert l (insert 2 B₀)) hr gE.1 EY ((le_sup_left.trans le_sup_right).trans le) fY kY
  obtain ⟨S, s1, s2⟩ := reps gE tE.1 T
  have ax : ∀ P, (∃ Q ∈ T, Same F Q P) → IsChebotarevAuxiliaryPlace F E (tf F E₁ l) Y (insert l (insert 2 B₀)) r P := by
    rintro _ ⟨Q, hQ, x, hx, rfl⟩
    exact (aT Q hQ).smul tF hr gE (WeilDeligneTheory.SolStep.galOver sT) (nY.over (gE.1.trans EY)) hx
  have zE : IsOpenKernelHom (Gal E) r := ⟨fun a ha b hb => hr a (Gal_anti gE.1 ha) b (Gal_anti gE.1 hb), Y, fY, fun g hg => kY g hg.2⟩
  have dE : ∀ g ∈ Gal E, (r g).val.det = eb l g := fun g hg => res.det g (Gal_anti gE.1 hg)
  have fF := tF.1
  have fE := tE.1
  obtain ⟨F', A, gF', tF', oA, iA, hS, hl⟩ := cA E r S tE uE zE dE
    (fun P hP h => ⟨(lE P hP h).trans Gal_sup_le_left, pp P hP h E gE.1 fE (uE P hP h) ((lE P hP h).trans Gal_sup_le_right)⟩)
    fun P hP => by
      obtain ⟨m, o, d, i, φ, f, c, hc, a, b⟩ := ax P (s1 P hP)
      obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o
      have o3 : (2 : Zb) ∉ P := by simpa using (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o2).1
      have f' : IsFrob E P φ := EllipticTateModule.TeichmullerQuadraticTwisting.frob_up gE.1 (inf_le_left.trans d) f
      have cE : c ∈ Gal E := hc.elim (fun e => e ▸ one_mem _) (PolarisedDeformation.hf.tr_conj tE)
      exact ⟨m, o1, o3, (se l E l2 tE).2 r P φ c zE dE m o1 o3 (fun g hg => kY g (i hg.1)) f' hc
        (mem_Gal_sup.2 ⟨mul_mem (inv_mem cE) f'.1, (mem_Gal_sup.1 a).2⟩) b⟩
  obtain ⟨k, gk, lk, tk, uk, dk⟩ := core (l := l) (gE.1.trans gF'.1) tF'
  have inv : ∀ P, (∃ Q ∈ T, Same F Q P) → ∀ g ∈ Gal F, ∃ Q ∈ T, Same F Q (g • P) :=
    fun P ⟨Q, a, b⟩ g hg => ⟨Q, a, b.trans ⟨g, hg, rfl⟩⟩
  have key : ∀ P, (∃ Q ∈ T, Same F Q P) → Dec P ≤ Gal F' ∧ ∃ a, GoodAt F' A P a := fun P hP => by
    obtain ⟨Q, hQ, x, hx, e⟩ := id hP
    obtain ⟨P', h', g, hg, e'⟩ := s2 Q hQ x hx
    have := hS P' h' g hg
    rw [← e', ← e] at this
    exact ⟨fun y hy => this.1 ⟨hy, (ax P hP).dec hy⟩, this.2⟩
  have gu : ∀ P : Ideal Zb, P.IsMaximal → (∃ a, GoodAt F' A P a) → ∃ a, GoodAt k A P a := fun P m ⟨a, h⟩ =>
    (((EllipticTateModule.L.goodReductionBasics₂ F' A oA).2 P a m h).2.2.2 k lk tk.1).1
  obtain ⟨e, ρ, hT⟩ := ((EllipticTateModule.L.existenceProperty F' A oA).2.2.2.2 l).1
  obtain ⟨Z, hZ⟩ := iA e ρ hT
  choose p hp hp' using fun Q : T => by have := (aT Q Q.2).max; exact exists_prime_under Q.1
  refine ⟨E, k, A, {P | ∃ Q ∈ T, Same F Q P}, sE, gk, tk,
    uk fun P m h g hg => (hl P m h).1 ⟨Ine_le_Dec P hg, uE P m h hg⟩, definedOver_of_le₃ oA lk tk.1,
    ⟨e, ρ, ⟨hT.1, fun g hg => hT.2 g (Gal_anti lk hg)⟩, Z, fun g hg => hZ g (Gal_anti lk hg)⟩,
    fun P m h => gu P m (hl P m h).2, inv,
    ⟨Finset.univ.image p, fun P ⟨Q, a, b⟩ o => o (p ⟨Q, a⟩) (by simp) (hp _) (b.nat (hp' ⟨Q, a⟩))⟩, fun P hP => ?_,
    fun g a b => ?_, fun c => PolarisedDeformation.hf.tr_conj tE⟩
  · have a := ax P hP
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out a.off
    exact ⟨a.max, o1, dk P fun x hx => (key _ (inv P hP x hx)).1, (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o2).2,
      fun g hg => kY g (a.ine hg.1), gu P a.max (key P hP).2⟩
  · obtain ⟨P, hP, φ, d, m⟩ := cT g a b
    exact ⟨P, ⟨P, hP, Same.refl _ _⟩, φ, d, Gal_anti ((le_sup_left.trans le_sup_left).trans le) m⟩


theorem residualPotModularityFlatImplication_holds : ResidualPotModularityFlatImplication := by
  rintro ⟨C, hC⟩ mf iw kp tw sb se ch gm
  refine ⟨max C 5, fun l _ F N₀ X ι r B₀ tF hl uF res pp lB fN₀ fX gX => ?_⟩
  have lp : l.Prime := Fact.out
  have l5 : 5 ≤ l := (le_max_right _ _).trans hl.le
  obtain ⟨N, fN, uN, cA⟩ := hC l ((le_max_left _ _).trans_lt hl)
  obtain ⟨E, k, A, S, s⟩ := stage2 ch se fN uN cA B₀ (by omega) tF uF res pp fX
  have : NumberField k := { to_finiteDimensional := s.tr.1 }
  have := s.tr.2
  obtain ⟨π₀, w₀, h₀⟩ := form (l := l) mf gm s.ovr
  obtain ⟨N₁, fN₁, bc⟩ := iw k π₀ w₀
  obtain ⟨hr, Nr, fNr, kr⟩ := res.fz
  obtain ⟨B₁, hB₁⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  obtain ⟨B₂, hB₂⟩ := (EllipticTateModule.L.goodReductionBasics₂ k A s.ovr).1
  obtain ⟨B₃, hB₃⟩ := s.fin
  let ok : Ideal Zb → Prop := fun P => Off B₀ P ∧ Unram F P r ∧ ∃ a, GoodAt k A P a
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ (l : Zb) ∉ P ∧ ¬ ∀ x ∈ Gal F, ok (x • P)}
  have fU : ∀ P ∈ U, ¬ Off (B₀ ∪ (B₁ ∪ B₂)) P := fun P hP o => hP.2.2 fun x _ => by
    obtain ⟨o0, o1⟩ := ModularityQuadraticParameters.off_union ((off_smul x).2 o)
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.off_union o1
    have m := max_smul hP.1 x
    exact ⟨o0, fun g hg => kr g ⟨hg.2, hB₁ _ m o1 hg.1⟩, hB₂ _ m o2⟩
  have iU : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U := fun P hP g hg =>
    ⟨max_smul hP.1 g, fun h => hP.2.1 ((nat_smul_mem _ _).1 h), fun h => hP.2.2 fun x hx => by
      simpa [← mul_smul] using h (x * g⁻¹) (mul_mem hx (inv_mem hg))⟩
  have out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → ok P := fun P m h h' => by
    simpa using not_not.1 (fun c => h ⟨m, h', c⟩) 1 (one_mem _)
  obtain ⟨K, E₀, gK, kK, bs, uK, sp, dS, lU⟩ := tw l F k ((N₀ ⊔ N₁) ⊔ (cyc (l ^ 2) ⊔ Nr)) S U (B₃ ∪ (B₀ ∪ (B₁ ∪ B₂))) lp
    (by omega) s.tr s.gal s.unr (fd_sup (fd_sup fN₀ fN₁) (fd_sup (fd_cyc (pow_pos lp.pos 2)) fNr))
    (Set.disjoint_left.2 fun P a b => b.2.2 fun x hx => (s.aux _ (s.inv P a x hx)).2.2.2)
    (fun P hP => hP.elim (fun h => ⟨(s.aux P h).1, (s.aux P h).2.1, fun o => hB₃ P h (ModularityQuadraticParameters.off_union o).1⟩)
      fun h => ⟨h.1, h.2.1, fun o => fU P h (ModularityQuadraticParameters.off_union o).2⟩) s.inv iU fun P h => (s.aux P h).2.2.1
  have nK : NumberField K := { to_finiteDimensional := bs.1.1 }
  have := bs.1.2
  obtain ⟨π, w, wb, hπ⟩ := bc K kK
  have iq : ImaginaryQuadratic E₀ := by
    obtain ⟨d, δ, a, b, c⟩ := bs.2.1
    exact ⟨d, δ, by omega, b, c⟩
  have lN : ∀ P ∈ U, ∀ M : Fld, M ≤ (N₀ ⊔ N₁) ⊔ (cyc (l ^ 2) ⊔ Nr) → loc K P ≤ Gal M := fun P h M le =>
    ((lU P h).trans inf_le_left).trans (Gal_anti le)
  have fL : FiniteDimensional ℚ ↥(K ⊔ E₀) := fd_sup bs.1.1 iq.fd
  have gL : GalOver F (K ⊔ E₀) := ⟨gK.1.trans le_sup_left, fun g hg h hh => mem_Gal_sup.2
    ⟨gK.2 g hg h (mem_Gal_sup.1 hh).1, by simpa using iq.conj g⁻¹ (mem_Gal_sup.1 hh).2⟩⟩
  have uL : UnramIn l (K ⊔ E₀) := unram_sup uK fun P a b => (Ine_le_Dec P).trans (sp P a b)
  have cl : ∀ g ∈ Gal E, ActsOnTorsionAsOneOrComplexConj (tf F E₁ l) r g → ∃ h ∈ Gal (K ⊔ E₀), h⁻¹ * g ∈ Gal X := fun g a b => by
    obtain ⟨P, hP, φ, d, m⟩ := s.ch g a b
    exact ⟨φ, dS P hP d, m⟩
  have r1 : r 1 = 1 := kr 1 (one_mem _)
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := sb l F E (tf F E₁ l) (K ⊔ E₀) X r l5 tF s.sol (se l F (by omega) tF).1 fL fX gL gX res
    (kp l F _ r l5 fL gL uL res).1 (fun g hg e => cl g hg.1 ⟨1, .inl rfl, by simpa using hg.2, e.trans r1.symm⟩)
    fun c hc => cl c (s.cc c hc) ⟨c, .inr hc, by simpa using one_mem _, rfl⟩
  refine ⟨K, E₀, nK, U, π, ⟨gK, bs, uK, sp, ⟨fun P h => h.1, fun P h => h.2.1, ⟨_, fU⟩,
    fun P h g hg => iU P h g (Gal_anti gK.1 hg), fun P h => (lU P h).trans inf_le_right,
    fun P h => lN P h _ (le_sup_left.trans le_sup_right)⟩, ⟨w, fun P m h => (hπ P m).1 (h₀ P m ?_).1,
    fun P h => (hπ P h.1).2 ((inf_le_inf_right _ (Ine_le_Dec P)).trans (lN P h _ (le_sup_right.trans le_sup_left)))⟩,
    fun R hR => ?_, fun P h g hg => kr g ⟨Gal_anti gK.1 hg.2, lN P h _ (le_sup_right.trans le_sup_right) hg⟩,
    fun P m h h' g hg => (out P m h h').2.1 g ⟨hg.1, Gal_anti gK.1 hg.2⟩⟩,
    fun P m o => ⟨m, not_both m lB o, fun h => o (by simpa using (h 1 (one_mem _)).1)⟩,
    fun P h => lN P h _ (le_sup_left.trans le_sup_left), B, b1, b2, bs.2.2.2 ▸ PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield b2 b3, b4, b5⟩
  · by_cases h' : (l : Zb) ∈ P
    · exact s.ell P m h'
    · exact (out P m h h').2.2
  · obtain ⟨e, ρ, hT, Z, hZ⟩ := s.iso
    obtain ⟨B₄, hB₄⟩ := up kK wb ι (((EllipticTateModule.L.existenceProperty k A s.ovr).2.2.2.2 l).2 e ρ hT).2.1
    refine ⟨insert l (B₂ ∪ B₄), fun P m o => ?_⟩
    obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o
    obtain ⟨o2, o3⟩ := ModularityQuadraticParameters.off_union o2
    obtain ⟨a, b⟩ := h₀ P m (hB₂ P m o2)
    refine ⟨(hπ P m).1 a, fun φ hφ => ⟨(du ρ φ⁻¹).val.charpoly, ?_,
      charpoly_dual_map_residue ⟨Z, fun g hg => hZ g (Gal_anti kK hg)⟩ hR (inv_mem hφ.1)⟩⟩
    rw [← hB₄ P m o3 (b e ρ ι hT o1) φ hφ, ← Matrix.charpoly_map]
    rfl
end TotallyRealModularity.FlatPotentialModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open EllipticTateModule (SplC)
noncomputable section
namespace TotallyRealModularity

theorem residualPotentialModularity_reduction_holds : ResidualPotModularityFlatImplication := FlatPotentialModularity.residualPotModularityFlatImplication_holds

theorem fontaineMazur_flat_implication : FontaineMazurFlatImplication := by
  intro pmr l1 uni keep big eg sd C hA tq bcx cu
  obtain ⟨C₁, h1⟩ := FlatPotentialModularity.fontaineMazurRankTwoFlatShapes_of_descent (FlatPotentialModularity.potentialModularityFlat_of_residual pmr l1 uni keep big) eg sd keep big
  obtain ⟨C₂, h2⟩ := FlatPotentialModularity.sphericalAtResidualPrimeFlat_of_lifting pmr l1 uni keep big C hA tq bcx cu
  refine ⟨max C₁ C₂, fun l _ F _ ι R r tF hC uF t pp => ?_⟩
  obtain ⟨π, w, B, hB⟩ := h1 l F ι R r tF ((le_max_left _ _).trans_lt hC) uF t pp
  exact ⟨π, w, h2 l F ι R r π tF ((le_max_right _ _).trans_lt hC) uF t pp w ⟨B, hB⟩, B, hB⟩

theorem fontaineMazur_crystalline_reduction : FontaineMazurCrystallineImplication := by
  rintro ⟨C₁, h1⟩ ⟨C₂, h2⟩ sh
  refine ⟨max (max C₁ C₂) 5, fun l _ F _ ι R r tF hC sp t => ?_⟩
  have c1 : C₁ < l := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hC
  have c2 : C₂ < l := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hC
  have l5 : 5 ≤ l := (le_max_right _ _).trans hC.le
  have uF := Pg.unramIn_of_SplC sp
  obtain ⟨hr, N, fN, kr⟩ := t.res.fz
  have flat : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsFlatOnInertia P r := fun P hP hl =>
    h2 l F P R r c2 tF.1 hP hl (sp P hP hl) (t.rep.mono loc_le)
      ⟨fun a ha b hb => hr a (loc_le ha) b (loc_le hb), N, fN, fun g hg => kr g ⟨loc_le hg.1, hg.2⟩⟩
      (fun g hg => t.res.det g (loc_le hg)) (Pg.dual_mono t.dual loc_le) (t.box P hP hl)
  obtain ⟨π, w, -, B, hB⟩ := h1 l F ι R r tF c1 uF t (sh l F r l5 tF.1 uF t.res.fz t.res.det flat)
  exact ⟨π, w, B, hB⟩

end TotallyRealModularity
end
end
section
namespace TotallyRealModularity
theorem galGL : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists := HilbertGaloisRepresentation.galGL_of HilbertGaloisRepresentation.patchG (HilbertGaloisRepresentation.splitCMFieldFamilyExists_holds QuaternionJacquetLanglands.U.exQ)
  (HilbertGaloisRepresentation.locK HilbertGaloisRepresentation.galU QuaternionJacquetLanglands.U.totallyRealBaseChangeCuspidal_holds QuaternionJacquetLanglands.ji QuaternionJacquetLanglands.U.uExt QuaternionJacquetLanglands.U.uRes BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds)
theorem residualPotentialModularity : ResidualPotentialModularityTotallyReal := residual_potential_modularity_totallyReal modFld curveA
theorem liftF_of_localCrystallineLift (c : KhareWintenbergerLifts.T.LocalCrystallineLift) (f : KhareWintenbergerLifts.T.FinitenessInCharacteristicL) : LiftF := KhareWintenbergerLifts.liftF_of_potentialModularity shapeO potOf residualPotentialModularity inertia_preserves_SL2_holds adequate_conj_SL2_holds c f
theorem fontaineMazurRankTwo_of_lift (L : UnramifiedLiftingStep) : FontaineMazurRankTwo₂ := fm2 modFld galGL curveA L
theorem fontaineMazurOrd_of_lift (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrd := fontaineMazurOrd_of_modularity modFld galGL curveA shapeO L O
theorem fontaineMazurOrdL_of_lift (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrdinaryLevelPrimeToP := fontaineMazurOrdL_of_modularity modFld galGL curveA shapeO L O
theorem compatOrd_of_lift (L : UnramifiedLiftingStep) (O : OrdBox) : OrdinaryCompatibleSystemModular := ordinaryCompatibleSystemImplication_holds (fontaineMazurOrd_of_lift L O) mdlEx bigS
theorem serreOrd_of (L : UnramifiedLiftingStep) (c : KhareWintenbergerLifts.T.LocalCrystallineLift) (f : KhareWintenbergerLifts.T.FinitenessInCharacteristicL) : SerreOrd :=
  serreOrd modFld galGL curveA shapeO L (liftF_of_localCrystallineLift c f)
theorem serreOrdL_of (L : UnramifiedLiftingStep) (c : KhareWintenbergerLifts.T.LocalCrystallineLift) (f : KhareWintenbergerLifts.T.FinitenessInCharacteristicL) : SerreOrdinaryLevelPrimeToP :=
  serreOrdL modFld galGL curveA shapeO L (liftF_of_localCrystallineLift c f)
theorem finiteFlat_serre_of_lift (L : UnramifiedLiftingStep) (O : OrdBox) (c : KhareWintenbergerLifts.T.LocalCrystallineLift) (f : KhareWintenbergerLifts.T.FinitenessInCharacteristicL) : SerreModularityOrdinary.Main :=
  serreMain_of_serreOrd_of_fontaineMazurOrd (hol GT.main) mdlEx (serreOrd_of L c f) (fontaineMazurOrd_of_lift L O)
theorem residualPotentialModularityFlat_of_curve (A : CurveA2) : ResidualPotentialModularityFlat := residualPotentialModularity_reduction_holds A modFld (iwahoriLevelBaseChange_holds CyclicBaseChange.tb0) inertia_preserves_SL2_holds splitAbsorbingFieldTower_holds solB cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds gm
theorem fm3 (A : CurveA2) (L : UnramifiedLiftingStep) : FontaineMazurFlatLevelPrimeToL :=
  fontaineMazur_flat_implication (residualPotentialModularityFlat_of_curve A) L RankTwoModularityLifting.uni inertia_preserves_SL2_holds adequate_conj_SL2_holds (eg2 galGL) (solD galGL) LocalLanglandsCorrespondence.Top.theoremC adj trEq' bcX (cuspCMOf chebotarevDegreeOne_holds)
theorem serreFlat_of (A : CurveA2) (S : ShapeF) (L : UnramifiedLiftingStep) (c : LocalCrystallineLiftSplit) (f : KhareWintenbergerLifts.T.FinitenessInCharacteristicL) : SerreFlat :=
  serreFOf (liftF2_of S (residualPotentialModularityFlat_of_curve A) inertia_preserves_SL2_holds adequate_conj_SL2_holds c f) (fm3 A L) S formT mdlEx
theorem fontaineMazur_crystalline_of_lift (A : CurveA2) (S : ShapeF) (L : UnramifiedLiftingStep) (B : CrystallineReductionFlat) : FontaineMazurCrystalline := fontaineMazur_crystalline_reduction (fm3 A L) B S
end TotallyRealModularity
end
