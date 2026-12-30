import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part06
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part07
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp UC incl)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und)
open EllipticTateModule (SplC)
open BaseChangeAndInduction (ipI)
open GaloisComparison (qq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.Sl
open Pg TwoFieldGluing Bx
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledSphericalDescent.sph_down {F L : Fld} [NumberField F] [IsTotallyReal F] [NumberField L] [IsCMField L] (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (hA : CyclicBaseChange.Adj) (g : GalOver F L) {π : Cusp F (Fin 2)} {σ : Cusp L (Fin 2)} (uπ : π.Unitary) (uσ : σ.Unitary)
    (bc : WBC g.1 {cf π two_pos} {cf σ two_pos}) {P : Ideal Zb} (hP : P.IsMaximal) (hu : Ine P ⊓ Gal F ≤ Gal L)
    (hs : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 F) = P.under (𝓞 F) → Sph σ Q) : Sph π P := by
  letI := (incl g.1).toAlgebra
  let uL : UC L := ⟨⟨2, σ⟩, two_pos, uσ⟩
  obtain ⟨S, uS, h1, -⟩ := RamanujanSelberg.b1 (BundledImplications.K.BundledLowRankResults.parU hGA1) RamanujanSelberg.parS RamanujanSelberg.unramifiedParameterInduction_holds F L (fun _ => rfl) (.inr ‹_›) C uL
  have wa : IsWeakAutomorphicInduction g.1 {cf σ two_pos} (toI S) := weakInduction_of_satake_eq g.1 uL uS h1
  have us : ∀ {k : Fld} [NumberField k] (ρ : Cusp k (Fin 2)), ρ.Unitary → AutomorphicTensorProduct.Unit {cf ρ two_pos} := fun ρ u c hc => by
    rw [Multiset.mem_singleton.1 hc]; exact u
  have ip := hA F L g.1 {cf π two_pos} (toI S) {cf σ two_pos} {cf σ two_pos} (us π uπ) (unitary_toI₂ S) (us σ uσ) (us σ uσ) bc wa
  have one : ipI ({cf σ two_pos} : Isob L) {cf σ two_pos} = 1 := by simp [ipI]
  obtain ⟨a, ha, ca⟩ := PairingOfInductions.exists_count_eq_one_of_ipI_eq_one₂ (ip.trans one)
  have e : a = cf π two_pos := by
    by_contra ne
    rw [Multiset.count_singleton, if_neg ne] at ca
    omega
  obtain ⟨p, hp, ep⟩ := Multiset.mem_map.1 ha
  obtain ⟨v, hvP, hv⟩ : ∃ v : AutomorphicTensorProduct.Pl F, P.under (𝓞 F) = v.asIdeal ∧ v = (pt F P hP).v := ⟨_, rfl, rfl⟩
  have un : AutomorphicTensorProduct.UnrIn g.1 v := (CMBaseChange.unramifiedIn_iff_inertia_inf_le g g.1 P hP v hvP).2 hu
  have hw : ∀ w : RamanujanSelberg.Pl L, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ RamanujanSelberg.sph uL w := fun w hw => by
    refine ⟨(BaseChangeAndInduction.Q.ramification_inertia_unramified_place g.1 _).1 un w.asIdeal ⟨w.isPrime, RamanujanSelberg.CuspFormClausesFromReps.lo.1 hw⟩, ?_⟩
    have o : und g.1 w = v := (IsDedekindDomain.HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ g.1 w _).1 rfl)).symm.trans hw
    have ov : (WeilDeligneTheory.ptV L w).P.under (𝓞 L) = w.asIdeal := (WeilDeligneTheory.ptV L w).ov
    have eF : (WeilDeligneTheory.ptV L w).P.under (𝓞 F) = v.asIdeal := (AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := g.1) ov).trans (by rw [o])
    obtain ⟨q, t⟩ := hs _ (WeilDeligneTheory.ptV L w).max (eF.trans hvP.symm)
    have : (pt L (WeilDeligneTheory.ptV L w).P q).v = w := IsDedekindDomain.HeightOneSpectrum.ext ov
    exact this ▸ t
  have sv := (h1 _ hw).1 p hp
  have e0 : (TotallyRealFunctoriality.ofUnitaryCusp p.1).1 = (⟨2, π⟩ : Σ n : ℕ, Cusp F (Fin n)) := congrArg Subtype.val (ep.trans e)
  have ep' : p.1 = ⟨⟨2, π⟩, two_pos, uπ⟩ := Subtype.ext e0
  rw [ep'] at sv
  subst hv
  exact ⟨hP, sv⟩
end TotallyRealModularity.Sl
namespace TotallyRealModularity
open Pg TwoFieldGluing Sl
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.sphLOf : SphLOf := by
  intro pmr l1 uni keep big C M hA tq bcx cu
  obtain ⟨C₁, H⟩ := lift_of pmr l1 uni keep big
  refine ⟨C₁, ?_⟩
  intro l _ F _ ι R r π tF hC uF t pp w₂ ⟨B, hπ⟩ P hP hl
  have := tF.2
  obtain ⟨K, E₀, _, U, πK, gK, bs, sp, uL, lv, lev, ir, fr⟩ := H l F ι R r tF hC uF t pp
  have imaginaryQuadratic₂ := Pg.imagQuadratic_of_base bs
  have tK := bs.1
  have := tK.2
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fd_sup tK.1 imaginaryQuadratic₂.fd }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK imaginaryQuadratic₂).2
  have gL : GalOver F (K ⊔ E₀) := galOver_sup_imaginaryQuadratic gK imaginaryQuadratic₂
  have hFK := gK.1
  let s : Pl F → Multiset ℂ := fun v => AutomorphicTensorProduct.sat (π.loc v)
  have frF : ∀ P hP, Off B P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (s (pl F P hP))) := fun P hP o => (hπ P hP o).2
  obtain ⟨B₁, hB₁⟩ := lv.fin
  obtain ⟨σ, W, ex⟩ := PotentialModularityFields₂.exW bcx cu hFK (le_sup_left : K ≤ K ⊔ E₀) lev.1.1 ι t.rep ir frF (B := insert l (B ∪ B₁))
    fun P hP o d => by
      have oB : Off B P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
      have nU : P ∉ U := fun h => hB₁ P h (PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o)
      have nl : (l : Zb) ∉ P := o l (by simp) Fact.out
      exact sphericalWithParameterAt_of_frobH hFK hP (inf_le_left.trans (d.trans (Gal_anti le_sup_left))) (lev.2.1 P hP nU)
        (fr P hP nU nl (d.trans (Gal_anti le_sup_right))) (frF P hP oB)
  obtain ⟨A, uA, -, tA, wA, -, sA⟩ := bcx F (K ⊔ E₀) gL.1 π w₂.1
  have eA : ({cf σ two_pos} : Isob (K ⊔ E₀ : Fld)) = A := by
    refine tq _ _ _ (PairingOfInductions.unit_s W.1) uA W.2.1 tA ?_
    obtain ⟨B₂, hB₂⟩ := W.2.2.2
    refine ⟨B ∪ B₂, fun P hP o d => ?_⟩
    have e₁ := (hB₂ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o) d).2
    have e₂ := (sA P hP (hπ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o)).1 (inf_le_left.trans d)).2
    have e₃ : sI {cf σ two_pos} P hP = sI A P hP := (Bx.satI_singleton₂ σ two_pos _).trans (e₁.trans e₂.symm)
    exact congrArg Multiset.sum e₃
  subst eA
  refine (BundledImplications.L.BundledModularity.BundledSphericalDescent.sph_down hGA1) C hA gL w₂.1.1 W.1 wA hP (fun g hg => uL P hP hl hg.1) fun Q hQ e => ?_
  have hlQ : (l : Zb) ∈ Q := (CharactersWithLocalConditions.nat_mem_under F Q l).1 (e ▸ (CharactersWithLocalConditions.nat_mem_under F P l).2 hl)
  refine (ex Q hQ (lev.2.1 Q hQ fun h => lv.ne Q h hlQ) fun g hg => ?_).1
  exact mem_Gal_sup.2 ⟨hg.2, sp Q hQ hlQ hg.1⟩
end TotallyRealModularity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.formT : FormOfRepresentationOverModel := formTOf RamanujanSelberg.tr weightTwoIffInfinitesimalCharacter_holds cc upC (toWeightTwoOfLowering_holds (BundledImplications.K.CohomologicalTemperedness.mainCoh hGA1) low)
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.pairT : Pair := pairOf (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledModularity.adj hGA1) trEq' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1)
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.memT : Mem := memOf (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledModularity.adj hGA1) (CyclicBaseChange.bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl) trEq' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1)
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.auxiliary_existence_bundled : ExactnessAtSplitPlacesAndInfinity := (BundledImplications.L.BundledModularity.exaOf hGA1) (BundledImplications.K.main_theorem_of_hypothesis hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (CyclicBaseChange.bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl)
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledModularity.cycD : CyclicDescentTotallyReal := (BundledImplications.L.BundledModularity.cycDOf hGA1 hCoh) (BundledImplications.L.SO.M.ac hGA1) (BundledImplications.K.main_theorem_of_hypothesis hGA1) (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledModularity.adj hGA1) (CyclicBaseChange.bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl) trEq' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1)
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.eg2 (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) : DisjointFieldsGaloisDescent := rankTwoAutomorphyOfInputs_holds g (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledModularity.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) (BundledImplications.L.BundledModularity.pairT hGA1) (BundledImplications.L.BundledModularity.memT hGA1) (BundledImplications.L.BundledModularity.auxiliary_existence_bundled hGA1) cc
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledModularity.solD (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) : SolubleDescentTotallyReal := solDOf g (BundledImplications.L.BundledModularity.cycD hGA1 hCoh) cc
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.residualPotentialModularity_totallyReal_of (M : ModularityTotallyRealSubfields) (A : CurveA) : ResidualPotentialModularityTotallyReal := residualPotModularityImplication_holds A M ((BundledImplications.L.BundledModularity.iwahoriLevelBaseChange_of₂ hGA1) (BundledImplications.L.BundledAutomorphicImplications.tb0 hGA1)) inertia_preserves_SL2_holds splitAbsorbingFieldTower_holds solB cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds gm
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledModularity.fm2 (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (L : UnramifiedLiftingStep) : FontaineMazurRankTwo₂ :=
  fontaineMazurUnramifiedImplication_holds (potentialModularityImplication_holds ((BundledImplications.L.BundledModularity.residualPotentialModularity_totallyReal_of hGA1) M A) L RankTwoModularityLifting.uni inertia_preserves_SL2_holds adequate_conj_SL2_holds) ((BundledImplications.L.BundledModularity.eg2 hGA1) g) ((BundledImplications.L.BundledModularity.solD hGA1 hCoh) g) inertia_preserves_SL2_holds adequate_conj_SL2_holds
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.sphL (M : ModularityTotallyRealSubfields) (A : CurveA) (L : UnramifiedLiftingStep) : SphericalAtResidualPrime :=
  (BundledImplications.L.BundledModularity.sphLOf hGA1) ((BundledImplications.L.BundledModularity.residualPotentialModularity_totallyReal_of hGA1) M A) L RankTwoModularityLifting.uni inertia_preserves_SL2_holds adequate_conj_SL2_holds (BundledImplications.K.main_theorem_of_hypothesis hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (BundledImplications.L.BundledModularity.adj hGA1) trEq' (BundledImplications.L.BundledModularity.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds)
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledModularity.fontaineMazurOrd_of_modularity (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (S : ShapeO) (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrd :=
  fontaineMazurOrdImplication_holds O ((BundledImplications.L.BundledModularity.fm2 hGA1 hCoh) M g A L) S potOf (BundledImplications.L.BundledModularity.formT hGA1) mdlEx lat
include hGA1 hCoh in
theorem _root_.BundledImplications.L.BundledModularity.fontaineMazurOrdL_of_modularity (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (S : ShapeO) (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrdinaryLevelPrimeToP :=
  fontaineMazurOrdLatticeImplication_holds O ((BundledImplications.L.BundledModularity.fm2 hGA1 hCoh) M g A L) ((BundledImplications.L.BundledModularity.sphL hGA1) M A L) S potOf (BundledImplications.L.BundledModularity.formT hGA1) mdlEx lat
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp UC incl)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly Big)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction und)
open EllipticTateModule (SplC)
open BaseChangeAndInduction (ipI)
open GaloisComparison (qq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.FlatPotentialModularity
open Pg TwoFieldGluing Sl
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.BundledSphericalAuxiliary.sphL2 : ResidualPotentialModularityFlat → UnramifiedLiftingStep → RankTwoModularityLifting.AutomaticUnipotence → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → TotallyRealAndCMFunctoriality.FunctorialityTheorems → CyclicBaseChange.Adj → TrEq → BcX → CuspCM → SphericalAtResidualPrimeFlat := by
  intro pmr l1 uni keep big C hA tq bcx cu
  obtain ⟨C₁, H⟩ := exists_form_preserving_level pmr l1 uni keep big
  refine ⟨C₁, ?_⟩
  intro l _ F _ ι R r π tF hC uF t pp w₂ ⟨B, hπ⟩ P hP hl
  have := tF.2
  obtain ⟨K, E₀, _, U, πK, gK, bs, sp, uL, lv, lev, ir, fr⟩ := H l F ι R r tF hC uF t pp
  have imaginaryQuadratic₂ := Pg.imagQuadratic_of_base bs
  have tK := bs.1
  have := tK.2
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fd_sup tK.1 imaginaryQuadratic₂.fd }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK imaginaryQuadratic₂).2
  have gL : GalOver F (K ⊔ E₀) := galOver_sup_imaginaryQuadratic gK imaginaryQuadratic₂
  have hFK := gK.1
  let s : Pl F → Multiset ℂ := fun v => AutomorphicTensorProduct.sat (π.loc v)
  have frF : ∀ P hP, Off B P → UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (s (pl F P hP))) := fun P hP o => (hπ P hP o).2
  obtain ⟨B₁, hB₁⟩ := lv.fin
  obtain ⟨σ, W, ex⟩ := PotentialModularityFields₂.exW bcx cu hFK (le_sup_left : K ≤ K ⊔ E₀) lev.1.1 ι t.rep ir frF (B := insert l (B ∪ B₁))
    fun P hP o d => by
      have oB : Off B P := PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o
      have nU : P ∉ U := fun h => hB₁ P h (PotentialModularityFields₂.off_mono (by intro x; simp; tauto) o)
      have nl : (l : Zb) ∉ P := o l (by simp) Fact.out
      exact sphericalWithParameterAt_of_frobH hFK hP (inf_le_left.trans (d.trans (Gal_anti le_sup_left))) (lev.2.1 P hP nU)
        (fr P hP nU nl (d.trans (Gal_anti le_sup_right))) (frF P hP oB)
  obtain ⟨A, uA, -, tA, wA, -, sA⟩ := bcx F (K ⊔ E₀) gL.1 π w₂.1
  have eA : ({cf σ two_pos} : Isob (K ⊔ E₀ : Fld)) = A := by
    refine tq _ _ _ (PairingOfInductions.unit_s W.1) uA W.2.1 tA ?_
    obtain ⟨B₂, hB₂⟩ := W.2.2.2
    refine ⟨B ∪ B₂, fun P hP o d => ?_⟩
    have e₁ := (hB₂ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_right o) d).2
    have e₂ := (sA P hP (hπ P hP (PotentialModularityFields₂.off_mono Finset.subset_union_left o)).1 (inf_le_left.trans d)).2
    have e₃ : sI {cf σ two_pos} P hP = sI A P hP := (Bx.satI_singleton₂ σ two_pos _).trans (e₁.trans e₂.symm)
    exact congrArg Multiset.sum e₃
  subst eA
  refine (BundledImplications.L.BundledModularity.BundledSphericalDescent.sph_down hGA1) C hA gL w₂.1.1 W.1 wA hP (fun g hg => uL P hP hl hg.1) fun Q hQ e => ?_
  have hlQ : (l : Zb) ∈ Q := (CharactersWithLocalConditions.nat_mem_under F Q l).1 (e ▸ (CharactersWithLocalConditions.nat_mem_under F P l).2 hl)
  refine (ex Q hQ (lev.2.1 Q hQ fun h => lv.ne Q h hlQ) fun g hg => ?_).1
  exact mem_Gal_sup.2 ⟨hg.2, sp Q hQ hlQ hg.1⟩
end TotallyRealModularity.FlatPotentialModularity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open EllipticTateModule (SplC)
noncomputable section
namespace TotallyRealModularity
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.fontaineMazur_flat_implication : FontaineMazurFlatImplication := by
  intro pmr l1 uni keep big eg sd C hA tq bcx cu
  obtain ⟨C₁, h1⟩ := FlatPotentialModularity.fontaineMazurRankTwoFlatShapes_of_descent (FlatPotentialModularity.potentialModularityFlat_of_residual pmr l1 uni keep big) eg sd keep big
  obtain ⟨C₂, h2⟩ := (BundledImplications.L.BundledModularity.BundledSphericalAuxiliary.sphL2 hGA1) pmr l1 uni keep big C hA tq bcx cu
  refine ⟨max C₁ C₂, fun l _ F _ ι R r tF hC uF t pp => ?_⟩
  obtain ⟨π, w, B, hB⟩ := h1 l F ι R r tF ((le_max_left _ _).trans_lt hC) uF t pp
  exact ⟨π, w, h2 l F ι R r π tF ((le_max_right _ _).trans_lt hC) uF t pp w ⟨B, hB⟩, B, hB⟩
end TotallyRealModularity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hSBg in
theorem _root_.BundledImplications.L.BundledModularity.galGL : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists := HilbertGaloisRepresentation.galGL_of HilbertGaloisRepresentation.patchG (HilbertGaloisRepresentation.splitCMFieldFamilyExists_holds QuaternionJacquetLanglands.U.exQ)
  (HilbertGaloisRepresentation.locK (BundledImplications.L.BundledAuxiliaryAscent.A.M.galU hGA1 (BundledImplications.L.BundledTotallyRealBaseChange.gj hGA1) (BundledImplications.L.BundledTotallyRealBaseChange.ji hGA1) hSBg.1) (BundledImplications.L.BundledTotallyRealBaseChange.U.totallyRealBaseChangeCuspidal_of_bundle_restated hGA1) (BundledImplications.L.BundledTotallyRealBaseChange.ji hGA1) QuaternionJacquetLanglands.U.uExt QuaternionJacquetLanglands.U.uRes BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds)
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.residualPotentialModularityFlat_of_curve_bundled (A : CurveA2) : ResidualPotentialModularityFlat := residualPotentialModularity_reduction_holds A (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) ((BundledImplications.L.BundledModularity.iwahoriLevelBaseChange_of₂ hGA1) (BundledImplications.L.BundledAutomorphicImplications.tb0 hGA1)) inertia_preserves_SL2_holds splitAbsorbingFieldTower_holds solB cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds gm
end TotallyRealModularity
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hSBg in
theorem _root_.BundledImplications.L.BundledModularity.lift1 : UnramifiedLiftingStep := FontaineLaffaille.unramifiedLiftingStep_of_inputs ((BundledImplications.L.AuxiliaryInputs.inOf hGA1) hSBg.1 hSBg.2)
include hGA1 hSBg in
theorem _root_.BundledImplications.L.BundledModularity.finU : KhareWintenbergerLifts.T.FinitenessInCharacteristicL := FontaineLaffaille.finitenessInCharacteristicL_of_inputs ((BundledImplications.L.AuxiliaryInputs.inOf hGA1) hSBg.1 hSBg.2)
end TotallyRealModularity
end
