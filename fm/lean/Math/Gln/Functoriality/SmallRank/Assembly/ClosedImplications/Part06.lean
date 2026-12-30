import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part05
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
theorem _root_.FurtherClosedImplications.ModularityImplications.SphericalDescent₂.sph_down {F L : Fld} [NumberField F] [IsTotallyReal F] [NumberField L] [IsCMField L] (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems)
    (hA : CyclicBaseChange.Adj) (g : GalOver F L) {π : Cusp F (Fin 2)} {σ : Cusp L (Fin 2)} (uπ : π.Unitary) (uσ : σ.Unitary)
    (bc : WBC g.1 {cf π two_pos} {cf σ two_pos}) {P : Ideal Zb} (hP : P.IsMaximal) (hu : Ine P ⊓ Gal F ≤ Gal L)
    (hs : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 F) = P.under (𝓞 F) → Sph σ Q) : Sph π P := by
  letI := (incl g.1).toAlgebra
  let uL : UC L := ⟨⟨2, σ⟩, two_pos, uσ⟩
  obtain ⟨S, uS, h1, -⟩ := RamanujanSelberg.b1 (ModusPonensForm.ConditionalMainTheorem.parU hGA1) RamanujanSelberg.parS RamanujanSelberg.unramifiedParameterInduction_holds F L (fun _ => rfl) (.inr ‹_›) C uL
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
theorem _root_.FurtherClosedImplications.ModularityImplications.sphLOf : SphLOf := by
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
  refine (FurtherClosedImplications.ModularityImplications.SphericalDescent₂.sph_down hGA1) C hA gL w₂.1.1 W.1 wA hP (fun g hg => uL P hP hl hg.1) fun Q hQ e => ?_
  have hlQ : (l : Zb) ∈ Q := (CharactersWithLocalConditions.nat_mem_under F Q l).1 (e ▸ (CharactersWithLocalConditions.nat_mem_under F P l).2 hl)
  refine (ex Q hQ (lev.2.1 Q hQ fun h => lv.ne Q h hlQ) fun g hg => ?_).1
  exact mem_Gal_sup.2 ⟨hg.2, sp Q hQ hlQ hg.1⟩
end TotallyRealModularity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.formT : FormOfRepresentationOverModel := formTOf RamanujanSelberg.tr weightTwoIffInfinitesimalCharacter_holds cc upC (toWeightTwoOfLowering_holds (ModusPonensForm.ConditionalTransfers.mainCoh hGA1) low)
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.pairT : Pair := pairOf (ClosedImplications.AutomorphicImplications.T.op hGA1).aiW (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.FirstModularityImplications.adj hGA1) trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.memT : Mem := memOf (ClosedImplications.AutomorphicImplications.T.op hGA1).aiW (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.FirstModularityImplications.adj hGA1) (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl) trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.auxiliary_existence_holds : ExactnessAtSplitPlacesAndInfinity := (ClosedImplications.FirstModularityImplications.exaOf hGA1) (ModusPonensForm.main_theorem_of_hypothesis hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl)
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.ModularityImplications.cycD : CyclicDescentTotallyReal := (FurtherClosedImplications.ModularityImplications.cycDOf hGA1 hCoh) (ClosedImplications.SO.M.ac hGA1) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.AutomorphicImplications.T.op hGA1).aiW (ClosedImplications.AutomorphicImplications.T.op hGA1).bcW (ClosedImplications.FirstModularityImplications.adj hGA1) (CyclicBaseChange.bcF (ClosedImplications.AutomorphicImplications.T.op hGA1).core.gl) trEq' (ClosedImplications.FirstModularityImplications.baseChangeInductionTraces_of hGA1)
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.eg2 (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) : DisjointFieldsGaloisDescent := rankTwoAutomorphyOfInputs_holds g (ClosedImplications.AutomorphicImplications.T.op hGA1).aiW (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) (FurtherClosedImplications.ModularityImplications.pairT hGA1) (FurtherClosedImplications.ModularityImplications.memT hGA1) (FurtherClosedImplications.ModularityImplications.auxiliary_existence_holds hGA1) cc
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.ModularityImplications.solD (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) : SolubleDescentTotallyReal := solDOf g (FurtherClosedImplications.ModularityImplications.cycD hGA1 hCoh) cc
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.residualPotentialModularity_totallyReal (M : ModularityTotallyRealSubfields) (A : CurveA) : ResidualPotentialModularityTotallyReal := residualPotModularityImplication_holds A M ((FurtherClosedImplications.ModularityImplications.iwahoriLevelBaseChange_of hGA1) (ClosedImplications.AutomorphicImplications.tb0 hGA1)) inertia_preserves_SL2_holds splitAbsorbingFieldTower_holds solB cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds gm
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.ModularityImplications.fm2 (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (L : UnramifiedLiftingStep) : FontaineMazurRankTwo₂ :=
  fontaineMazurUnramifiedImplication_holds (potentialModularityImplication_holds ((FurtherClosedImplications.ModularityImplications.residualPotentialModularity_totallyReal hGA1) M A) L RankTwoModularityLifting.uni inertia_preserves_SL2_holds adequate_conj_SL2_holds) ((FurtherClosedImplications.ModularityImplications.eg2 hGA1) g) ((FurtherClosedImplications.ModularityImplications.solD hGA1 hCoh) g) inertia_preserves_SL2_holds adequate_conj_SL2_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.sphL (M : ModularityTotallyRealSubfields) (A : CurveA) (L : UnramifiedLiftingStep) : SphericalAtResidualPrime :=
  (FurtherClosedImplications.ModularityImplications.sphLOf hGA1) ((FurtherClosedImplications.ModularityImplications.residualPotentialModularity_totallyReal hGA1) M A) L RankTwoModularityLifting.uni inertia_preserves_SL2_holds adequate_conj_SL2_holds (ModusPonensForm.main_theorem_of_hypothesis hGA1) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (ClosedImplications.FirstModularityImplications.adj hGA1) trEq' (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds)
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.ModularityImplications.fontaineMazurOrd_of_modularity (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (S : ShapeO) (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrd :=
  fontaineMazurOrdImplication_holds O ((FurtherClosedImplications.ModularityImplications.fm2 hGA1 hCoh) M g A L) S potOf (FurtherClosedImplications.ModularityImplications.formT hGA1) mdlEx lat
include hGA1 hCoh in
theorem _root_.FurtherClosedImplications.ModularityImplications.fontaineMazurOrdL_of_modularity (M : ModularityTotallyRealSubfields) (g : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists) (A : CurveA) (S : ShapeO) (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrdinaryLevelPrimeToP :=
  fontaineMazurOrdLatticeImplication_holds O ((FurtherClosedImplications.ModularityImplications.fm2 hGA1 hCoh) M g A L) ((FurtherClosedImplications.ModularityImplications.sphL hGA1) M A L) S potOf (FurtherClosedImplications.ModularityImplications.formT hGA1) mdlEx lat
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
theorem _root_.FurtherClosedImplications.ModularityImplications.SphericalAuxiliary.sphL2 : ResidualPotentialModularityFlat → UnramifiedLiftingStep → RankTwoModularityLifting.AutomaticUnipotence → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → TotallyRealAndCMFunctoriality.FunctorialityTheorems → CyclicBaseChange.Adj → TrEq → BcX → CuspCM → SphericalAtResidualPrimeFlat := by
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
  refine (FurtherClosedImplications.ModularityImplications.SphericalDescent₂.sph_down hGA1) C hA gL w₂.1.1 W.1 wA hP (fun g hg => uL P hP hl hg.1) fun Q hQ e => ?_
  have hlQ : (l : Zb) ∈ Q := (CharactersWithLocalConditions.nat_mem_under F Q l).1 (e ▸ (CharactersWithLocalConditions.nat_mem_under F P l).2 hl)
  refine (ex Q hQ (lev.2.1 Q hQ fun h => lv.ne Q h hlQ) fun g hg => ?_).1
  exact mem_Gal_sup.2 ⟨hg.2, sp Q hQ hlQ hg.1⟩
end TotallyRealModularity.FlatPotentialModularity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open EllipticTateModule (SplC)
noncomputable section
namespace TotallyRealModularity
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.fontaineMazur_flat_implication : FontaineMazurFlatImplication := by
  intro pmr l1 uni keep big eg sd C hA tq bcx cu
  obtain ⟨C₁, h1⟩ := FlatPotentialModularity.fontaineMazurRankTwoFlatShapes_of_descent (FlatPotentialModularity.potentialModularityFlat_of_residual pmr l1 uni keep big) eg sd keep big
  obtain ⟨C₂, h2⟩ := (FurtherClosedImplications.ModularityImplications.SphericalAuxiliary.sphL2 hGA1) pmr l1 uni keep big C hA tq bcx cu
  refine ⟨max C₁ C₂, fun l _ F _ ι R r tF hC uF t pp => ?_⟩
  obtain ⟨π, w, B, hB⟩ := h1 l F ι R r tF ((le_max_left _ _).trans_lt hC) uF t pp
  exact ⟨π, w, h2 l F ι R r π tF ((le_max_right _ _).trans_lt hC) uF t pp w ⟨B, hB⟩, B, hB⟩
end TotallyRealModularity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.galGL : HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists := HilbertGaloisRepresentation.galGL_of HilbertGaloisRepresentation.patchG (HilbertGaloisRepresentation.splitCMFieldFamilyExists_holds QuaternionJacquetLanglands.U.exQ)
  (HilbertGaloisRepresentation.locK (ClosedImplications.AuxiliaryAscent.A.M.galU hGA1 (ClosedImplications.TotallyRealBaseChange.gj hGA1) (ClosedImplications.TotallyRealBaseChange.ji hGA1) hSBg.1) (ClosedImplications.TotallyRealBaseChange.U.totallyRealBaseChangeCuspidal_of_hypothesis_restated hGA1) (ClosedImplications.TotallyRealBaseChange.ji hGA1) QuaternionJacquetLanglands.U.uExt QuaternionJacquetLanglands.U.uRes BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.fm2_of (L : UnramifiedLiftingStep) : FontaineMazurRankTwo₂ := (FurtherClosedImplications.ModularityImplications.fm2 hGA1 hCoh) (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg) curveA L
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.fontaineMazurOrd_of_lift (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrd := (FurtherClosedImplications.ModularityImplications.fontaineMazurOrd_of_modularity hGA1 hCoh) (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg) curveA shapeO L O
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.fontaineMazurOrdL_of_lift (L : UnramifiedLiftingStep) (O : OrdBox) : FontaineMazurOrdinaryLevelPrimeToP := (FurtherClosedImplications.ModularityImplications.fontaineMazurOrdL_of_modularity hGA1 hCoh) (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg) curveA shapeO L O
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.compatOrd_of_lift (L : UnramifiedLiftingStep) (O : OrdBox) : OrdinaryCompatibleSystemModular := ordinaryCompatibleSystemImplication_holds ((FurtherClosedImplications.ModularityImplications.fontaineMazurOrd_of_lift hGA1 hCoh hSBg) L O) mdlEx bigS
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.residualPotentialModularityFlat_of_curve₂ (A : CurveA2) : ResidualPotentialModularityFlat := residualPotentialModularity_reduction_holds A (FurtherClosedImplications.ModularityImplications.modFld hGA1 hCoh hSBg) ((FurtherClosedImplications.ModularityImplications.iwahoriLevelBaseChange_of hGA1) (ClosedImplications.AutomorphicImplications.tb0 hGA1)) inertia_preserves_SL2_holds splitAbsorbingFieldTower_holds solB cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds gm
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.fm3 (A : CurveA2) (L : UnramifiedLiftingStep) : FontaineMazurFlatLevelPrimeToL :=
  (FurtherClosedImplications.ModularityImplications.fontaineMazur_flat_implication hGA1) ((FurtherClosedImplications.ModularityImplications.residualPotentialModularityFlat_of_curve₂ hGA1 hCoh hSBg) A) L RankTwoModularityLifting.uni inertia_preserves_SL2_holds adequate_conj_SL2_holds ((FurtherClosedImplications.ModularityImplications.eg2 hGA1) (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg)) ((FurtherClosedImplications.ModularityImplications.solD hGA1 hCoh) (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg)) (ModusPonensForm.main_theorem_of_hypothesis hGA1) (ClosedImplications.FirstModularityImplications.adj hGA1) trEq' (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.serreFlat_of (A : CurveA2) (S : ShapeF) (L : UnramifiedLiftingStep) (c : LocalCrystallineLiftSplit) (f : KhareWintenbergerLifts.T.FinitenessInCharacteristicL) : SerreFlat :=
  serreFOf (liftF2_of S ((FurtherClosedImplications.ModularityImplications.residualPotentialModularityFlat_of_curve₂ hGA1 hCoh hSBg) A) inertia_preserves_SL2_holds adequate_conj_SL2_holds c f) ((FurtherClosedImplications.ModularityImplications.fm3 hGA1 hCoh hSBg) A L) S (FurtherClosedImplications.ModularityImplications.formT hGA1) mdlEx
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.lift1 : UnramifiedLiftingStep := FontaineLaffaille.unramifiedLiftingStep_of_inputs ((FurtherClosedImplications.ClosedPatchingImplications.inOf hGA1) hSBg.1 hSBg.2)
include hGA1 hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.finU : KhareWintenbergerLifts.T.FinitenessInCharacteristicL := FontaineLaffaille.finitenessInCharacteristicL_of_inputs ((FurtherClosedImplications.ClosedPatchingImplications.inOf hGA1) hSBg.1 hSBg.2)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.fontaineMazur_ordinary_unramified : FontaineMazurRankTwo₂ := (FurtherClosedImplications.ModularityImplications.fm2_of hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.lift1 hGA1 hSBg)
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.fontaineMazur_flat_unramified : FontaineMazurFlatLevelPrimeToL := (FurtherClosedImplications.ModularityImplications.fm3 hGA1 hCoh hSBg) curveA2 (FurtherClosedImplications.ModularityImplications.lift1 hGA1 hSBg)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.fontaineMazurOrdL : FontaineMazurOrdinaryLevelPrimeToP := (FurtherClosedImplications.ModularityImplications.fontaineMazurOrdL_of_lift hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.lift1 hGA1 hSBg) FontaineLaffaille.ordBox
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.ordinaryCompatibleSystemModular_holds₂ : OrdinaryCompatibleSystemModular := (FurtherClosedImplications.ModularityImplications.compatOrd_of_lift hGA1 hCoh hSBg) (FurtherClosedImplications.ModularityImplications.lift1 hGA1 hSBg) FontaineLaffaille.ordBox
include hGA1 hCoh hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.serreFlat : SerreFlat := (FurtherClosedImplications.ModularityImplications.serreFlat_of hGA1 hCoh hSBg) curveA2 shapeF (FurtherClosedImplications.ModularityImplications.lift1 hGA1 hSBg) FontaineLaffaille.localCrystallineLiftSplit_holds (FurtherClosedImplications.ModularityImplications.finU hGA1 hSBg)
end TotallyRealModularity
end
