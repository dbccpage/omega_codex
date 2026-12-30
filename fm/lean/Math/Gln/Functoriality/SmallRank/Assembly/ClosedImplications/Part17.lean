import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part05
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part06
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part07
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part16
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.serreAny : SerreAny := (FurtherClosedImplications.ModularityImplications.H.serreAny hGA1 hCoh hSBg hCRe) (UnitaryTraceFormula.spec_of htwistedSpectral)
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.serreAll : SerreAll := (FurtherClosedImplications.ModularityImplications.H.serreAll hGA1 hCoh hSBg hCRe) (UnitaryTraceFormula.spec_of htwistedSpectral)
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
noncomputable section
namespace TotallyRealModularity.D.w
open DworkFamily PolarisedDeformation CyclotomicEmbeddingExponent
open _root_.TotallyRealModularity.D.w.FermatQuadraticExtension (CMExtensionUnramifiedAway DihedralDatumUnramifiedAway)
variable {N l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j}
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.D.w.exists_spherical_frobenius_compatible (stk : Z.StickelbergerHodgeTateWeights) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (cc : CentralCharacterFromSatake) (h : RankTwoDworkParameters N) (h1 : l ≡ 1 [MOD N]) (hl : 4 * N + 7 < l)
    (F : RankTwoDworkFamily N l j J) (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K] (tK : TR K) (hK : K0 N 2 (N - 1) ≤ K)
    (det : ∀ g ∈ Gal K, eps l g * (gen (WeightZeroOneTwistedFibre F 0) g).val.det = 1) : ∃ π : Cusp K (Fin 2), W2 π ∧
      (∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∉ P → Sph π P) ∧
      ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι K P (WeightZeroOneTwistedFibre F 0) (hp2 π P hP) := by
  have N0 : N ≠ 0 := by have := h.2; omega
  have lp : l.Prime := Fact.out
  obtain ⟨M, θ, σ, T, D, iT⟩ := exists_dihedralDatum_iso_fermatFibre stk h h1 hl F tK hK det
  have : NumberField M := { to_finiteDimensional := D.cm.fd }
  obtain ⟨π, w2, hπ⟩ := FermatQuadraticExtension.seed_o (ι := ι) (ModusPonensForm.ConditionalMainTheorem.parU hGA1) C cc D
  refine ⟨π, w2, fun P hP hN => (hπ P hP hN).1, insert l N.primeFactors, fun P hP o => ?_⟩
  have hN : (N : Zb) ∉ P := off_N hP N0 fun p hp => o p (Finset.mem_insert_of_mem hp) (Nat.prime_of_mem_primeFactors hp)
  have lP : (l : Zb) ∉ P := o l (Finset.mem_insert_self _ _) lp
  obtain ⟨s, f⟩ := hπ P hP hN
  obtain ⟨f1, f2⟩ := f lP
  refine ⟨s, iT.unram f1, fun φ hφ => ?_⟩
  obtain ⟨Y, hY⟩ := iT.gen
  rw [hY _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  exact f2 φ hφ
end TotallyRealModularity.D.w
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.D
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularityImplications.D.seedOf : InitialAutomorphyReduction := fun stk C cc N l _ j J F ι pr h1 hl =>
  ⟨fun K _ tK hK _ det => (FurtherClosedImplications.ModularityImplications.D.w.exists_spherical_frobenius_compatible hGA1) stk C cc pr h1 hl F ι K tK hK det, fun _ fL hL uL ⟨_, sL, sN⟩ =>
    w.fermatFibre_big_and_exists_trace_zero stk pr h1 hl F fL hL uL sL sN⟩
end TotallyRealModularity.D
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.D
include hGA1 hSBg in
theorem _root_.FurtherClosedImplications.ModularityImplications.D.residualPotentialAutomorphy_finiteField : G.ResidualPotentialAutomorphy 24 G.cT := topOf DworkFamily.G.fam₂ exists_modulus_of_order mon dworkFibreDeterminant_holds (twistedDworkCurve_implication MoretBaillyTheory.moretBaillyTotallyReal_holds dworkFibreDeterminant_holds) (wtOf DworkFamily.Z.stk)
  ((FurtherClosedImplications.ModularityImplications.D.seedOf hGA1) DworkFamily.Z.stk (ModusPonensForm.main_theorem_of_hypothesis hGA1) cc) (prime_switch_implication (FurtherClosedImplications.ModularityImplications.galGL hGA1 hSBg) (residual_automorphy_implication (ClosedImplications.FirstModularityImplications.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds) qCh BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂))
  (liftingStepReduction_holds (FurtherClosedImplications.ModularityImplications.lift1 hGA1 hSBg) ((FurtherClosedImplications.ModularityImplications.iwahoriLevelBaseChange_of hGA1) (ClosedImplications.AutomorphicImplications.tb0 hGA1)) splitAbsorbingFieldTower_holds RankTwoModularityLifting.uni) G.lgK G.intersectionSolubleTotallyReal_holds chebotarevDegreeOne_holds
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.D.fontaineMazur_oddWeight_finiteField : G.FontaineMazurOddWeight 24 G.cT := (FurtherClosedImplications.ModularityImplications.G.fontaineMazurOddWeight_of_residual₂ hGA1 hCoh hCRe) (UnitaryTraceFormula.spec_of htwistedSpectral) G.lgK 24 G.cT (by norm_num) (FurtherClosedImplications.ModularityImplications.D.residualPotentialAutomorphy_finiteField hGA1 hSBg)
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.D.fontaineMazur_second_statement : G.FontaineMazurStatements.FontaineMazurAnyResidueField := fontaineMazur_any_residue_field_of_oddWeight (FurtherClosedImplications.ModularityImplications.D.fontaineMazur_oddWeight_finiteField hGA1 hCoh hSBg hCRe htwistedSpectral) largeImageCriterion_holds RamanujanSelberg.up
end TotallyRealModularity.D
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity
include hGA1 hCoh hSBg hCRe htwistedSpectral in
theorem _root_.FurtherClosedImplications.ModularityImplications.serre_fontaineMazur_compatibleSystems : (Main ∧ HasseWeilTotallyReal ∧ SatoTateNonCMTotallyReal ∧ SerreCMCriterion ∧ RealJModularityCMField ∧ ReciprocalGenusTwoModularity) ∧
    (SerreAny ∧ SerreAll ∧ SerreFiniteFlatAnyCharacter ∧ SerreFlat) ∧
    (G.FontaineMazurStatements.FontaineMazurParallelWeight ∧ G.FontaineMazurStatements.FontaineMazurAnyResidueField ∧ FontaineMazurOrdinaryAnyCharacter ∧ FontaineMazurOrdinaryLevelPrimeToP) ∧ (G.FontaineMazurStatements.CompatibleSystemModularityParallel ∧ OrdinaryCompatibleSystemModular) :=
  ⟨⟨(ClosedImplications.FirstModularityImplications.main hGA1 hCoh hSBg), (FurtherClosedImplications.ModularityImplications.mainZ hGA1 hCoh hSBg), (ClosedImplications.FirstModularityImplications.satoTateCM hGA1 hCoh hSBg), cmCrit, (FurtherClosedImplications.ModularityImplications.realJAll hGA1 hCoh hSBg), (ClosedImplications.FirstModularityImplications.genus2 hGA1 hCoh hSBg)⟩, ⟨(FurtherClosedImplications.ModularityImplications.serreAny hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.serreAll hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.serreFlatN hGA1 hCoh hSBg), (FurtherClosedImplications.ModularityImplications.serreFlat hGA1 hCoh hSBg)⟩,
    ⟨(FurtherClosedImplications.ModularityImplications.G.fm hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.D.fontaineMazur_second_statement hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.fontaineMazurOrdN hGA1 hCoh hSBg), (FurtherClosedImplications.ModularityImplications.fontaineMazurOrdL hGA1 hCoh hSBg)⟩, (FurtherClosedImplications.ModularityImplications.G.sys hGA1 hCoh hSBg hCRe htwistedSpectral), (FurtherClosedImplications.ModularityImplications.ordinaryCompatibleSystemModular_holds₂ hGA1 hCoh hSBg)⟩
end TotallyRealModularity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (normOfPlaceUnder)
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace AbelianSurfaceModularity
namespace ModularSumsAndInduction
variable {l n n' : ℕ} [Fact l.Prime]
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.ModularSumsAndInduction.mod_ind (ι : Ql l ≃+* ℂ) (w : ℕ) (k : Fld) [NumberField k] (r : Rep n (Ql l)) (r' : Rep n' (Ql l)) (k' : Fld)
    [NumberField k'] (hk : TR k) (le : k ≤ k') (hc : TR k' ∨ IsCMSubfield₂ k') (hr : IsContinuousFinitelyRamified k r) (hr' : IsContinuousFinitelyRamified k' r') (hi : IsInd k k' r' r)
    (hm : Mod w ι k' r') : Mod w ι k r := by
  obtain ⟨d, σ, hσ, hu, ht⟩ := hi
  obtain ⟨S', u', rk', B', H'⟩ := hm
  letI alg : Algebra k k' := (AutomorphicRepresentationsGL.incl le).toAlgebra
  haveI : IsTotallyReal k := hk.2
  have hC : RamanujanSelberg.C1 k k' := ((((ModusPonensForm.ConditionalMainTheorem.main hGA1) k).2.2.2.2 k').2 (hc.imp (·.2) isCMField_of_isCMSubfield)).1
  choose T hrank hunit hsat hinf using fun j => hC (S'.f j)
  have hdim : n = d * n' := by
    have e1 := ht 1 (one_mem _)
    simp only [mul_one, inv_mul_cancel, one_mem, if_true, hr.hom.one, hr'.hom.one, Units.val_one, Matrix.trace_one,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1
    exact_mod_cast e1
  have hd : Module.finrank k k' = d := (BaseChangeAndInduction.Q.finrank_eq le).trans (card_idx hσ hu)
  obtain ⟨B₁, hB₁⟩ := hr'.fin
  obtain ⟨B₂, hB₂⟩ := SolubleTowers.FrobeniusMatching.unram k' inferInstance
  refine ⟨cat T, cat_unitary _ hunit, ?_, B' ∪ B₁ ∪ B₂, fun P hP ho φ hφ => ?_⟩
  · rw [cat_rank, Finset.sum_congr rfl fun j _ => hrank j, ← Finset.sum_mul, hd]
    show S'.rank * d = n
    rw [rk', hdim, mul_comm]
  haveI := hP
  obtain ⟨v, hvd⟩ : ∃ v, v = TotallyRealModularity.pl k P hP := ⟨_, rfl⟩
  rw [← hvd]
  have hv : P.under (𝓞 k) = v.asIdeal := hvd ▸ under_eq_place_asIdeal k P hP
  have hO : ∀ Q : Ideal Zb, Q.IsMaximal → Q.under (𝓞 k) = v.asIdeal → Off (B' ∪ B₁ ∪ B₂) Q := fun Q hQ e p hp hpp hq => by
    haveI := hQ
    exact ho p hp hpp ((TameTaylorWilesSystems.UnitaryFormTowers.same_nat (trans_primes k P Q (hv.trans e.symm)) p).2 hq)
  have hUn : AutomorphicTensorProduct.UnrIn le v := (BaseChangeAndInduction.Q.ramification_inertia_unramified_place le v).2 fun q hq => by
    obtain ⟨Q, hQ, e1, e2⟩ := BaseChangeAndInduction.Q.exists_max le hq
    haveI := hQ
    haveI : IsScalarTower k k' Qb := .of_algebraMap_eq fun _ => rfl
    rw [← e1]
    refine (CharactersWithLocalConditions.dict k k' Q).1.2 ?_
    rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
    exact inf_le_left.trans (hB₂ Q hQ (off_r (hO Q hQ e2)))
  have hram : ∀ x : AutomorphicTensorProduct.Pl k', x.under (𝓞 k) = v → x.asIdeal.ramificationIdx (𝓞 k) = 1 := fun x e =>
    (BaseChangeAndInduction.Q.ramification_inertia_unramified_place le v).1 hUn x.asIdeal ⟨x.isPrime, ⟨by rw [← e]; rfl⟩⟩
  have hund : ∀ x : AutomorphicTensorProduct.Pl k', AutomorphicTensorProduct.und le x = x.under (𝓞 k) := fun x => (AutomorphicTensorProduct.placeBelow_eq_iff₃ le x _).2 rfl
  have exF : ∀ x : AutomorphicTensorProduct.Pl k', ∃ (Q : Ideal Zb) (ψ : G), Q.IsMaximal ∧ Q.under (𝓞 k') = x.asIdeal ∧ IsFrob k' Q ψ := fun x => by
    obtain ⟨ψ, hψ⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := k') _ (WeilDeligneTheory.ptV k' x).max
    exact ⟨_, ψ, (WeilDeligneTheory.ptV k' x).max, (WeilDeligneTheory.ptV k' x).ov, hψ⟩
  choose Pw φw hPm hPo hPf using exF
  have exB : ∀ x : AutomorphicTensorProduct.Pl k', ∃ b : Fin S'.r → Multiset ℂ, x ∈ BaseChangeAndInduction.ov le v → (∀ i, RamanujanSelberg.Sat x (S'.f i).φ (b i)) ∧
      (∑ i, b i).map (fun z : ℂ => ((√(normOfPlaceUnder k' (Pw x)) : ℝ) : ℂ) ^ w * z) =
        ((r' (φw x)).val.charpoly.map ι.toRingHom).roots := fun x => by
    by_cases hx : x ∈ BaseChangeAndInduction.ov le v
    · have ux := AutomorphicTensorProduct.mem_placesOver₅.1 hx
      obtain ⟨a, ⟨b, hb, hab⟩, e⟩ := H' (Pw x) (hPm x) (off_l (off_l (hO _ (hPm x) (under_of le (hPo x) ux)))) (φw x) (hPf x)
      have ep : TotallyRealModularity.pl k' (Pw x) (hPm x) = x := IsDedekindDomain.HeightOneSpectrum.ext ((under_eq_place_asIdeal _ _ _).symm.trans (hPo x))
      rw [ep] at hb hab
      refine ⟨b, fun _ => ⟨hb, ?_⟩⟩
      have : a = ∑ i, b i := by
        rw [hab]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [u' i]
        simp
      rw [← this]
      exact e
    · exact ⟨0, fun h => absurd h hx⟩
  choose bb hbb using exB
  have hs : {x : AutomorphicTensorProduct.Pl k' | x.under (𝓞 k) = v} = ((BaseChangeAndInduction.ov le v : Finset _) : Set _) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, AutomorphicTensorProduct.mem_placesOver₅, hund]
  have hSat : ∀ i, (T i).HasIsobaricSatakeParameters v (∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x))) := fun i => by
    have := hsat i v (fun x => bb x i) fun x e => ⟨hram x e, (hbb x (AutomorphicTensorProduct.mem_placesOver₅.2 ((hund x).trans e))).1 i⟩
    rw [hs, finsum_mem_coe_finset] at this
    have e : ∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x)) =
        ∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (x.asIdeal.inertiaDeg (𝓞 k))) :=
      Finset.sum_congr rfl fun x _ => by rw [BaseChangeAndInduction.Q.fd_eq le x]
    rw [e]
    exact this
  refine ⟨_, cat_sat T v _ hSat, ?_⟩
  refine SolubleTowers.CocycleEigenvalues.multiset_eq _ _ fun j => ?_
  have e1 := tr_formula le ι hr'.hom hσ hu ht hφ hv hUn (fun Q hQ e => hB₁ Q hQ (off_r (off_l (hO Q hQ e)))) Pw φw
    (fun x _ => ⟨hPm x, hPo x, hPf x⟩) j
  have e2 : (∑ i, ∑ x ∈ BaseChangeAndInduction.ov le v, (bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x))) =
      ∑ x ∈ BaseChangeAndInduction.ov le v, (∑ i, bb x i).bind (nthRoots (AutomorphicTensorProduct.fd le x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (bind_sum _ _ _).symm
  rw [tr_pow_roots, ← Units.val_pow_eq_pow_val, ← hr.hom.pow hφ.1, e1, Multiset.map_map, e2, ps_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have ux := AutomorphicTensorProduct.mem_placesOver₅.1 hx
  have eq : normOfPlaceUnder k' (Pw x) = normOfPlaceUnder k P ^ AutomorphicTensorProduct.fd le x := by
    rw [q_up le (hPo x) ux, qP_eq_absNorm v (under_of le (hPo x) ux), ← qP_eq_absNorm v hv]
  have h2 := ps_bind (BaseChangeAndInduction.fd_pos le x) (((√(normOfPlaceUnder k P) : ℝ) : ℂ) ^ w) (∑ i, bb x i) j
  rw [sq_pow, ← eq, (hbb x hx).2] at h2
  exact h2
end ModularSumsAndInduction
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.modularSumInduction_holds₂ : T.ModularSumInduction := fun l n n' _ ι w k _ r r' =>
  ⟨ModularSumsAndInduction.mod_zero r, fun n'' r'' h' h'' hc => ModularSumsAndInduction.mod_sum r r' r'' h' h'' hc,
    fun k' _ hk le hc hr hr' hi hm => (FurtherClosedImplications.ModularInductionTensor.ModularSumsAndInduction.mod_ind hGA1) ι w k r r' k' hk le hc hr hr' hi hm⟩
end AbelianSurfaceModularity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder)
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity.IsobaricTensorProduct
variable {k : Fld} [NumberField k]
include hGA1 in
theorem _root_.FurtherClosedImplications.ModularInductionTensor.IsobaricTensorProduct.tens (h : TR k ∨ IsCMSubfield₂ k) (f f' : RamanujanSelberg.Form k) (hf : f'.IsTemperedAtAlmostAllPlaces) : ∃ S : RamanujanSelberg.RealIsobaricSum k, S.rank = f.n * f'.n ∧ S.Unitary ∧
    ∀ w a a', RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a' → S.HasIsobaricSatakeParameters w (a.bind fun z => a'.map (z * ·)) := by
  obtain ⟨F, _, _, _, _, t⟩ := tw h
  obtain ⟨S, h1, -, h3⟩ := ((ClosedImplications.SO.towers hGA1) F k t).1 f f'
  obtain ⟨u, v, -⟩ := h3 (Or.inr hf)
  exact ⟨S, h1, u, v⟩
end AbelianSurfaceModularity.IsobaricTensorProduct
end
end
