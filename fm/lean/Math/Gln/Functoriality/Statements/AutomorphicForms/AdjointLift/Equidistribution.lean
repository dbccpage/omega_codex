import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLiftStatements
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.TemperedSystem
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.PrimeNumberTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DecompositionClauses
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.SymmetricPowers
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.RankTwoProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.GL3Pieri
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalityCriteria
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TransferCuspidality
section
open NumberField Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.LowRankEquidistribution
open RamanujanSelberg CyclicBaseChange CyclicBaseChange.SatoTateFromSymPowers CyclicBaseChange.SatoTateGLThree

theorem prime_number_theorem_holds : CyclicBaseChange.TraceMeanPrimeNumberTheorem := CyclicBaseChange.pNT CyclicBaseChange.plN CyclicBaseChange.zetaN (CyclicBaseChange.logWeightedPrimeNumberTheorem_of_cheb_logD ArtinSatoTate.wiener_ikehara_chebyshev CyclicBaseChange.cheb CyclicBaseChange.eulerProductLogDerivExtension_holds) CyclicBaseChange.unl

variable {F : Type} [Field F] [NumberField F]

theorem dihedral_or_bounded_or_satoTate (𝒮 : Sys F) (f : Form F) (hn : f.n = 2) (hU : CyclicBaseChange.Unr f) : Dihedral f ∨
    (Bounded f ∧ ∀ τ s t, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {s, t} → s = t) ∨ (CyclicBaseChange.SymCusp f ∧ SatoTateAbsoluteTraceLaw f ∧ SatoTateAllComponents f) := by
  have hB := CyclicBaseChange.basic
  have hTe := 𝒮.tmp f (by omega) hU
  obtain ⟨π, hr, hd, hi⟩ := 𝒮.dn f hTe
  have h2 : 𝒮.rk π = 2 := hr.trans hn
  have hsat : ∀ᶠ v in cofinite, Sat v f.φ (𝒮.sa π v) := by
    filter_upwards [hTe] with v ⟨a, ha, _⟩
    rw [hd v a ha]
    exact ha
  rcases CyclicBaseChange.systemTrichotomyOfFusionGraph_holds CyclicBaseChange.fusionGraphTrichotomy_holds CyclicBaseChange.basic F 𝒮 π h2 with ⟨η, h1, hne, ht⟩ | ⟨⟨N, hN, hb⟩, hs⟩ | h3
  · left
    obtain ⟨g, hg, hgs, _⟩ := 𝒮.up η
    refine ⟨g, hg.trans h1, ?_, ?_⟩
    · intro hall
      have hTg : g.IsTemperedAtAlmostAllPlaces := by
        filter_upwards [hgs, 𝒮.card η] with v h3 h4
        exact ⟨_, h3, h4.2⟩
      obtain ⟨A, _, hAd, _⟩ := 𝒮.dn g hTg
      apply hne
      have : ({η} : Multiset 𝒮.C) = {𝒮.one} := by
        refine (hB F 𝒮).1 _ _ ?_
        filter_upwards [hgs, hall, 𝒮.one_sa] with v a b c
        have e1 := hAd v _ a
        have e2 := hAd v _ b
        simp only [Multiset.singleton_bind]
        rw [c, ← e2, e1]
      simpa using this
    · filter_upwards [hsat, hgs, 𝒮.card η, 𝒮.tensor_satake π η] with v a b c d
      obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (c.1.trans h1)
      refine ⟨_, z, a, hz ▸ b, ?_⟩
      rw [ht, hz, Multiset.singleton_bind] at d
      have d' : 𝒮.sa π v = (𝒮.sa π v).map (z * ·) := by
        conv_lhs => rw [d]
        simp only [tn, Multiset.map_singleton, Multiset.bind_singleton, mul_comm]
      exact d'.symm
  · right; left
    refine ⟨⟨N, hN, ?_⟩, fun τ s t hl => hs τ s t (hi τ _ hl)⟩
    filter_upwards [pair_ae 𝒮 h2, hsat, hb] with v ⟨α, β, hv, _, _⟩ h3 h4
    exact ⟨α, β, hv ▸ h3, h4 α β hv⟩
  · right; right
    exact CyclicBaseChange.sTS prime_number_theorem_holds CyclicBaseChange.plN CyclicBaseChange.placeCountRealVersusNatural_holds CyclicBaseChange.weylCriterionDensity_holds CyclicBaseChange.weylCriterionEven_holds CyclicBaseChange.basic F 𝒮 f π h2 hsat hd h3

theorem forms2 (h : TransferCuspidality.TransfersOverField F) : CompletedLFunctionResults.TrichotomySatoTateRankTwo F := by
  obtain ⟨𝒮⟩ := TransferCuspidality.TemperedFormSystem.nonempty_temperedSystem_of_transfers h
  intro f hn hU
  refine ⟨dihedral_or_bounded_or_satoTate 𝒮 f hn hU, fun hnd ⟨τ, s, t, hl, hne⟩ => ?_⟩
  rcases dihedral_or_bounded_or_satoTate 𝒮 f hn hU with h | ⟨_, h⟩ | h
  · exact absurd h hnd
  · exact absurd (h τ s t hl) hne
  · exact h

theorem key3 (𝒮 : Sys F) (hs : ∀ f : Form F, f.n = 3 → CyclicBaseChange.Unr f → Lift f 2 0) (f : Form F) (hn : f.n = 3) (hU : CyclicBaseChange.Unr f) :
    Level f 1 ∧ (∀ l, 1 ≤ l → Level f l → ∀ a b, a + b ≤ l + 1 → Lift f a b) ∧
      (CuspLift f 1 1 → Level f 2) ∧ ((∀ l, Level f l) → CyclicBaseChange.SatoTateGL3 f) := by
  have hPi := CyclicBaseChange.pieri
  obtain ⟨π, D⟩ := exists_isRankThreeImageInSystem 𝒮 f hn hU
  obtain ⟨S, hS2⟩ := exists_isSchurLift_of_lift hPi D (hs f hn hU)
  obtain ⟨l1, st, l2⟩ := CyclicBaseChange.systemLevelInductionOfBasedRing_holds CyclicBaseChange.basedRingLevelInduction_holds CyclicBaseChange.pieri CyclicBaseChange.basic F 𝒮 π D.1 ⟨S, hS2⟩
  refine ⟨(level_iff hPi D 1).2 l1, fun l h1 hl a b hab => ?_,
    fun hc => (level_iff hPi D 2).2 (l2 ((cusp_iff hPi D).1 hc)),
    fun hall => st3 CyclicBaseChange.basic hPi prime_number_theorem_holds CyclicBaseChange.plN CyclicBaseChange.placeCountRealVersusNatural_holds (CyclicBaseChange.weyl3A CyclicBaseChange.pieri CyclicBaseChange.schurCharacterOrthogonalityGL3_holds CyclicBaseChange.dense3) D
      fun l => (level_iff hPi D l).1 (hall l)⟩
  obtain ⟨S, h⟩ := st l h1 ((level_iff hPi D l).1 hl) a b hab
  exact lift_of CyclicBaseChange.basic hPi D h

theorem forms3 (h : TransferCuspidality.TransfersOverField F) (hs : ∀ f : Form F, f.n = 3 → CyclicBaseChange.Unr f → Lift f 2 0) : CompletedLFunctionResults.DichotomySatoTateRankThree F := by
  obtain ⟨𝒮⟩ := TransferCuspidality.TemperedFormSystem.nonempty_temperedSystem_of_transfers h
  intro f hn hU
  obtain ⟨k1, ks, kc, kt⟩ := key3 𝒮 hs f hn hU
  refine ⟨⟨k1, ks⟩, fun hc a b hab => ks 2 (by norm_num) (kc hc) a b hab, ?_⟩
  by_cases hall : ∀ l, Level f l
  · exact Or.inl ⟨hall, kt hall⟩
  · right
    have hex : ∃ l, ¬ Level f l := not_forall.1 hall
    have hl := Nat.find_spec hex
    have hmin : ∀ k < Nat.find hex, Level f k := fun k hk => not_not.1 (Nat.find_min hex hk)
    have h2 : 2 ≤ Nat.find hex := by
      by_contra hlt
      have h01 : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
      apply hl
      rcases h01 with h | h <;> rw [h]
      · exact ⟨fun a b h => k1.1 a b (by omega), fun a b a' b' m h1 h2 => k1.2 a b a' b' m (by omega) (by omega)⟩
      · exact k1
    exact ⟨_, h2, hl, hmin _ (by omega), fun a b hab => ks (Nat.find hex - 1) (by omega) (hmin _ (by omega)) a b (by omega)⟩

theorem count_top : Tendsto (fun X : ℝ => ({v : Pl F | q v ≤ X}.ncard : ℝ)) atTop atTop := by
  have h1 := CyclicBaseChange.primeIdeal prime_number_theorem_holds CyclicBaseChange.plN CyclicBaseChange.placeCountRealVersusNatural_holds F
  have h2 : Tendsto (fun X : ℝ => X / Real.log X) atTop atTop := by
    have h3 : Tendsto (fun X : ℝ => Real.log X / X) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h4 : Tendsto (fun X : ℝ => Real.log X / X) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩
      filter_upwards [eventually_gt_atTop 1] with X hX
      exact div_pos (Real.log_pos hX) (by linarith)
    refine (tendsto_inv_nhdsGT_zero.comp h4).congr fun X => ?_
    simp [Function.comp, inv_div]
  refine (h1.pos_mul_atTop one_pos h2).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with X hX
  have : X / Real.log X ≠ 0 := (div_pos (by linarith) (Real.log_pos hX)).ne'
  exact div_mul_cancel₀ _ this

theorem dens_congr {P Q : Pl F → Prop} {d : ℝ} (h : ∀ᶠ v in cofinite, P v ↔ Q v) (hD : CyclicBaseChange.HasNaturalDensityOfPlaces P d) : CyclicBaseChange.HasNaturalDensityOfPlaces Q d := by
  have hE : {v | ¬ (P v ↔ Q v)}.Finite := h
  set E := {v | ¬ (P v ↔ Q v)} with hEd
  have hN := count_top (F := F)
  have hz : Tendsto (fun X : ℝ => (E.ncard : ℝ) / ({v : Pl F | q v ≤ X}.ncard : ℝ)) atTop (𝓝 0) :=
    hN.const_div_atTop _
  have hd : Tendsto (fun X : ℝ => ({v | q v ≤ X ∧ Q v}.ncard : ℝ) / {v : Pl F | q v ≤ X}.ncard -
      ({v | q v ≤ X ∧ P v}.ncard : ℝ) / {v : Pl F | q v ≤ X}.ncard) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hN.eventually_gt_atTop 0] with X hX
    have hT : {v : Pl F | q v ≤ X}.Finite := Set.finite_of_ncard_pos (by exact_mod_cast hX)
    have fin : ∀ R : Pl F → Prop, {v | q v ≤ X ∧ R v}.Finite := fun R => hT.subset fun v hv => hv.1
    have c1 : {v | q v ≤ X ∧ P v}.ncard ≤ {v | q v ≤ X ∧ Q v}.ncard + E.ncard := by
      refine (Set.ncard_le_ncard (t := {v | q v ≤ X ∧ Q v} ∪ E) (fun v hv => ?_) ((fin _).union hE)).trans
        (Set.ncard_union_le _ _)
      by_cases e : P v ↔ Q v
      · exact Or.inl ⟨hv.1, e.1 hv.2⟩
      · exact Or.inr e
    have c2 : {v | q v ≤ X ∧ Q v}.ncard ≤ {v | q v ≤ X ∧ P v}.ncard + E.ncard := by
      refine (Set.ncard_le_ncard (t := {v | q v ≤ X ∧ P v} ∪ E) (fun v hv => ?_) ((fin _).union hE)).trans
        (Set.ncard_union_le _ _)
      by_cases e : P v ↔ Q v
      · exact Or.inl ⟨hv.1, e.2 hv.2⟩
      · exact Or.inr e
    have c1' : ({v | q v ≤ X ∧ P v}.ncard : ℝ) ≤ {v | q v ≤ X ∧ Q v}.ncard + E.ncard := by exact_mod_cast c1
    have c2' : ({v | q v ≤ X ∧ Q v}.ncard : ℝ) ≤ {v | q v ≤ X ∧ P v}.ncard + E.ncard := by exact_mod_cast c2
    rw [← sub_div, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hX]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hX.le
  have := hD.add hd
  simp only [add_zero, add_sub_cancel] at this
  exact this

end CompletedLFunctionTheory.LowRankEquidistribution
end
end
section
open NumberField Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.LowRankEquidistribution
open RamanujanSelberg CyclicBaseChange

theorem pair_eq {a b c d : ℂ} (h : ({a, b} : Multiset ℂ) = {c, d}) : a + b = c + d ∧ a * b = c * d := by
  have h1 := congrArg Multiset.sum h
  have h2 := congrArg Multiset.prod h
  simpa [Multiset.insert_eq_cons] using And.intro h1 h2

variable {F : Type} [Field F] [NumberField F]

theorem satoTate_of_admissible (x : TransferCuspidality.CuspidalityInputs) (tr : TransferCuspidality.AdmissibleTransfers) (sc : TransferCuspidality.SymCrit) (fl : AutomorphicRepresentation.FamLink) (hF : SolubleTowers.Admissible F) : CompletedLFunctionResults.SatoTate F := by
  intro π α β hUC hD hT hO hI
  obtain ⟨f, hp⟩ : TransferCuspidality.IsCuspidalFamily (TransferCuspidality.two α β) := (fl F _).2 ⟨2, π, hUC⟩
  have hsc := sc F hF f α β hp
  have hall : ∀ k, TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k) := fun k =>
    ((hsc.1 k).2.1).2 ⟨fun h => absurd h hD, fun h => absurd h hT, fun h => absurd h hO, fun h => absurd h hI⟩
  obtain ⟨hnd, hnb⟩ := hsc.2.2.2.1.1 hall
  have : Infinite (Pl F) := TemperedSystemBasics.infinite_finitePlaces₂
  have hn : f.n = 2 := by
    obtain ⟨v, hv⟩ := hp.exists
    have := hv.1
    simpa [TransferCuspidality.two, Multiset.insert_eq_cons] using this.symm
  have hU : CyclicBaseChange.Unr f := hp.mono fun v h => ⟨_, h⟩
  have hpv : ∀ᶠ v in cofinite, Sat v f.φ {α v, β v} := hp
  have hu : ∀ᶠ v in cofinite, ∀ a b, Sat v f.φ {a, b} → ({a, b} : Multiset ℂ) = {α v, β v} :=
    hpv.mono fun v h a b h' => (x.ops F).2.1 f v _ _ h' h
  obtain ⟨-, hab, hfull⟩ : CyclicBaseChange.SymCusp f ∧ SatoTateAbsoluteTraceLaw f ∧ SatoTateAllComponents f := by
    rcases ((forms2 (tr.1 F hF)) f hn hU).1 with h | h | h
    · exact absurd h hnd
    · exact absurd h.1 hnb
    · exact h
  refine ⟨fun X Y h0 h1 h2 => dens_congr ?_ (hab X Y h0 h1 h2),
    fun r hr hj e he X Y h0 h1 h2 => dens_congr ?_ (hfull r ⟨hr, fun j => ?_⟩ e he X Y h0 h1 h2)⟩
  · filter_upwards [hpv, hu] with v h u
    constructor
    · rintro ⟨a, b, s, m⟩
      rwa [(pair_eq (u a b s)).1] at m
    · exact fun m => ⟨α v, β v, h, m⟩
  · filter_upwards [hpv, hu] with v h u
    constructor
    · rintro ⟨a, b, s, m, t, ht, m'⟩
      obtain ⟨e1, e2⟩ := pair_eq (u a b s)
      exact ⟨e2 ▸ m, t, ht, e1 ▸ m'⟩
    · rintro ⟨m, t, ht, m'⟩
      exact ⟨α v, β v, h, m, t, ht, m'⟩
  · rw [← hj j]
    constructor
    · intro g
      filter_upwards [g, hu] with v ⟨a, b, s, m⟩ u
      rwa [(pair_eq (u a b s)).2] at m
    · intro g
      filter_upwards [g, hpv] with v m h
      exact ⟨α v, β v, h, m⟩

end CompletedLFunctionTheory.LowRankEquidistribution
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.LowRankEquidistribution
open RamanujanSelberg CyclicBaseChange

theorem sym2_three (x y z : ℂ) : CyclicBaseChange.sym2 {x, y, z} = {x * x, x * y, x * z, y * y, y * z, z * z} := by
  have e : ({x, y, z} : Multiset ℂ).powersetCard 2 = {{x, y}, {x, z}, {y, z}} := by
    simp [Multiset.insert_eq_cons, Multiset.powersetCard_cons, Multiset.powersetCard_one, ← Multiset.cons_zero]
  rw [CyclicBaseChange.sym2, CyclicBaseChange.exteriorSquareProducts, e]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, sq]
  simp only [← Multiset.singleton_add]
  abel

variable {F : Type} [Field F] [NumberField F]

theorem liftTwo (K : AutomorphicRepComparison.AutomorphicHypotheses) (x : TransferCuspidality.CuspidalityInputs) (l : LocalCorrespondence.LLC) (sq : SymmetricSquareGLThree) (hF : SolubleTowers.Admissible F) (f : Form F) (hn : f.n = 3)
    (hu : CyclicBaseChange.Unr f) : CyclicBaseChange.Lift f 2 0 := by
  have cm := AutomorphicRepComparison.unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion K x.jacquetShalikaCriterion₂
  have : Infinite (Pl F) := TemperedSystemBasics.infinite_finitePlaces₂
  obtain ⟨-, -, ⟨a₀, ε, rec, hL⟩, -⟩ := l
  let a : Pl F → Multiset ℂ := fun v => if h : ∃ a, Sat v f.φ a then h.choose else 0
  have hp : TransferCuspidality.Par f a := hu.mono fun v h => by
    simp only [a, dif_pos h]
    exact h.choose_spec
  obtain ⟨n, π, hπ⟩ := (cm.2.1 F a).1 ⟨f, hp⟩
  have hn3 : n = 3 := by
    obtain ⟨v, h1, h2⟩ := (hp.and hπ.2.2).exists
    have e1 := h1.1
    have e2 := h2.1
    omega
  subst hn3
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  have hk : SolubleTowers.Adm k := AutomorphicRepComparison.models.2.2.1 k F σ hF
  obtain ⟨π₀, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds K a₀ ε rec hL k F σ 3).1 π hπ.1
  have U := L.uni.1 hπ.2.1
  have hs := AutomorphicRepComparison.TransferCuspidality₂.sat_of cm.1 hL σ L hπ
  obtain ⟨ψ₀, hS, -, -, h⟩ := sq k hk π₀ U
  have hb := h F σ a hs
  obtain ⟨S, hSu, hSs⟩ := ((cm.1 a₀ ε rec hL k F σ).2 ψ₀ 6 _ hS hb).1
  refine ⟨S, hSu, ?_⟩
  filter_upwards [hp, hSs] with v h1 h2
  obtain ⟨x, y, z, e⟩ := Multiset.card_eq_three.1 (h1.1.trans hn)
  refine ⟨x, y, z, e ▸ h1, ?_⟩
  rw [(CyclicBaseChange.pieri 0 0 x y z).2.2.2.2.2.2.2.1]
  rw [e] at h2
  convert h2 using 1
  exact (sym2_three x y z).symm

end CompletedLFunctionTheory.LowRankEquidistribution
end
end
section
namespace CompletedLFunctionTheory
theorem sT2 : SatoTateRankTwoReduction := fun x tr sc fl F _ _ hF => ⟨LowRankEquidistribution.satoTate_of_admissible x tr sc fl hF, LowRankEquidistribution.forms2 (tr.1 F hF)⟩
theorem sT3 : RankThreeFormsReduction := fun tr s F _ _ hF => LowRankEquidistribution.forms3 (tr.1 F hF) (s F hF)
theorem s2L : S2L := fun K x l sq _ _ _ hF f hn hu => LowRankEquidistribution.liftTwo K x l sq hF f hn hu
end CompletedLFunctionTheory
end
