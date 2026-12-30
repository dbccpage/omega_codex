import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelLine
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.DiscRestriction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.EvaluationConstants
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.UnitSeries
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.SpanningRows
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.LevelBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.Injectivity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.OverSubring
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientRows
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelCongruence
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.LinearIndependence
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.ConstantSections
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.OnDisc
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem linearIndependent_of_pivots {L I J : Type} [Field L] [Fintype I] [DecidableEq I] (w : I → J → L) (piv : I → J)
    (h : ∀ i i', w i (piv i') = if i = i' then 1 else 0) : LinearIndependent L w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrFun hg (piv i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, Pi.zero_apply, mul_ite, mul_one, mul_zero] at this
  simpa using this

theorem spanningRowsGeneric_holds (h1 : SyP_1) (h1u : NonvanishingSeriesIsUnit) (h2 : SectionModuleEquations) (h2L : GeneratorsFreeConstantSystem) (h3c : KernelLineTransfer) (h3e : NonzeroKernelTransfer) (h4L : MaximalOrderKernelLine) (h4R : PivotRowsSpanTransporter) (h4z : NonzeroKernelOfInfinitePoints) (h4b : PivotRowsOnDisc)
    (h5 : GluedEntriesValues) (hK : ProjectedKernelSpannedBySubring) (hLm : GenericRiemannRochConstantSystem) (ho : NonzeroSectionHasDiscOrder) (hfin : SectionDiscOrderBounded) (hB1 : KernelLineBaseChange) (hB2 : NonzeroKernelOverFractionField) (hB3 : TrivialKernelOverFractionField) (hG : DiscValuesGlue) : SpanningRowsGeneric := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' F _ _ M τ X W d d' n n' m t₁ t₂ u₁ u₂ ν Si hTw hSi hex
  obtain ⟨G0, hG0⟩ := exists_gap_order_bound S'.D
  obtain ⟨q, hq1, hq2, hq3, hq4, hq5, hq6⟩ := exists_level_bound (r' := r') n n' G0 ν
  obtain ⟨E1n, hE1n, hinj1, hk1n, -, hlf1, -⟩ := h2 l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W (RationalOffDiscSubring S) _ (Or.inl rfl) (subset_rationalOffDiscSubring S) d t₁ u₁ 0 hTw.1 n q G0 hG0 hq5
  obtain ⟨E1n', hE1n', -, hk1n', -, -, -⟩ := h2 l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W (RationalOffDiscSubring S) _ (Or.inl rfl) (subset_rationalOffDiscSubring S) d t₁ u₁ 0 hTw.1 n' q G0 hG0 hq6
  obtain ⟨E2n, hE2n, -, hk2n, -, hlf2, hz2n⟩ := h2 l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W (RationalOnDiscSubring S) _ (Or.inr rfl) (subset_rationalOnDiscSubring S) d' t₂ u₂ ν hTw.2.1 n q G0 hG0 hq3
  obtain ⟨E2n', hE2n', -, hk2n', -, -, hz2n'⟩ := h2 l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W (RationalOnDiscSubring S) _ (Or.inr rfl) (subset_rationalOnDiscSubring S) d' t₂ u₂ ν hTw.2.1 n' q G0 hG0 hq4
  choose lf1 hlf1U hlf1c _ using hlf1
  choose lf2 hlf2U hlf2c hlf2z using hlf2
  choose Ph iPh π hπ hinj hlift hsurj ev hev hevf hz using fun j => h1 l f r k ρ R Ω κ P b S F M τ X j
  have hι0 : Function.Injective (OffDiscSubringMap (π 0)) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have h := hinj 0 ⟨x.1, x.2.2⟩ x.2.1 hx
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  haveI : IsDomain (RationalOffDiscSubring S) := Function.Injective.isDomain (OffDiscSubringMap (π 0)) hι0
  have hfirstRingLe : ∀ x : S.K, x ∈ RationalOffDiscSubring S → x ∈ RationalSeriesSubring₂ S := fun x hx => hx.2
  have hsecondRingLe : ∀ x : S.K, x ∈ RationalOnDiscSubring S → x ∈ RationalSeriesSubring₂ S := fun x hx => hx.2

  have hW1 : ∀ k', ∀ e ∈ SystemWithCoeffRows E1n (lf1 0) n k', ∀ p, e p ∈ RationalOffDiscSubring S := fun k' => systemWithCoeffRows_mem _ hE1n (hlf1U 0) n k'
  have hW2 : ∀ k', ∀ e ∈ SystemWithCoeffRows E2n (lf2 0) n k', ∀ p, e p ∈ RationalOnDiscSubring S := fun k' => systemWithCoeffRows_mem _ hE2n (hlf2U 0) n k'
  have hins : ∀ k', ∃ lf : PoleGeneratorIndex S'.D q → RationalOffDiscSubring S, SystemOverSubring (RationalOffDiscSubring S) (SystemWithCoeffRows E1n (lf1 0) n (k' + 1)) =
      insert lf (SystemOverSubring (RationalOffDiscSubring S) (SystemWithCoeffRows E1n (lf1 0) n k')) := fun k' => ⟨_, systemWithCoeffRows_succ _ E1n (lf1 0) (hlf1U 0) n k'⟩
  have hne : ∃ y ∈ SystemKernel₂ (algebraMap (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S))) (SystemOverSubring (RationalOffDiscSubring S) (SystemWithCoeffRows E1n (lf1 0) n 0)), y ≠ 0 := by
    letI := iPh 0
    have hz' : ∀ x : (π 0 |>.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range, x ≠ 0 → {t | DiscRangeEvaluation (π 0) (ev 0) (hevf 0) t x = 0}.Finite := by
      intro x hx
      obtain ⟨x0, rfl⟩ := onDiscSubringRangeMap_surjective (π 0) x
      have h0 : ∃ n, S.C.co x0.1 0 n ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hx (Subtype.ext ((hπ 0 ⟨x0.1, x0.2.2⟩).2 hc))
      have hset : {t | DiscRangeEvaluation (π 0) (ev 0) (hevf 0) t (OnDiscSubringRangeMap (π 0) x0) = 0} = {t | ev 0 t x0 = 0} := by
        ext t; simp only [Set.mem_setOf_eq, discRangeEvaluation_rangeMap]
      rw [hset]; exact hz 0 x0 h0
    haveI : Infinite {z : Ω // ‖b.j z‖ < 1} := infinite_open_unit_disc b
    obtain ⟨y, hy, hy0⟩ := h4z (Ph 0) Ω {z : Ω // ‖b.j z‖ < 1} ((π 0).comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range
      (DiscRangeEvaluation (π 0) (ev 0) (hevf 0)) hz' _ ((fun e => fun p => OnDiscSubringRangeMap (π 0) (e p)) '' SystemOverSubring (RationalOnDiscSubring S) (SystemWithCoeffRows E2n (lf2 0) n 0)) (fun t => by
        obtain ⟨s, hs0, hs⟩ := hex 0 t.1 t.2
        obtain ⟨v, rfl, hv⟩ := (hz2n rfl 0 t.1 t.2 s).1 ((hSi 0 t.1 n s).1 hs)
        refine ⟨v, ?_, fun h => hs0 (by rw [h]; simp [GeneratorCombination])⟩
        rintro _ ⟨e', he', rfl⟩
        have he2 : (fun p => (e' p : S.K)) ∈ E2n := by
          rcases he' with h | ⟨i, ⟨hi1, hi2⟩, -⟩
          · exact h
          · push_cast at hi2; omega
        apply b.j.injective
        have := hv _ he2
        simp only [map_sum, map_mul, map_zero, discRangeEvaluation_rangeMap, hev]
        exact this)
    have himageEqInclusion : (fun e => ((π 0).comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range.subtype ∘ e) ''
        ((fun e => fun p => OnDiscSubringRangeMap (π 0) (e p)) '' SystemOverSubring (RationalOnDiscSubring S) (SystemWithCoeffRows E2n (lf2 0) n 0)) =
        (fun e => (π 0) ∘ e) '' SystemOverSubring (RationalSeriesSubring₂ S) (SystemWithCoeffRows E2n (lf2 0) n 0) := by
      rw [Set.image_image, ← image_systemOverSubring_inclusion (RationalOnDiscSubring S) (RationalSeriesSubring₂ S) rationalOnDiscSubring_le (π 0) _ (hW2 0)]; rfl
    rw [systemKernel_congr _ (π 0) _ _ himageEqInclusion] at hy
    obtain ⟨w, hw, hw0⟩ := h3e l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W d d' t₁ t₂ u₁ u₂ ν hTw 0 (Ph 0) (π 0) (hπ 0) (hsurj 0) n n' q G0
      (-(n : ℤ) + (0 : ℕ)) hG0 hq1 hq2 hq3 hq4 (SystemOverSubring (RationalSeriesSubring₂ S) (SystemWithCoeffRows E1n (lf1 0) n 0)) (SystemOverSubring (RationalSeriesSubring₂ S) (SystemWithCoeffRows E2n (lf2 0) n 0))
      (systemWithCoeffRows_ker X' W (RationalSeriesSubring₂ S) le_rfl (fun e he p => hfirstRingLe _ (hE1n e he p)) (fun i p => hfirstRingLe _ (hlf1U 0 i p)) hk1n (hlf1c 0) 0)
      (systemWithCoeffRows_ker X' W (RationalSeriesSubring₂ S) le_rfl (fun e he p => hsecondRingLe _ (hE2n e he p)) (fun i p => hsecondRingLe _ (hlf2U 0 i p)) hk2n (hlf2c 0) 0)
      (fun e he p => (hW1 0 _ he p).1) (fun e he p => (hW2 0 _ he p).1) ⟨y, hy, hy0⟩
    have hw' : w ∈ SystemKernel₂ (OffDiscSubringMap (π 0)) (SystemOverSubring (RationalOffDiscSubring S) (SystemWithCoeffRows E1n (lf1 0) n 0)) :=
      (systemOverSubring_solution_iff_inclusion (RationalOffDiscSubring S) (RationalSeriesSubring₂ S) rationalOffDiscSubring_le (π 0) _ (hW1 0) w).1 hw
    exact hB2 (Ph 0) (RationalOffDiscSubring S) (OffDiscSubringMap (π 0)) hι0 _ _ ⟨w, hw', hw0⟩
  obtain ⟨o₀, ho₀⟩ := hfin l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W _ d t₁ u₁ 0 (fun x hx => hfirstRingLe _ (subset_rationalOffDiscSubring S hx)) hTw.1 n q
  have hzero : ∃ k', SystemKernel₂ (algebraMap (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S))) (SystemOverSubring (RationalOffDiscSubring S) (SystemWithCoeffRows E1n (lf1 0) n k')) = {0} := by
    refine ⟨(o₀ + n).toNat, hB3 (RationalOffDiscSubring S) _ _ fun v hv => ?_⟩
    obtain ⟨hS, hlow⟩ := (systemWithCoeffRows_ker X' W (RationalOffDiscSubring S) (fun x hx => hx.2) hE1n (hlf1U 0) hk1n (hlf1c 0) _ v).1 hv
    have := ho₀ _ (fun p => (v p).2.2) hS (fun i hi => hlow i (by have := Int.self_le_toNat (o₀ + n); omega))
    funext p; exact Subtype.ext (congrFun this p)
  obtain ⟨kk, s₁, hs₁, hline, hline1⟩ := h4L (RationalOffDiscSubring S) (PoleGeneratorIndex S'.D q) _ hins hne hzero

  have hs₁K : ∀ e ∈ SystemOverSubring (RationalOffDiscSubring S) (SystemWithCoeffRows E1n (lf1 0) n kk), ∑ p, e p * s₁ p = 0 := by
    have hmem : (fun i => algebraMap (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S)) (s₁ i)) ∈
        SystemKernel₂ (algebraMap (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S))) (SystemOverSubring (RationalOffDiscSubring S) (SystemWithCoeffRows E1n (lf1 0) n kk)) := by
      rw [hline]; exact ⟨1, by simp⟩
    intro e he
    apply IsFractionRing.injective (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S))
    rw [map_sum, map_zero]
    simpa using hmem e he
  have hS1 := ((systemWithCoeffRows_ker X' W (RationalOffDiscSubring S) (fun x hx => hx.2) hE1n (hlf1U 0) hk1n (hlf1c 0) kk s₁).1 hs₁K).1
  have hsW : SeriesGeneratorCombination X' W q (fun p => (s₁ p : S.K)) ≠ 0 := by
    intro h; apply hs₁; funext p; exact Subtype.ext (congrFun (hinj1 _ (fun p => (s₁ p).2.2) h) p)
  choose o hoV hoN using ho l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W _ d t₁ u₁ 0 (fun x hx => hfirstRingLe _ (subset_rationalOffDiscSubring S hx)) hTw.1 n q _
    (fun p => (s₁ p).2.2) hsW hS1
  obtain ⟨q', hq'⟩ : ∃ q' : ℕ, ∀ j', (m : ℤ) + n' + o j' ≤ q' := ⟨m + n' + ∑ j', (o j').toNat, fun j' => by
      have h1 : o j' ≤ ((o j').toNat : ℤ) := Int.self_le_toNat _
      have h2 : (o j').toNat ≤ ∑ i, (o i).toNat := Finset.single_le_sum (f := fun i => (o i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
      have h2' : ((o j').toNat : ℤ) ≤ ((∑ i, (o i).toNat : ℕ) : ℤ) := by exact_mod_cast h2
      simp only [Nat.cast_add]; omega⟩
  obtain ⟨-, -, hprod⟩ := h2L l f r' k ρ R Ω κ P b S' F' M' τ' X' (m + q + q' + 2 * G0) G0 hG0
  choose μ hμk hμ using hprod m q (by omega)
  choose μ' hμ'k hμ' using hprod q q' (by omega)
  obtain ⟨-, hEm2L, -⟩ := h2L l f r' k ρ R Ω κ P b S' F' M' τ' X' m G0 hG0
  obtain ⟨Em, hEmk, hEm⟩ := hEm2L m le_rfl
  obtain ⟨EmR, hEmR⟩ : ∃ E : Set (PoleGeneratorIndex S'.D m → RationalOffDiscSubring S), E = {e | ∃ e' ∈ Em, ∀ a, (e a : S.K) = S.C.c (b.j (e' a))} := ⟨_, rfl⟩
  let μR := fun a b' c => (⟨S.C.c (b.j (μ a b' c)), const_mem_rationalOffDiscSubring (hμk a b' c)⟩ : RationalOffDiscSubring S)
  let μ'R := fun a b' c => (⟨S.C.c (b.j (μ' a b' c)), const_mem_rationalOffDiscSubring (hμ'k a b' c)⟩ : RationalOffDiscSubring S)
  obtain ⟨p, cn, cd, piv, hcd, hpiv, hrows⟩ := h4R (RationalOffDiscSubring S) (PoleGeneratorIndex S'.D q) (PoleGeneratorIndex S'.D q) (PoleGeneratorIndex S'.D m) (PoleGeneratorIndex S'.D q')
    (PoleGeneratorIndex S'.D (m + q + q' + 2 * G0)) (SystemOverSubring (RationalOffDiscSubring S) E1n') EmR μR μ'R s₁
  have hD := fun j => linear_system_on_disc (iPh := iPh j) X' X W h3c h4b hB1 hLm hTw n n' m q q' (m + q + q' + 2 * G0) G0 hG0 hq1 hq2 hq3 hq4 j (Ph j) (π j)
    (hπ j) (hinj j) (hsurj j) (ev j) (hev j) (hevf j) (hz j) E1n E2n E1n' E2n' hE1n hE2n hE1n' hE2n' hk1n hk2n hk1n' hk2n' lf1 lf2 hlf1U hlf2U
    hlf1c hlf2c kk s₁ hs₁ hline o hoV hoN Em hEmk hEm μ μ' hμk hμ'k hμ hμ' EmR hEmR μR (fun _ _ _ => rfl) μ'R (fun _ _ _ => rfl) p cn cd piv hcd hpiv hrows
  choose s₂ cn2 cd2 Zj hZj hcd2 hat using hD

  letI : ∀ j, Field (Ph j) := iPh
  have hglue := fun i a => hG l f r k ρ R P S Ph π hπ hlift ⟨(cd i a : S.K), (cd i a).2.2⟩ ⟨(cn i a : S.K), (cn i a).2.2⟩
    (fun j => ⟨(cd2 j i a : S.K), (cd2 j i a).2.2⟩) (fun j => ⟨(cn2 j i a : S.K), (cn2 j i a).2.2⟩)
    (fun j => ⟨(cd2 j i a).2.1, (cn2 j i a).2.1, (hcd2 j i a).1⟩) (fun j => (hcd2 j i a).2)
  choose x2 x3 hx2B hx3B hx2u hrel hπx using hglue
  have h5' := fun i a => h5 l f r k ρ R Ω κ P b S F M τ X (cd i a : S.K) (cn i a : S.K) (x2 i a : S.K) (x3 i a : S.K) (cd i a).2
    (fun h => hcd i a (Subtype.ext h)) (cn i a).2 ⟨hx2B i a, (x2 i a).2⟩ ⟨hx3B i a, (x3 i a).2⟩ (hx2u i a) (hrel i a)
  choose c Zc hexc hZc hval using h5'
  refine ⟨q, q', m + q + q' + 2 * G0, G0, μ, μ', {ξ | ∀ e ∈ Em, ∑ a, e a * ξ a = 0}, o, p, c,
    (⋃ i, ⋃ a, Zc i a) ∪ ⋃ j, Zj j, hG0, hμ, hμ', ?_, hq', ?_, ?_⟩
  · intro x; rw [hEm x]
    exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h2, h1⟩ => ⟨v, h1, h2⟩⟩
  · exact (Set.finite_iUnion fun i => Set.finite_iUnion fun a => hZc i a).union (Set.finite_iUnion hZj)
  intro j z hz hz1
  have hzc : ∀ i a, z ∉ Zc i a := fun i a h => hz (Or.inl (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨a, h⟩⟩))
  have hzj : z ∉ Zj j := fun h => hz (Or.inr (Set.mem_iUnion.2 ⟨j, h⟩))
  obtain ⟨hne, hker, hvan, hnon, hcdne, hpivz, hspanz⟩ := hat j z hz1 hzj
  choose wv hwv hwv2 using fun i a => hval i a j z (hzc i a) hz1
  have hwq : ∀ i a, wv i a = ev j ⟨z, hz1⟩ (cn2 j i a) / ev j ⟨z, hz1⟩ (cd2 j i a) := by
    intro i a
    have e2 : S.C.ev (x2 i a : S.K) j (b.j z) = b.j (ev j ⟨z, hz1⟩ (cd2 j i a)) := by
      rw [← hev j ⟨z, hz1⟩ ⟨_, ⟨hx2B i a, (x2 i a).2⟩⟩, hevf j ⟨z, hz1⟩ _ (cd2 j i a) (hπx i a j).1]
    have e3 : S.C.ev (x3 i a : S.K) j (b.j z) = b.j (ev j ⟨z, hz1⟩ (cn2 j i a)) := by
      rw [← hev j ⟨z, hz1⟩ ⟨_, ⟨hx3B i a, (x3 i a).2⟩⟩, hevf j ⟨z, hz1⟩ _ (cn2 j i a) (hπx i a j).2]
    have h := hwv2 i a
    rw [e2, e3, ← map_mul] at h
    rw [eq_div_iff (hcdne i a)]
    exact b.j.injective h
  have hwfun : wv = fun i a => ev j ⟨z, hz1⟩ (cn2 j i a) / ev j ⟨z, hz1⟩ (cd2 j i a) := funext fun i => funext fun a => hwq i a
  refine ⟨{σ' | ∀ e ∈ E2n', ∑ p, S.C.ev (e p) j (b.j z) * b.j (σ' p) = 0}, fun p => ev j ⟨z, hz1⟩ (s₂ j p), wv, ?_, ?_, ?_, ?_, ?_, hwv, ?_, ?_⟩
  · intro s'
    rw [hSi, hz2n' rfl j z hz1 s']
    exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h2, h1⟩ => ⟨v, h1, h2⟩⟩
  · intro s' hs'
    rw [hSi] at hs'
    have h0 : X'.ex s' * PT_ev W (t₂ 0) j (b.j z) ∈ S'.C.A := hs'.1 0
    rw [hTw.2.1.1, doubleSeries_eval_one, mul_one] at h0
    exact ⟨h0, hs'.2⟩
  · intro h
    apply hne
    funext p
    exact (Fintype.linearIndependent_iff.1 (linearIndependent_sectionGenerators (X' := X') q)) _ h p
  · rw [hSi, hz2n rfl j z hz1]
    exact ⟨_, rfl, hker⟩
  · intro j'
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hlf2z j' (o j') rfl j z hz1]; exact hnon j'
    · rw [hlf2z j' i rfl j z hz1]; exact hvan j' i hi
  · rw [hwfun]; exact linearIndependent_of_pivots _ piv hpivz
  · rw [hwfun]; exact hspanz
end PadicSections.G.LocalCurveModels.Q
