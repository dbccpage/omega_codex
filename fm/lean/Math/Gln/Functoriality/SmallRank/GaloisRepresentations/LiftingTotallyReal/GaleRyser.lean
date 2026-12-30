import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.MonodromyStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.ParahoricLevels
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Purity
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalDescent
section

open Finset
namespace AutomorphyLifting.Y.GaleRyserZeroOneMatrices
section
variable {ρ κ : Type} [Fintype ρ] [DecidableEq κ]

def colS (M : ρ → Finset κ) (i : κ) : ℕ := (univ.filter fun j => i ∈ M j).card

lemma col_sum (M : ρ → Finset κ) (i : κ) : colS M i = ∑ j, if i ∈ M j then 1 else 0 := card_filter _ _

lemma dbl_count (M : ρ → Finset κ) (I : Finset κ) : ∑ i ∈ I, colS M i = ∑ j, (I ∩ M j).card := by
  simp only [col_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter, filter_mem_eq_inter]

lemma sum_columnSum_le_sum_min (M : ρ → Finset κ) (I : Finset κ) : ∑ i ∈ I, colS M i ≤ ∑ j, min (M j).card I.card := by
  rw [dbl_count]
  exact sum_le_sum fun j _ => le_min (card_le_card inter_subset_right) (card_le_card inter_subset_left)

lemma sum_columnSum_eq_sum_card [Fintype κ] (M : ρ → Finset κ) : ∑ i, colS M i = ∑ j, (M j).card := by
  rw [dbl_count]; simp

lemma move_one (M : ρ → Finset κ) {i k : κ} (h : colS M k < colS M i) : ∃ M' : ρ → Finset κ,
    (∀ j, (M' j).card = (M j).card) ∧
    ∀ a, colS M' a + (if a = i then 1 else 0) = colS M a + (if a = k then 1 else 0) := by
  classical
  obtain ⟨j, hi, hk⟩ : ∃ j, i ∈ M j ∧ k ∉ M j := by
    by_contra hn
    push Not at hn
    exact absurd (card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, hn j (mem_filter.1 hj).2⟩) (not_le.2 h)
  have ne : i ≠ k := fun e => hk (e ▸ hi)
  refine ⟨Function.update M j (insert k ((M j).erase i)), fun j' => ?_, fun a => ?_⟩
  · by_cases e : j' = j
    · subst e
      rw [Function.update_self, card_insert_of_notMem (fun m => hk (mem_of_mem_erase m)), card_erase_add_one hi]
    · rw [Function.update_of_ne e]
  · rw [col_sum, col_sum, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun j => if a ∈ M j then 1 else 0) (mem_univ j),
      Function.update_self, sum_congr rfl fun j' hj' => by rw [Function.update_of_ne (ne_of_mem_erase hj')]]
    by_cases e1 : a = i
    · subst e1; simp [hi, ne]; omega
    · by_cases e2 : a = k
      · subst e2; simp [hk, e1]; omega
      · simp [e1, e2]
end

lemma gr_anti {ρ : Type} [Fintype ρ] {s : ℕ} (l : ρ → ℕ) (b : Fin s → ℕ) (an : Antitone b) (e : ∑ i, b i = ∑ j, l j)
    (h : ∀ I : Finset (Fin s), ∑ i ∈ I, b i ≤ ∑ j, min (l j) I.card) :
    ∃ M : ρ → Finset (Fin s), (∀ j, (M j).card = l j) ∧ ∀ i, colS M i = b i := by
  classical
  let pre : ℕ → Finset (Fin s) := fun t => univ.filter fun i => i.val < t
  have cp : ∀ t, (pre t).card = min s t := fun t => Fin.card_filter_val_lt
  have ls : ∀ j, l j ≤ s := by
    have h1 := h univ
    rw [e, card_fin] at h1
    have h2 := (sum_eq_sum_iff_of_le (s := univ) (f := fun j => min (l j) s) (g := l) fun j _ => min_le_left _ _).1
      (le_antisymm (sum_le_sum fun j _ => min_le_left _ _) h1)
    intro j
    have := h2 j (mem_univ _)
    omega
  obtain ⟨M, ⟨m1, m2⟩, mx⟩ := Set.exists_max_image
    {M : ρ → Finset (Fin s) | (∀ j, (M j).card = l j) ∧ ∀ t, ∑ i ∈ pre t, b i ≤ ∑ i ∈ pre t, colS M i}
    (fun M => ∑ i : Fin s, i.val * colS M i) (Set.toFinite _) ⟨fun j => pre (l j), fun j => by
      have := ls j
      rw [cp]; omega, fun t => (h _).trans (le_of_eq (by
        rw [dbl_count]
        refine sum_congr rfl fun j _ => ?_
        have : pre t ∩ pre (l j) = pre (min t (l j)) := by ext; simp [pre]
        have := ls j
        simp only [*]
        omega))⟩
  refine ⟨M, m1, ?_⟩
  have tot : ∑ i, b i = ∑ i, colS M i := by rw [sum_columnSum_eq_sum_card, e]; exact sum_congr rfl fun j _ => (m1 j).symm
  by_cases hb : ∀ k, b k ≤ colS M k
  · exact fun i => ((sum_eq_sum_iff_of_le fun k _ => hb k).1 tot i (mem_univ _)).symm
  exfalso
  push Not at hb
  obtain ⟨k, hk, mn⟩ := exists_min_image (univ.filter fun k => colS M k < b k) id
    (hb.imp fun k hk => mem_filter.2 ⟨mem_univ _, hk⟩)
  replace hk := (mem_filter.1 hk).2
  have lo : ∀ a, a < k → b a ≤ colS M a := fun a ha => not_lt.1 fun q =>
    absurd (mn a (mem_filter.2 ⟨mem_univ _, q⟩)) (not_le.2 ha)
  obtain ⟨i, ik, hi⟩ : ∃ i, i < k ∧ b i < colS M i := by
    by_contra hn
    push Not at hn
    refine absurd (m2 (k + 1)) (not_le.2 (sum_lt_sum (fun a ha => ?_) ⟨k, by simp [pre], hk⟩))
    have : a ≤ k := by have := (mem_filter.1 ha).2; exact Fin.le_def.2 (by omega)
    rcases this.lt_or_eq with q | rfl
    exacts [hn a q, hk.le]
  have ik' : i.val < k.val := ik
  obtain ⟨M', n1, n2⟩ := move_one M (hk.trans_le ((an ik.le).trans hi.le))
  have key := mx M' ⟨fun j => (n1 j).trans (m1 j), fun t => ?_⟩
  · have := sum_congr rfl fun a (_ : a ∈ univ) => congrArg (a.val * ·) (n2 a)
    simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this
    omega
  · have := sum_congr rfl fun a (_ : a ∈ pre t) => n2 a
    simp only [sum_add_distrib, sum_ite_eq'] at this
    have m := m2 t
    have mi : i ∈ pre t ↔ i.val < t := by simp [pre]
    have mk : k ∈ pre t ↔ k.val < t := by simp [pre]
    by_cases c1 : i.val < t
    · by_cases c2 : k.val < t
      · rw [if_pos (mi.2 c1), if_pos (mk.2 c2)] at this; omega
      · rw [if_pos (mi.2 c1), if_neg (mt mk.1 c2)] at this
        have : ∑ a ∈ pre t, b a < ∑ a ∈ pre t, colS M a := sum_lt_sum (fun a ha => lo a (by
          have := (mem_filter.1 ha).2
          exact Fin.lt_def.2 (by omega))) ⟨i, mi.2 c1, hi⟩
        omega
    · rw [if_neg (mt mi.1 c1)] at this; omega

theorem gale_ryser {ρ : Type} [Fintype ρ] {s : ℕ} (l : ρ → ℕ) (b : Fin s → ℕ) (e : ∑ i, b i = ∑ j, l j)
    (h : ∀ I : Finset (Fin s), ∑ i ∈ I, b i ≤ ∑ j, min (l j) I.card) :
    ∃ M : ρ → Finset (Fin s), (∀ j, (M j).card = l j) ∧ ∀ i, colS M i = b i := by
  let f : Fin s → ℕᵒᵈ := b
  let p := Tuple.sort f
  obtain ⟨M, m1, m2⟩ := gr_anti l (fun i => b (p i)) (fun x y q => Tuple.monotone_sort f q)
    ((Equiv.sum_comp p b).trans e) fun I => by
      have := h (I.map p.toEmbedding)
      rwa [sum_map, card_map] at this
  refine ⟨fun j => (M j).map p.toEmbedding, fun j => (card_map _).trans (m1 j), fun i => ?_⟩
  have := m2 (p.symm i)
  simp only [Equiv.apply_symm_apply] at this
  rw [← this]
  simp only [colS, mem_map_equiv]

end AutomorphyLifting.Y.GaleRyserZeroOneMatrices
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.Y.GaleRyserZeroOneMatrices
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open AutomorphyLifting.X.HarrisStepWeightArithmetic (sz_card blocks_ex)
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

def Ineq {r s : ℕ} (l : Fin r → ℕ) (b : Fin s → ℕ) : Prop :=
  ∀ I : Finset (Fin s), ∑ i ∈ I, b i ≤ ∑ j, min (l j) I.card

lemma fixes_iwahori_of_parahoricFixed {π : Cusp K (Fin n)} {P : Ideal Zb} {s : ℕ} {b : Fin s → ℕ} (h : HasParahoricFixedVector π P b) (hP : P.IsMaximal) :
    Fixes (π.loc (pt K P hP).v) (AutomorphicRepresentationsGL.Iw _ n) :=
  let ⟨_, β, _, _, f⟩ := h
  kb.fixes_mono (kb.iwahori_le_parahoric₃ _ β) f

lemma ineq_of (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) {π : Cusp K (Fin n)} {P : Ideal Zb} {s r : ℕ} {b : Fin s → ℕ}
    (h : HasParahoricFixedVector π P b) (hP : P.IsMaximal) {l : Fin r → ℕ} (sg : AutomorphicTensorProduct.HasUnlinkedSegmentLengths (π.loc (pt K P hP).v) l) :
    ∑ j, l j = n ∧ Ineq l b := by
  have fI := fixes_iwahori_of_parahoricFixed h hP
  obtain ⟨_, ⟨r', blk, mo, su⟩, hr, hsz, f⟩ := h
  simp only at hr
  subst hr
  set β : SymplecticTransfer.Blocks n := ⟨r', blk, mo, su⟩ with hβ
  obtain ⟨M, m1, m2⟩ := (AutomorphicTensorProduct.iwahori_segment_product_holds K _ n r _ l β hn (hG K n π _ hn).1 sg fI).1 f
  have m3 : ∀ i, colS M i = b i := fun i => by
    rw [← hsz i, ← m2 i]; simp only [colS]
  refine ⟨?_, fun I => ?_⟩
  · have := sum_columnSum_eq_sum_card M
    rw [Finset.sum_congr rfl fun j _ => m1 j, Finset.sum_congr rfl fun i _ => (m3 i).trans
      ((hsz i).symm.trans (sz_card β i))] at this
    rw [← this]
    exact AutomorphicComparison.sum_card β
  · have := sum_columnSum_le_sum_min M I
    rwa [Finset.sum_congr rfl fun i _ => m3 i, Finset.sum_congr rfl fun j _ => congrArg (min · I.card) (m1 j)] at this

lemma of_ineq (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) {π : Cusp K (Fin n)} {P : Ideal Zb} {s r : ℕ} {b : Fin s → ℕ}
    (hP : P.IsMaximal) (fI : Fixes (π.loc (pt K P hP).v) (AutomorphicRepresentationsGL.Iw _ n)) {l : Fin r → ℕ}
    (sg : AutomorphicTensorProduct.HasUnlinkedSegmentLengths (π.loc (pt K P hP).v) l) (pos : ∀ j, 0 < b j) (sb : ∑ j, b j = n) (sl : ∑ j, l j = n)
    (q : Ineq l b) : HasParahoricFixedVector π P b := by
  obtain ⟨⟨r', blk, mo, su⟩, hr, hs⟩ := blocks_ex (n := n) b pos sb
  simp only at hr
  subst hr
  obtain ⟨M, m1, m2⟩ := gale_ryser l b (sb.trans sl.symm) q
  refine ⟨hP, ⟨r', blk, mo, su⟩, rfl, hs, (AutomorphicTensorProduct.iwahori_segment_product_holds K _ n r _ l _ hn (hG K n π _ hn).1 sg fI).2 ⟨M, m1, fun i => ?_⟩⟩
  rw [hs i, ← m2 i]; simp only [colS]

theorem parDom' (hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.Y.ParDom := by
  intro n K _ π P s s' b b' hn _ h pos sb dom
  have hP : P.IsMaximal := h.1
  obtain ⟨gv, wv, -⟩ := hG K n π (pt K P hP).v hn
  obtain ⟨r, l, sg⟩ := AutomorphicTensorProduct.exists_segments_of_generic hn gv wv
  obtain ⟨sl, q⟩ := ineq_of hG hn h hP sg
  refine of_ineq hG hn hP (fixes_iwahori_of_parahoricFixed h hP) sg pos sb sl fun I => ?_
  obtain ⟨J, c, le⟩ := dom I
  exact le.trans ((q J).trans (Finset.sum_le_sum fun j _ => min_le_min_left _ c))

section
variable {x y : WeilDeligneTheory.Pt} {E : x.K ≃+* y.K} {c : ℕ} {z : Fin c → ℂ} {T : Multiset (Cl x)} {U : Multiset (Cl y)}

lemma pull_nu (te : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso E) (t : ℂ) : pull E.symm.toRingHom (ch (nu x t)) = ch (nu y t) := by
  rw [BaseChangeAndInduction.pull_character_class, BaseChangeAndInduction.nu_pull te.symm]

lemma unr_copy (te : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso E) (hc : 0 < c) (e : T.map (pull E.symm.toRingHom) = ∑ j, U.map (tw (nu y (z j))))
    (hT : BaseChangeAndInduction.UnrS T) : BaseChangeAndInduction.UnrS U := fun a ha => by
  set j0 : Fin c := ⟨0, hc⟩
  have m0 : tw (nu y (z j0)) a ∈ ∑ j, U.map (tw (nu y (z j))) :=
    Multiset.mem_sum.2 ⟨j0, Finset.mem_univ _, Multiset.mem_map_of_mem (tw (nu y (z j0))) ha⟩
  rw [← e] at m0
  obtain ⟨b, hb, ex⟩ := Multiset.mem_map.1 m0
  obtain ⟨t, rfl⟩ := hT b hb
  refine ⟨-z j0 + t, ?_⟩
  calc a = tw (nu y (-z j0)) (tw (nu y (z j0)) a) := by
        rw [AutomorphicTensorProduct.tw_nu_nu]; simp [BaseChangeAndInduction.nu_zero, BaseChangeAndInduction.tw_one]
    _ = _ := by rw [← ex, pull_nu te, BaseChangeAndInduction.twist_charClass, BaseChangeAndInduction.nu_add]

lemma str_copy (te : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso E) (hz : ∀ j u, ‖(nu y (z j) u : ℂ)‖ = 1)
    (e : T.map (pull E.symm.toRingHom) = ∑ j, U.map (tw (nu y (z j)))) {M : Multiset (Cl y × ℕ)} (sm : AutomorphicTensorProduct.Sm M)
    (hS : U = M.bind AutomorphicTensorProduct.str) (hU : ∀ p ∈ M, ∃ t, p.1 = ch (nu y t)) :
    ∃ M' : Multiset (Cl x × ℕ), AutomorphicTensorProduct.Sm M' ∧ T = M'.bind AutomorphicTensorProduct.str ∧ M'.map Prod.snd = ∑ _j : Fin c, M.map Prod.snd := by
  choose! zf hzf using hU
  have tz : ∀ j, ∀ p ∈ M, tw (nu _ (z j)) p.1 = ch (nu _ (z j + zf p)) := fun j p hp =>
    (congrArg _ (hzf p hp)).trans (by rw [BaseChangeAndInduction.twist_charClass, BaseChangeAndInduction.nu_add])
  refine ⟨∑ j, M.map fun p => (ch (nu x (z j + zf p)), p.2), fun p m => ?_, ?_, ?_⟩
  · obtain ⟨j, -, m⟩ := Multiset.mem_sum.1 m
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨cu, t, ex, lt⟩ := sm q hq
    have ex' : AutomorphicTensorProduct.Ex (tw (nu _ (z j)) q.1) t := fun u => by
      rw [BaseChangeAndInduction.cc_tw (BaseChangeAndInduction.nu_cont _) cu.pos, BaseChangeAndInduction.rank_class_twist (BaseChangeAndInduction.nu_cont _), ← ex u]
      simp [hz]
    rw [tz j q hq] at ex'
    refine ⟨BaseChangeAndInduction.cuspidal_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter _), _, kb2.exponent_normPowerChar _, ?_⟩
    rw [AutomorphicTensorProduct.TensorLocalData.re_eq_of_hasCentralExponent_character ex']; exact lt
  · refine Multiset.map_injective (BaseChangeAndInduction.pull_inj E.symm) ?_
    rw [e, hS, da.multiset_bind_finset_sum₄, da.multiset_map_finset_sum₂₃]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Multiset.map_bind, Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr fun p hp => ?_
    rw [← AutomorphicTensorProduct.str_tw, tz j p hp, AutomorphicTensorProduct.str, AutomorphicTensorProduct.str, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    rw [Function.comp, BaseChangeAndInduction.tw_pull, BaseChangeAndInduction.nu_pull te.symm, pull_nu te]
  · rw [da.multiset_map_finset_sum₂₃]
    exact Finset.sum_congr rfl fun j _ => Multiset.map_map _ _ _
end

theorem seg_copies (S : da.Sp) {c : ℕ} (hn : 0 < n) (hc : 0 < c) {A : Cusp K' (Fin n)} {B : Cusp K (Fin (n * c))}
    (uA : A.Unitary) {v : AutomorphicTensorProduct.Pl K} {w : AutomorphicTensorProduct.Pl K'} {E : (ptV K v).K ≃+* (ptV K' w).K} (te : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso E) {z : Fin c → ℂ}
    (hz : ∀ j u, ‖(nu (ptV K' w) (z j) u : ℂ)‖ = 1)
    (e : (supp (localComponentClass B v)).map (pull E.symm.toRingHom) = ∑ j, (supp (localComponentClass A w)).map (tw (nu _ (z j))))
    (fB : Fixes (B.loc v) (AutomorphicRepresentationsGL.Iw v _)) : Fixes (A.loc w) (AutomorphicRepresentationsGL.Iw w n) ∧
      ∃ (r r' : ℕ) (k : Fin r → ℕ) (k' : Fin r' → ℕ) (ε : Fin r' ≃ Fin c × Fin r), AutomorphicTensorProduct.HasUnlinkedSegmentLengths (A.loc w) k ∧
        AutomorphicTensorProduct.HasUnlinkedSegmentLengths (B.loc v) k' ∧ ∀ j, k' j = k (ε j).2 := by
  have hB := Nat.mul_pos hn hc
  obtain ⟨gA, -, -, -, -, -, -, -, -, -, -, iA, -⟩ := S.glob K' n A w hn
  obtain ⟨gB, -, G, dB, pB, -, -, -, -, -, -, iB, -⟩ := S.glob K _ B v hB
  have hU : BaseChangeAndInduction.UnrS (supp (localComponentClass A w)) := unr_copy te hc e (iB.2 fB)
  refine ⟨iA.1 hU, ?_⟩
  obtain ⟨M, s, sm⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global S.glob S.exp K' (cf A hn) w uA
  have hS : supp (localComponentClass A w) = M.bind AutomorphicTensorProduct.str := s.supp
  obtain ⟨M', sm', hS', eM⟩ := str_copy te hz e sm hS fun p hp => kb2.eq_ch_nu_of_unrS_bind_str hS hU hp
  have s' := (AutomorphicTensorProduct.genericClassSegments_holds _ _ _ G (hB.trans_eq dB.symm) pB).2.2.1 M' sm' hS'
  obtain ⟨r, k, l, e1⟩ := da.segL_of gA s
  obtain ⟨r', k', l', e2⟩ := da.segL_of gB s'
  obtain ⟨ε, hε⟩ := da.ex_equiv (f := k') (g := fun p : Fin c × Fin r => k p.2) (by
    rw [← e2, eM, ← Finset.univ_product_univ, Finset.product_val]
    refine Eq.trans ?_ (Multiset.map_bind (Finset.univ : Finset (Fin c)).val
      (fun j => (Finset.univ : Finset (Fin r)).val.map (Prod.mk j)) fun p => k p.2).symm
    simp only [Multiset.map_map, Function.comp_def]
    exact Finset.sum_congr rfl fun _ _ => e1)
  exact ⟨r, r', _, _, ε, l, l', fun j => by rw [hε]⟩

lemma sum_copies {c r r' : ℕ} {k : Fin r → ℕ} {k' : Fin r' → ℕ} (ε : Fin r' ≃ Fin c × Fin r)
    (h : ∀ j, k' j = k (ε j).2) (f : ℕ → ℕ) : ∑ j, f (k' j) = c * ∑ j, f (k j) := by
  rw [Finset.sum_congr rfl fun j _ => congrArg f (h j), Equiv.sum_comp ε fun p => f (k p.2), Fintype.sum_prod_type]
  simp

end AutomorphyLifting.Y.GaleRyserZeroOneMatrices
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.da AutomorphyLifting.Y.GaleRyserZeroOneMatrices
open PolarisedDeformation.hv (kj)

set_option linter.unusedVariables false in
theorem parDom_of (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) : AutomorphyLifting.Y.ParDom := parDom' hG

set_option linter.unusedVariables false in
theorem unP_of (I : PolarisedDeformation.IsobaricInputs) (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) : AutomorphyLifting.Y.UnP := by
  intro l n c e' _ L M _ _ σ ι w θ W χ B Ψ ρ har fil hn ee uB uΨ att attΨ rep P hP sp s β pos sb par
  have S : da.Sp := I.sp
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  have ez : hf n + 2 * (e' : ℤ) = hf (n * c) := by simp only [hf]; omega
  have hc := har.pos
  have hnc : 0 < n * c := Nat.mul_pos hn hc
  have h := har.le
  have t : FieldTower₃ L M := har.twr
  have N := IsobaricFrobeniusEigenvalues.normal_of_harrisFields har
  have h1 := fun j => (har.mem j).1
  have uκ := κ.unitary_iff.1 fil.conjSelfDual₂.1
  have uκ' : ∀ j, BaseChangeAndInduction.UH (kj κ σ j) := fun j x => uκ _
  obtain ⟨C, uC, bC⟩ := da.exists_weakBaseChange_of_fieldTower S t h _ (kb3.unitary_singleton_of_unitary hnc uB)
  have fT : AutomorphicRepresentationsGL.HasFr M ι (gen (tn ρ W)) (IsobaricFrobeniusEigenvalues.tI C (hf n + 2 * e')) := by
    have := IsobaricFrobeniusEigenvalues.hasFr_of_weakBaseChange h (AutomorphicRepresentationsGL.isRep_genericFibre att.1) (IsobaricFrobeniusEigenvalues.hasFr_of_isAttachedHalfExponent hnc att) bC
    rwa [← ez] at this
  have eC : C = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) {cf Ψ hn} := IsobaricFrobeniusEigenvalues.dec (e := hf n) (e' := e') S N h1 har.rep
    fil.ind h (hu.isRep_mono (Gal_anti h) rep) (hu.isRep_mono (Gal_anti h) fil.rep) uκ fil.att
    (kb3.unitary_singleton_of_unitary hn uΨ) uC (IsobaricFrobeniusEigenvalues.hasFr_of_isAttachedHalfExponent hn attΨ) fT
  obtain ⟨e, te, g⟩ := support_baseChange_tower_of_split S t h P hP sp
  have un : ∀ j, ∃ z, lch (kj κ σ j) (pt M P hP).v = nu _ z := fun j => by
    have hQ := WeilDeligneTheory.smul_max hP (σ j)⁻¹
    obtain ⟨_, -, -, -, q⟩ := isobaricConj_local_support S _ (below_restrictAut_smul_place N (inv_mem (h1 j)) P hP hQ)
    have := (q {cf κ.cusp one_pos}).2 (fun π m => Multiset.mem_singleton.1 m ▸ (fil.out _ hQ (by simp)).1.2) _
      (Multiset.mem_singleton_self _)
    rw [show (cf ((cf κ.cusp one_pos).f.cj _) _).f = κ.cusp.cj _ from rfl, LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp] at this
    exact (sph_tw this this).2
  choose z hz using un
  have e1 := g _ _ (kb3.unitary_singleton_of_unitary hnc uB) uC bC
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅, eC, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_finset_sum] at e1
  obtain ⟨fI, r, r', k, k', ε, sA, sB, hk⟩ := seg_copies S hn hc uΨ te (z := z)
    (fun j u => by rw [← hz]; exact BaseChangeAndInduction.norm_localCharacter_eq_one (uκ' j) _ _)
    (e1.symm.trans (Finset.sum_congr rfl fun j _ => by rw [← hz]; exact support_isobaric_singleton_twist hn Ψ _ _)) (fixes_iwahori_of_parahoricFixed par hP)
  obtain ⟨sl, q⟩ := ineq_of S.glob hnc par hP sB
  have s1 : ∑ j, k' j = c * ∑ j, k j := sum_copies ε hk id
  refine of_ineq S.glob hn hP fI sA pos sb (Nat.eq_of_mul_eq_mul_left hc (by rw [← s1, sl, mul_comm])) fun J => ?_
  have := q J
  rw [sum_copies ε hk (min · J.card), ← Finset.mul_sum] at this
  exact Nat.le_of_mul_le_mul_left this hc

end AutomorphyLifting.Y
end
end
