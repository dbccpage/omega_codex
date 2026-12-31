import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.PrimeExchange

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes} {V : Type*} [Plots I V]

theorem Internal.exists_is_primes {J : I → Type} {s : I.Seq J → PrimeSet I} {F : I.Seq J → I.P → I.K} (hs : Internal s)
    (h : Internal fun z : I.Seq J × I.P => F z.1 z.2) :
    ∃ r : ∀ i, J i → ℕ → ℝ, ∀ j : I.Seq J, ∀ p ∈ s j, I.IsTameRepresentative (fun i => r i (j i) (p.out i)) (F j p) := by
  let a (z : I.Seq fun i => J i × ℕ) : I.Seq J := fun i => (z i).1
  let k (z : I.Seq fun i => J i × ℕ) (i) := if (z i).2 ∈ (s (a z)).set i then (z i).2 else sInf ((s (a z)).set i : Set ℕ)
  have mem (z i) : k z i ∈ (s (a z)).set i := by
    unfold k
    split_ifs with h
    exacts [h, Nat.sInf_mem (s := ((s (a z)).set i : Set ℕ)) ((s _).nonempty i)]
  let q (z) : I.P := .of (k z) (.of_forall fun i => (s _).prime i _ (mem z i)) ((s _).tame _ (mem z))
  have ha : Internal a := (indexed_id.map fun _ => Prod.fst).internal
  have hq : Internal q := ((hs.comp ha).indexedSet.map₂ indexed_id fun _ t z => if z.2 ∈ t then z.2 else sInf (t : Set ℕ)).internalP
    fun _ => P.out_of ..
  obtain ⟨r, hr⟩ := (h.comp₂ ha hq).isPlot
  refine ⟨fun i j n => r i (j, n), fun j p hp => ?_⟩
  have e : q (fun i => (j i, p.out i)) = p := P.eq_iff_out.2 <| ((P.out_of ..).and hp).mono fun i h => h.1.trans (ite_eq_left h.2)
  exact (congrArg (fun p' => I.IsTameRepresentative _ (F j p')) e).mp (hr fun i => (j i, p.out i))

theorem Internal.primeMean {s : V → PrimeSet I} {F : V → I.P → I.K} (hs : Internal s) (h : Internal fun z : V × I.P => F z.1 z.2) :
    Internal fun x => (s x).family.mean (F x) := .of_seq fun p hp => by
  obtain ⟨r, hr⟩ := (hs.comp hp).exists_is_primes (F := fun j => F (p j)) (h.comp₂ (hp.comp internal_id.fst) internal_id.snd)
  exact ((hs.comp hp).indexedSet.map₂ indexed_id fun i t j => (∑ k ∈ t, r i j k) / t.card).internal_of_is fun j =>
    (s (p j)).is_mean (r := fun i => r i (j i)) (hr j)

@[fun_prop] theorem Internal.primes {D : V → Div I X} (h : Internal D) : Internal fun x => (D x).s := ⟨h.plot⟩

namespace Div
variable {T : Theory I X} {D : V → Div I X} {w ξ u : V → I.K}

@[fun_prop] theorem internal_piece (h : Internal D) (hw : Exact w) (hξ : Exact ξ) (hu : Exact u) :
    Internal fun x => T.piece (D x).B (w x) (ξ x) (u x) := h.primes.piece_dvd hw hξ hu

@[fun_prop] theorem internal_corank (h : Internal D) (hw : Exact w) (hξ : Exact ξ) (hu : Exact u) :
    Internal fun x => T.corank (D x).B (w x) (ξ x) (u x) :=
  (hw.internal.β.gap (internal_piece h hw hξ hu)).congr fun _ => T.gap_piece ..

theorem internal_h1_dvd {θ} (h : Internal D) (hw : Internal w) (hu : Internal u) :
    Internal fun x => T.h1 (.dvd (D x).s (D x).good θ) (w x) (u x) := by
  simp only [Pretheory.h1, Pretheory.degree, Marking.dvd_width, box_zero, T.gain_dvd _ _ _ le_rfl]
  exact ((h.primes.h0_dvd hw hu).sub (h.primes.primeMean (by fun_prop)).neg).sub (by fun_prop)

@[fun_prop] theorem internal_h1 (h : Internal D) (hw : Internal w) (hu : Internal u) : Internal fun x => T.h1 (D x).B (w x) (u x) :=
  internal_h1_dvd h hw hu

theorem eq_of_internal {f : Div I X → I.K} (h : Internal f) {D D' : Div I X} (e : ∀ᶠ i in I.𝒰, D.s.set i = D'.s.set i) : f D = f D' := by
  classical
  obtain ⟨k, -⟩ := e.exists
  obtain ⟨g, hg⟩ := h.plot (p := fun j : I.Seq fun _ => Prop => if j k then D else D')
    ⟨fun i _ => D'.s.set i, fun j => e.mono fun i e => by dsimp only; split_ifs; exacts [e, rfl]⟩
  simpa using (hg fun _ => True).unique (hg fun i => I.U k < I.U i) ((I.tendsto.eventually_gt_atTop (I.U k)).mono fun i e => by simp only [e])

end Div

open Finset in
theorem exists_exchange {W : Finset ℕ} {x : ℕ} (pos : 0 < x) (le : x ≤ #W) (r r' : Finset ℕ → ℕ → ℝ) :
    ∃ s ∈ W.powersetCard x, ∃ s' ∈ W.powersetCard x, ∃ p ∈ s, #(s \ s') ≤ 1 ∧
      (∑ s ∈ W.powersetCard x, (∑ p ∈ s, r s p) / #s) / #(W.powersetCard x) -
        (∑ s ∈ W.powersetCard x, (∑ p ∈ W, r' s p) / #W) / #(W.powersetCard x) ≤ r s p - r' s' p := by
  let Ω := (W.powersetCard x).sigma fun s => s ×ˢ W
  let σ (t : (_ : Finset ℕ) × ℕ × ℕ) : (_ : Finset ℕ) × ℕ × ℕ := ⟨t.1.map (Equiv.swap t.2.1 t.2.2).toEmbedding, t.2.swap⟩
  have inv (t) : σ (σ t) = t := Sigma.ext (by ext; simp [σ, Equiv.swap_comm]) HEq.rfl
  have mem (t) (h : t ∈ Ω) : σ t ∈ Ω := by
    simp only [Ω, σ, mem_sigma, mem_powersetCard, mem_product, card_map, subset_iff, mem_map_equiv, Equiv.symm_swap,
      Prod.fst_swap, Prod.snd_swap] at h ⊢
    grind
  have ne := powersetCard_nonempty.2 le
  have W₀ := pos.trans_le le
  have S₀ := ne.card_pos
  have sum (f : Finset ℕ → ℕ → ℝ) : ∑ s ∈ W.powersetCard x, f s #s = ∑ s ∈ W.powersetCard x, f s x :=
    sum_congr rfl fun s h => by rw [(mem_powersetCard.1 h).2]
  have e : ∑ t ∈ Ω, r' (σ t).1 t.2.1 = ∑ t ∈ Ω, r' t.1 t.2.2 := sum_nbij' σ σ mem mem (fun t _ => inv t) (fun t _ => inv t) fun _ _ => rfl
  generalize hc : (∑ s ∈ W.powersetCard x, (∑ p ∈ s, r s p) / #s) / #(W.powersetCard x) - _ = c
  obtain ⟨t, ht, h⟩ := exists_le_of_sum_le (s := Ω) (f := fun _ => c) (g := fun t => r t.1 t.2.1 - r' (σ t).1 t.2.1)
    (sigma_nonempty.2 <| ne.imp fun s h => ⟨h, (card_pos.1 ((mem_powersetCard.1 h).2 ▸ pos)).product (card_pos.1 W₀)⟩) <| by
      rw [sum_sub_distrib, e, ← hc, sum fun s n => (∑ p ∈ s, r s p) / n]
      simp only [Ω, sum_sigma, sum_product]
      simp only [sum_const, nsmul_eq_mul]
      rw [sum fun _ n => n * _, sum fun s n => n * ∑ p ∈ W, r' s p]
      simp only [← mul_sum, ← sum_div, sum_const, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
  refine ⟨_, (mem_sigma.1 ht).1, _, (mem_sigma.1 (mem t ht)).1, _, (mem_product.1 (mem_sigma.1 ht).2).1,
    card_le_one_iff_subset_singleton.2 ⟨t.2.1, fun k hk => ?_⟩, h⟩
  have := (mem_product.1 (mem_sigma.1 ht).2).1
  simp only [σ, Finset.mem_sdiff, mem_map_equiv, Equiv.symm_swap] at hk
  grind

structure Sampling (I : Index) (X : Primes) where
  W : Div I X
  x : I → ℕ
  pos (i) : 0 < x i
  le (i) : x i ≤ (W.s.set i).card

namespace Sampling
variable (S : Sampling I X) {D D' : Div I X}

abbrev sets (i : I) := (S.W.s.set i).powersetCard (S.x i)

def family : Family (Div I X) where
  J i := S.sets i
  nonempty i := (Finset.powersetCard_nonempty.2 (S.le i)).to_subtype
  val j :=
    have h (i) := Finset.mem_powersetCard.1 (j i).2
    ⟨⟨fun i => (j i).1, fun i => Finset.card_pos.1 ((S.pos i).trans_eq (h i).2.symm), fun i _ k => S.W.s.prime i _ ((h i).1 k),
      fun _ k => S.W.s.tame _ fun i => (h i).1 (k i)⟩, fun p k => S.W.good p (Eventually.mono k fun i k => (h i).1 k)⟩
  plot := ⟨fun _ j => j.1, fun _ => .of_forall fun _ => rfl⟩

def logCard : I.K := I.st fun i => Real.log (S.x i)

variable {S}

theorem mem_sets (h : D ∈ S.family) (i) : D.s.set i ∈ S.sets i := let ⟨j, e⟩ := h; e ▸ (j i).2
theorem card_eq (h : D ∈ S.family) (i) : (D.s.set i).card = S.x i := (Finset.mem_powersetCard.1 (mem_sets h i)).2
theorem logCard_eq (h : D ∈ S.family) : D.s.logCard = S.logCard := by simp only [PrimeSet.logCard, logCard, card_eq h]

theorem subset (h : D ∈ S.family) (p) (k : p ∈ D.s) : p ∈ S.W.s :=
  Eventually.mono k fun i k => (Finset.mem_powersetCard.1 (mem_sets h i)).1 k

theorem below (h : D ∈ S.family) {m} (hm : S.W.Below m) : D.Below m := fun p k => hm p (subset h p k)

variable (S)

theorem is_mean {f : Div I X → I.K} (r : I → Finset ℕ → ℝ) (h : ∀ D ∈ S.family, I.IsTameRepresentative (fun i => r i (D.s.set i)) (f D)) :
    I.IsTameRepresentative (fun i => (∑ s ∈ S.sets i, r i s) / (S.sets i).card) (S.family.mean f) :=
  (S.family.is_mean (r := fun i j => r i j.1) fun j => h _ ⟨j, rfl⟩).congr <| .of_forall fun i =>
    congrArg₂ (· / ·) (Finset.sum_coe_sort _ (r i)) (congrArg _ (Fintype.card_coe _))

theorem mean_le_mean {F F' : Div I X → I.P → I.K} (h : ∀ D ∈ S.family, ∀ D' ∈ S.family, D.Near D' → ∀ p ∈ D.s, F D p ≤ F' D' p)
    (hF : (Internal fun z : Div I X × I.P => F z.1 z.2) := by fun_prop) (hF' : (Internal fun z : Div I X × I.P => F' z.1 z.2) := by fun_prop) :
    (S.family.mean fun D => D.s.family.mean (F D)) ≤ S.family.mean fun D => S.W.s.family.mean (F' D) := by
  have lift {F : Div I X → I.P → I.K} (hF : Internal fun z : Div I X × I.P => F z.1 z.2) :
      ∃ r : I → Finset ℕ → ℕ → ℝ, ∀ D ∈ S.family, ∀ p ∈ S.W.s, I.IsTameRepresentative (fun i => r i (D.s.set i) (p.out i)) (F D p) := by
    obtain ⟨r, hr⟩ := (internal_const S.W.s).exists_is_primes (F := fun j => F (S.family.val j))
      (hF.comp₂ (S.family.plot.internal.comp internal_id.fst) internal_id.snd)
    refine ⟨fun i s => if h : s ∈ S.sets i then r i ⟨s, h⟩ else 0, ?_⟩
    rintro _ ⟨j, rfl⟩ p hp
    exact (hr j p hp).congr <| .of_forall fun i => by dsimp only; rw [dite_eq_left (mem_sets ⟨j, rfl⟩ i)]; rfl
  obtain ⟨r, hr⟩ := lift hF
  obtain ⟨r', hr'⟩ := lift hF'
  choose s hs s' hs' p hp near le using fun i => exists_exchange (S.pos i) (S.le i) (r i) (r' i)
  obtain ⟨D, hD, rfl⟩ : ∃ D ∈ S.family, D.s.set = s := ⟨_, ⟨fun i => ⟨s i, hs i⟩, rfl⟩, rfl⟩
  obtain ⟨D', hD', rfl⟩ : ∃ D ∈ S.family, D.s.set = s' := ⟨_, ⟨fun i => ⟨s' i, hs' i⟩, rfl⟩, rfl⟩
  obtain ⟨q, e⟩ : ∃ q : I.P, ∀ᶠ i in I.𝒰, q.out i = p i := ⟨_, P.out_of (.of_forall fun i => D.s.prime i _ (hp i)) (D.s.tame _ hp)⟩
  have hq : q ∈ D.s := e.mono fun i e => e ▸ hp i
  have a := S.is_mean (fun i s => (∑ p ∈ s, r i s p) / s.card) fun D hD =>
    D.s.is_mean (r := fun i => r i (D.s.set i)) fun p k => hr D hD p (subset hD p k)
  have b := S.is_mean (fun i s => (∑ p ∈ S.W.s.set i, r' i s p) / (S.W.s.set i).card) fun D hD =>
    S.W.s.is_mean (r := fun i => r' i (D.s.set i)) (hr' D hD)
  have c := (a.sub b).le ((hr D hD q (subset hD q hq)).sub (hr' D' hD' q (subset hD q hq))) (e.mono fun i e => e ▸ le i)
  linarith [h D hD D' hD' (.of_forall fun i => ⟨(card_eq hD i).trans (card_eq hD' i).symm, near i⟩) q hq]

theorem mean_le {f : I.P → I.K} (hf : Internal f := by fun_prop) : S.W.s.family.mean f ≤ S.family.mean fun D => D.s.family.mean f := by
  have := S.mean_le_mean (F := fun _ p => -f p) (F' := fun _ p => -f p) fun _ _ _ _ _ _ _ => le_rfl
  simp only [Family.mean_neg _ hf, Family.mean_const] at this
  rwa [Family.mean_neg _ (internal_id.primes.primeMean (by fun_prop)), neg_le_neg_iff] at this

theorem mean_corank_le (T : Theory I X) {χ : Div I X → I.K} {m w w' u u' g e : I.K} (hm : S.W.Below m) (hw : m ≤ w) (hw' : w ≤ w')
    (pos : 0 < g) (many : (4 / g).log ≤ S.logCard) (hu : 0 ≤ u) (lt : u + g < u') (he : 0 ≤ e) (nonneg : ∀ D, 0 ≤ χ D)
    (near : ∀ D ∈ S.family, ∀ D' ∈ S.family, D.Near D' → χ D ≤ χ D' + e) (ξ : I.K) (hχ : Internal χ := by fun_prop) :
    u * (S.family.mean fun D => χ D * T.corank D.B w' 0 u') ≤
      (S.family.mean fun D => χ D * T.reward S.W.s 1 w (ξ - S.logCard) (T.piece D.B w ξ u)) + e * m := by
  have key := S.mean_le_mean (F := fun D p => χ D * (T.marking₂ p none (ξ - S.logCard)).coker w (p.pow 1) (T.hat (T.piece D.B w ξ (u + g))))
    (F' := fun D p => χ D * (T.marking₂ p none (ξ - S.logCard)).coker w (p.pow 1) (T.hat (T.piece D.B w ξ u)) + e * m)
    fun D hD D' hD' k p hp => by
      have := k.symm.piece_le T (below hD' (hm.mono hw)) (below hD (hm.mono hw)) pos (logCard_eq hD' ▸ many) (le_refl (u + g)) ξ
      refine (mul_le_mul_of_nonneg_left (Rank.coker_anti _ _ _ (T.hat_mono this)) (nonneg D)).trans
        ((mul_le_mul_of_nonneg_right (near D hD D' hD' k) (Rank.coker_nonneg ..)).trans ?_)
      rw [add_mul]
      gcongr _ + _ * ?_
      exact (Rank.coker_le_size _ _ _ (p.pow_ne_zero 1)).trans (by simpa [p.size_pow] using below hD hm p hp)
  rw [← Family.mean_const_mul _ _, ← S.family.mean_const (e * m), ← Family.mean_add _]
  refine le_trans (S.family.mean_mono (fun D hD => ?_) (hg := internal_id.primes.primeMean (by fun_prop)))
    (key.trans (S.family.mean_congr fun D _ => ?_).le)
  · have b := below hD (hm.mono hw)
    rw [Family.mean_const_mul _ _, mul_left_comm, ← logCard_eq hD]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (T.reward_anti _ b (T.piece_le_β ..)
      (T.piece_mono D.B ξ hw' (left_lt_add_div_two.2 lt)))) (nonneg D)
    linarith [T.h1_eq_reward (b.mono hw') ξ ((u + g + u') / 2), T.h1_nonneg D.B w' ((u + g + u') / 2),
      T.height_nonneg D.B w' ξ ((u + g + u') / 2), mul_le_mul (show u ≤ (u + g + u') / 2 by linarith)
        (T.corank_anti D.B w' ξ 0 (add_div_two_lt_right.2 lt)) (T.corank_nonneg ..) (by linarith)]
  · rw [Family.mean_add _, Family.mean_const_mul _ _, Family.mean_const]
    rfl

end Sampling
end FiniteCoverTheory.DivisibilityMarkings
