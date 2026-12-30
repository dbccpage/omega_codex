import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.Basic

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes}

def PrimeSet.mix (s s' : PrimeSet I) (t : I → Finset ℕ) (ne : ∀ i, (t i).Nonempty) (sub : ∀ i, t i ⊆ s.set i ∪ s'.set i) :
    PrimeSet I where
  set := t
  nonempty := ne
  prime i p h := (Finset.mem_union.1 (sub i h)).elim (s.prime i p) (s'.prime i p)
  tame p h := by
    have key (s : PrimeSet I) (h : ∀ᶠ i in I.𝒰, p i ∈ s.set i) : I.Tame fun i => Real.log (p i) :=
      (s.tame (fun i => if p i ∈ s.set i then p i else (s.nonempty i).choose) fun i => by
        split_ifs with k
        exacts [k, (s.nonempty i).choose_spec]).mono (h.mono fun i k => by simp [k])
    exact (Ultrafilter.eventually_or.1 (.of_forall fun i => Finset.mem_union.1 (sub i (h i)))).elim (key s) (key s')

namespace Div
variable {D D' : Div I X}

def Near (D D' : Div I X) : Prop := ∀ᶠ i in I.𝒰, (D.s.set i).card = (D'.s.set i).card ∧ (D.s.set i \ D'.s.set i).card ≤ 1

theorem Near.symm (h : D.Near D') : D'.Near D := h.mono fun _ k => ⟨k.1.symm, Finset.card_sdiff_comm k.1 ▸ k.2⟩

theorem Near.logCard_eq (h : D.Near D') : D.s.logCard = D'.s.logCard :=
  D.s.is_logCard.unique D'.s.is_logCard (h.mono fun _ k => by rw [k.1])

theorem exists_near {m} {p : I.P} (large : ∀ p ∈ D.s, p.log.Large) (hm : D.Below m) (hp : p ∈ D.s) :
    ∃ D', D.Near D' ∧ p ∉ D'.s ∧ D'.Below m := by
  obtain ⟨k, prime, good⟩ := (Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually X.eventually_good |>.exists
  have out : ∀ᶠ i in I.𝒰, (P.const I k prime).out i = k := P.out_of ..
  have new : ∀ᶠ i in I.𝒰, k ∉ D.s.set i := Ultrafilter.eventually_not.2 fun h => by
    have := (large (.const I k prime) ((h.and out).mono fun _ e => e.2.symm ▸ e.1)).real_le (Real.log k + 1)
    rw [P.log_const, real_le] at this
    linarith
  let s := D.s.mix ⟨fun _ => {k}, by simp, by simpa using fun _ => prime, fun p h => (I.tame_const (Real.log k)).mono (by simp_all)⟩
    (fun i => insert k ((D.s.set i).erase (p.out i))) (by simp) (by grind)
  have mem {q} (h : q ∈ s) : q = .const I k prime ∨ q ∈ D.s := by
    rw [P.eq_iff_out, PrimeSet.mem_def, ← Ultrafilter.eventually_or]
    exact (out.and h).mono fun i e => (Finset.mem_insert.1 e.2).imp (·.trans e.1.symm) Finset.mem_of_mem_erase
  refine ⟨⟨s, fun q h => (mem h).elim (· ▸ P.has_const.2 (good prime)) (D.good q)⟩, (new.and hp).mono fun i h => ⟨?_, ?_⟩,
    fun h => ?_, fun q h => (mem h).elim (fun e => ?_) (hm q)⟩
  · exact (Finset.card_erase_add_one h.2).symm.trans (Finset.card_insert_of_notMem (by simp [h.1])).symm
  · exact (Finset.card_le_card (t := {p.out i}) (by simp only [s, PrimeSet.mix]; grind)).trans (by simp)
  · obtain ⟨i, a, b, c⟩ := (new.and (Eventually.and hp h)).exists
    simp only [s, PrimeSet.mix] at c
    grind
  · rw [e, P.log_const]
    exact ((large p hp).real_le _).trans (hm p hp)

theorem Near.mean_le (h : D.Near D') {c g : I.K} (pos : 0 < g) (many : (4 / g).log ≤ D.s.logCard) (f : I.P → I.K) (h₀ : ∀ p, 0 ≤ f p)
    (h₁ : ∀ p ∈ D.s, f p ≤ c) (hf : Internal f := by fun_prop) : D.s.family.mean f ≤ D'.s.family.mean f + g / 2 * c := by
  have hc : 0 ≤ c := let ⟨p, k⟩ := D.s.exists_mem; (h₀ p).trans (h₁ p k)
  obtain ⟨r, hr⟩ := (D.s.mix D'.s _ (fun i => (D.s.nonempty i).inl) fun _ => le_rfl).exists_is hf
  let t (i k) := min (max (r i k) 0) (c.out i)
  have a := D.s.is_mean (f := f) (r := t) fun p k => by
    simpa [h₀ p, h₁ p k] using ((hr p (Eventually.mono k fun _ => Finset.mem_union_left _)).max I.is_zero).min c.is_out
  have b := D'.s.is_mean (f := f) (r := fun i k => max (r i k) 0) fun p k => by
    simpa [h₀ p] using (hr p (Eventually.mono k fun _ => Finset.mem_union_right _)).max I.is_zero
  have big := (g / 2).is_out.log (by positivity) |>.neg.eventually_lt D.s.is_logCard <| by
    rw [← K.log_inv, inv_div]
    exact (K.log_lt_log (by positivity) (by gcongr; norm_num)).trans_le many
  refine a.le (b.add ((g / 2).is_out.mul c.is_out)) ?_
  filter_upwards [h, big, K.out_nonneg hc, K.out_pos (half_pos pos)] with i ⟨e, one⟩ big hc hg
  have card : (0 : ℝ) < (D.s.set i).card := by simpa using D.s.nonempty i
  rw [← Real.log_inv, Real.log_lt_log_iff (by positivity) card, inv_lt_iff_one_lt_mul₀ hg] at big
  have s₁ : ∑ k ∈ D.s.set i ∩ D'.s.set i, t i k ≤ ∑ k ∈ D'.s.set i, max (r i k) 0 :=
    (Finset.sum_le_sum fun _ _ => min_le_left ..).trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by simp))
  have s₂ : ∑ k ∈ D.s.set i \ D'.s.set i, t i k ≤ 1 • c.out i :=
    (Finset.sum_le_card_nsmul _ _ _ fun _ _ => min_le_right ..).trans (nsmul_le_nsmul_left hc one)
  rw [← e, div_add' _ _ _ card.ne', div_le_div_iff_of_pos_right card, ← Finset.sum_inter_add_sum_sdiff _ (D'.s.set i)]
  rw [one_nsmul] at s₂
  nlinarith

theorem Near.piece_le (h : D.Near D') (T : Theory I X) {w g u u' : I.K} (hw : D.Below w) (hw' : D'.Below w) (pos : 0 < g)
    (many : (4 / g).log ≤ D.s.logCard) (le : u + g ≤ u') (ξ) : T.piece D.B w ξ u ≤ T.piece D'.B w ξ u' := by
  obtain ⟨H₁, H₂, h₁, h₂, a⟩ := T.degree_split D.B.maps_id (T.ht_piece D.B w ξ u) (T.ht_piece D'.B w ξ u')
  have hY := T.piece_le_β D w ξ u
  have hZ := T.piece_le_β D' w ξ u'
  simp only [Noise.pull_id, Noise.map_id, K.log_one, add_zero, one_mul, Pretheory.height] at h₁ h₂ a
  generalize T.piece D.B w ξ u = Y at *
  generalize T.piece D'.B w ξ u' = Z at *
  have b := T.le_h0 D.B (t := w) u (by simpa using inf_le_left.trans hY) h₁
  have c := T.le_h0 D'.B (t := w) u' (by simp [hY, hZ]) h₂
  let f (p : I.P) := (T.marking₂ p none (ξ - D.s.logCard)).coker w (p.pow 1) (T.hat Z) -
    (T.marking₂ p none (ξ - D.s.logCard)).coker w (p.pow 1) (T.hat (Y ⊔ Z))
  have e (E : Div I X) (hw : E.Below w) (e : D.s.logCard = E.s.logCard) : E.s.family.mean f = T.gain E.B ξ Z - T.gain E.B ξ (Y ⊔ Z) := by
    rw [T.gain_eq_reward _ _ zero_le_one (by simpa) hZ, T.gain_eq_reward _ _ zero_le_one (by simpa) (sup_le hY hZ), ← e,
      sub_sub_sub_cancel_right]
    exact E.s.family.mean_sub
  have d := h.symm.mean_le (c := T.rk.gap Y Z) pos (h.logCard_eq ▸ many) f
    (fun p => sub_nonneg.2 (Rank.coker_anti _ _ _ (T.hat_mono le_sup_right))) fun p _ => sub_le_iff_le_add'.2 <|
      (Rank.coker_le_add ..).trans (add_le_add le_rfl ((T.gap_hat_le ..).trans (by simp [Rank.gap])))
  rw [e D hw rfl, e D' hw' h.logCard_eq] at d
  have : (u' - u - g / 2) * T.rk.gap Y Z ≤ 0 := by
    unfold Rank.gap at *
    linear_combination a + b + c + d - u * T.rk.dim_sup_add_inf Y Z
  exact T.le_iff_gap.2 (nonpos_of_mul_nonpos_right this (by linarith))

theorem Near.h1_le (h : D.Near D') (T : Theory I X) {m w g : I.K} (hm : D.Below m) (hm' : D'.Below m) (hw : m ≤ w) (pos : 0 < g)
    (many : (4 / g).log ≤ D.s.logCard) (u) : T.h1 D.B w u ≤ T.h1 D'.B w u + g * m := by
  have a := T.reward_le_h1 D'.good u zero_le_one (by simpa [Below] using hm'.mono hw) (T.piece_le_β D w 0 u) (T.ht_piece ..)
  have b := h.mean_le (c := m) pos many (fun p => (T.marking₂ p none (0 - D.s.logCard)).coker w (p.pow 1) (T.hat (T.piece D.B w 0 u)))
    (fun _ => Rank.coker_nonneg ..) fun p k => (Rank.coker_le_size _ _ _ (by simp)).trans (by simpa [P.size_pow] using hm p k)
  rw [← h.logCard_eq, T.gap_piece, Pretheory.reward] at a
  rw [T.h1_eq_reward (hm.mono hw) 0, Pretheory.reward]
  linarith [mul_pos pos hm.pos]

end Div
end FiniteCoverTheory.DivisibilityMarkings
