import Gln.GaussianModel.FiniteCovers.Entropy.Hash.LeftoverHashLemma

noncomputable section
namespace FiniteCoverTheory.Entropy
open Filter Real Topology

variable {Ω α β : Type} [Fintype Ω]

theorem eventually_hash {ℓ w : ℕ} (two : 1 < ℓ) (card : Fintype.card Ω = ℓ ^ w) (k : Ω → α) (k' : Ω → β) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∃ (m m' : ℕ) (h : (Fin s → Ω) → Fin m → Fin ℓ) (h' : (Fin s → Ω) → Fin m' → Fin ℓ),
      Uniform (fun x => (h x, h' x)) ∧ given h (fun x i => k (x i)) ≤ ε * s ∧ gap h' (fun x i => k' (x i)) ≤ ε * s ∧
        gap (fun x => (h x, h' x)) (fun x i => (k (x i), k' (x i))) ≤ ε * s := by
  have : NeZero ℓ := ⟨by omega⟩
  have : Nonempty Ω := Fintype.card_pos_iff.1 (card ▸ by positivity)
  have L : 0 < logb 2 ℓ := logb_pos one_lt_two (mod_cast two)
  have chain := ent_pair k k'
  have a : 0 ≤ given k k' := given_nonneg ..
  have b := ent_nonneg k'
  obtain ⟨δ, small, p, one⟩ : ∃ δ, 3 * √δ + δ * ent (fun x => (k x, k' x)) ≤ ε / 6 ∧ δ ∈ Set.Ioo 0 1 :=
    ((((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const (by positivity)).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT one_pos)).exists
  have t := sub_lt_self 1 p; have t0 := sub_pos.2 one
  filter_upwards [Hash.eventually_spread k t (δ := δ ^ 2 / 9) (by positivity), Hash.eventually_spread k' t (δ := δ ^ 2 / 9) (by positivity),
    Hash.eventually_spread (fun x => (k x, k' x)) t (δ := δ ^ 2 / 9) (by positivity), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop (12 * logb 2 ℓ)] with s sa sb sc s1 big
  have size {H : ℝ} (h : 0 ≤ H) : ∃ m : ℕ, m * logb 2 ℓ ≤ (1 - δ) * H * s ∧ (1 - δ) * H * s < (m + 1) * logb 2 ℓ :=
    ⟨_, (le_div_iff₀ L).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ L).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨m, ma, am⟩ := size a; obtain ⟨m', mb, bm⟩ := size b
  have bits m : logb 2 (Fintype.card (Fin m → Fin ℓ)) = m * logb 2 ℓ := by simp [logb_pow]
  have both : logb 2 (Fintype.card (Fin m → Fin ℓ) * Fintype.card (Fin m' → Fin ℓ)) = m * logb 2 ℓ + m' * logb 2 ℓ := by
    rw [logb_mul (by positivity) (by positivity), bits, bits]
  have da : 0 ≤ δ * given k k' * s := by positivity
  have db : 0 ≤ δ * ent k' * s := by positivity
  have zip (x y : Fin s → Ω) : ((fun i => (k (x i), k' (x i))) = fun i => (k (y i), k' (y i))) ↔
    (fun i => k (x i), fun i => k' (x i)) = (fun i => k (y i), fun i => k' (y i)) := by simp [funext_iff, forall_and]
  obtain ⟨f, f', u, e, e', v, rare⟩ := Hash.leftover (A := Fin m → Fin ℓ) (B := Fin m' → Fin ℓ) (by
      have : ent (fun x => (k x, k' x)) ≤ w * logb 2 ℓ := (ent_mono (k' := id) fun _ _ e => congrArg _ e).trans (by simp [ent_id, card, logb_pow])
      have : (m + m' : ℝ) ≤ w * s := le_of_mul_le_mul_right (by nlinarith) L
      simpa [card, pow_add, pow_mul] using pow_dvd_pow ℓ (show m + m' ≤ w * s from mod_cast this))
    (sa _ (by positivity) (by grw [bits, ma, given_le_ent])) (sb _ (by positivity) (by rwa [bits]))
    (by simpa only [Hash.Spread, zip] using sc _ (by positivity) (both.trans_le (by rw [chain]; linarith)))
  replace rare : pr (fun x => u x ≠ (f x, f' x)) ≤ δ := le_of_sq_le_sq (by linarith) p.le
  have fano {n α} {h f : (Fin s → Ω) → Fin n → Fin ℓ} {K : _ → α} (e : f.FactorsThrough K) (r : pr (fun x => h x ≠ f x) ≤ δ)
      (l : n * logb 2 ℓ ≤ (given k k' + ent k') * s) : given h K ≤ ε / 6 * s := by
    grw [given_mono (k' := h) (fun _ _ _ => id) e, condEntropy_le_of_prob_ne r, Nat.card_eq_fintype_card, bits, l, ← small, chain]; nlinarith [sqrt_nonneg δ]
  have i := fano (h := fun x => (u x).1) e (rare.trans' (prob_mono₇ fun _ => mt (congrArg Prod.fst))) (by nlinarith)
  have j := fano (h := fun x => (u x).2) e' (rare.trans' (prob_mono₇ fun _ => mt (congrArg Prod.snd))) (by nlinarith)
  have list {α : Type} (k : Ω → α) : ent (fun (x : Fin s → Ω) i => k (x i)) = s * ent k := (ent_pi fun _ => k).trans (by simp)
  have loss : δ * (given k k' + ent k') * s ≤ ε / 6 * s := by grw [← small, ← sqrt_nonneg, chain]; simp
  refine ⟨m, m', fun x => (u x).1, fun x => (u x).2, v, by linarith, ?_, ?_⟩
  · rw [gap, given_swap _ fun x => (u x).2, list, v.ent_eq Prod.snd, uniform_snd.ent_self, bits]; linarith
  · have := (given_congr (k := u) (k' := fun x => ((u x).1, (u x).2)) (by simp) zip).trans_le (given_pair_pair_le ..)
    rw [gap, given_swap _ fun x => ((u x).1, (u x).2), list fun x => (k x, k' x), v.ent_self, Fintype.card_prod, Nat.cast_mul, both, chain]; linarith

end FiniteCoverTheory.Entropy
