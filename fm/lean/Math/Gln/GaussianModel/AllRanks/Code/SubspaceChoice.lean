import Gln.GaussianModel.AllRanks.Code.RespectingSubspaces
import Gln.GaussianModel.Ramanujan.Pigeonhole.HallSubspaces
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace Grand.Code
open GaussianFoundations GaussianFoundations.Laurent RamanujanBound RamanujanBound.Pigeon Lin.Sub Finset Function
open scoped BigOperators

variable {L : Lin} [Tensor L] {c I J A : Type} [Fintype c] [Fintype I] [Nonempty I] [Fintype J] [Fintype A] [DecidableEq A] {U S₀ : Set Site} {e : ℕ}

structure Scales (L : Lin) [Tensor L] (U : Set Site) (c : Type) [Fintype c] (e : ℕ) where
  m : ℕ
  scale : ℕ → Scale L U c
  big : Fintype.card c ≤ 2 ^ (e * 2 ^ m)
  few : ∀ l < m, ∀ v, (scale l).cluster v < 2 ^ (e * 2 ^ l)

def Scales.Smooth (s : Scales L U c e) (P : L.Sub c) : Prop := ∀ l < s.m, exc (spread (s.scale l).u P) P ≤ Fintype.card c / 8 ^ l

def gapOf (P : L.Sub c) (w : c → ℝ) : ℝ := (𝔼 v, w v) * rk P - (obs w).meanOn P

def Gaps (e : ℝ) (P : I → L.Sub c) : Prop := ∀ w : c → ℝ, ∑ v, |w v - 𝔼 v, w v| ≤ e * 𝔼 k, gapOf (P k) w

theorem meanOn_obs_le_mul_rk_add_sum (w : c → ℝ) (X : L.Sub c) (m : ℝ) : (obs w).meanOn X ≤ m * rk X + ∑ v, |w v - m| := by
  obtain ⟨G⟩ : Nonempty (Grading L c) := inferInstance
  grw [← Flag.pair_ind, Flag.pair_comm, G.pair_obs_le_sum_level, ← G.grades.rk_eq X, mul_sum, ← sum_add_distrib]
  gcongr with v; simp only [Grading.level, Flag.map_ind, Flag.mean_ind]
  nlinarith [le_abs_self (w v - m), abs_nonneg (w v - m), rk_nonneg (G.piece v X), rk_le_one (G.piece v X)]

variable [Complete L] [Nonempty c] {K : ℝ} {n b : ℕ} {H : HardFlag L K n} {T V : Set Site} {S : H.σ → Set Site}

structure Good (V : Set Site) (S : H.σ → Set Site) (P : J → H.σ → L.Sub c) (i : H.σ) (z : GaussianFoundations.Flag (L.Sub (Big c H))) (ω : Big c H → ℝ) (ε : ℝ) :
    Prop where
  mean : ∑ p, ω p = z.mean
  upper (X : H.σ → L.Sub c) : (∀ j, On (S j ∪ Vᶜ) (X j)) → z.meanOn (inSlot H i X) ≤ ∑ p, rk (X (H.π p.2 i)) / Fintype.card c * ω p + ε
  lower (l) : ∑ p, rk (P l (H.π p.2 i)) / Fintype.card c * ω p ≤ z.meanOn (inSlot H i (P l)) + ε

theorem Layout.exists_good (h : Layout H T V S) {y z : GaussianFoundations.Flag (L.Sub (Big c H))} (oy : y.In (On T ·)) (s : y.In (Splits Prod.fst))
    (oz : z.In (On V ·)) (mean : z.mean = y.mean) {P : J → H.σ → L.Sub c} {l₁ : I → J} (oP : ∀ l j, On (S j) (P l j))
    (gap : ∀ j, Gaps e fun k => P (l₁ k) j) {E : ℝ}
    (near : z.d2 y * √(Fintype.card (Big c H) * Fintype.card H.σ) ≤ E) (low : ∀ (G : Grading L _) l (Λ : Finset H.σ),
      ∑ i ∈ Λ, (∑ p, rk (P l (H.π p.2 i)) / Fintype.card c * G.level y p - z.meanOn (inSlot H i (P l))) ≤ E) (f : H.α → ℝ) :
    ∃ (ω : _) (ε : H.σ → ℝ), y.pair (obs fun p => f p.2) = ∑ p : Big c H, f p.2 * ω p ∧ ∑ i, ε i ≤ (2 * e + 1 + Fintype.card J) * E ∧
      ∀ i, 0 ≤ ε i ∧ ∀ ε' ≥ ε i, Good V S P i z ω ε' := by
  obtain ⟨G, pair, up⟩ := h.exists_levels oy s f
  have eq (i) (X : H.σ → L.Sub c) : ∑ p, rk (X (H.π p.2 i)) / Fintype.card c * G.level y p = ∑ j, (𝔼 v, weight (G.level y) i j v) * rk (X j) := by
    rw [← sum_weight _ i fun j _ => rk (X j) / Fintype.card c]; congr! 1; rw [← sum_mul, Fintype.expect_eq_sum_div_card]; ring
  have bias : ∑ i, ∑ j, ∑ v, |weight (G.level y) i j v - 𝔼 v, weight (G.level y) i j v| ≤ e * (2 * E) := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => gap j _).trans ?_
    simp only [← mul_sum, ← expect_sum_comm]; gcongr; refine expect_le univ_nonempty fun k _ => ?_
    have := low G (l₁ k) univ
    simp only [gapOf, sum_sub_distrib, eq] at this ⊢
    linarith [up z (fun _ => P (l₁ k)) oz mean fun _ j => On.inl (oP _ j)]
  let X₀ : {X : H.σ → L.Sub c // ∀ j, On (S j ∪ Vᶜ) (X j)} := ⟨fun _ => ⊥, by simp⟩
  have := Nonempty.intro X₀
  obtain ⟨ε, sum, le⟩ := exists_shares (B := e * (2 * E) + E) (Ω := type_of% X₀)
    (fun i X => z.meanOn (inSlot H i X.1) - ∑ p, rk (X.1 (H.π p.2 i)) / Fintype.card c * G.level y p) fun X => by
      have := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) =>
        meanOn_obs_le_mul_rk_add_sum (weight (G.level y) i j) ((X i).1 j) (𝔼 v, weight (G.level y) i j v)
      simp only [sum_sub_distrib, sum_add_distrib, eq] at this ⊢
      linarith [up z (X · |>.1) oz mean (X · |>.2)]
  let d (l i) := max 0 (∑ p, rk (P l (H.π p.2 i)) / Fintype.card c * G.level y p - z.meanOn (inSlot H i (P l)))
  have small (l) : ∑ i, d l i ≤ E := by simp only [d, max_def]; rw [← sum_filter]; exact low ..
  refine ⟨G.level y, fun i => ε i + ∑ l, d l i, pair, ?_, fun i => ?_⟩
  · grw [sum_add_distrib, sum_comm, small, sum]; simp; linarith
  have a : 0 ≤ ε i := by simpa [X₀] using le i X₀
  have b : 0 ≤ ∑ l, d l i := sum_nonneg fun _ _ => le_max_left ..
  refine ⟨add_nonneg a b, fun ε' l => ⟨(G.sum_level y).trans mean.symm, fun X o => by linarith [le i ⟨X, o⟩], fun l => ?_⟩⟩
  linarith [(le_max_right ..).trans (single_le_sum (f := (d · i)) (fun _ _ => le_max_left ..) (mem_univ l))]

omit [Fintype A] [DecidableEq A] in
theorem phase_clusters (k0 : 0 < K) {l : ℕ} {f : c → ℕ} (h : ∀ v, f v < 2 ^ (e * 2 ^ l)) :
    phase (fun p i => f (cell H i p)) (rep (H.σ → c) H.ν) ≤ 4 * (e * 2 ^ l) * (K / √n) := by
  have k := H.phase_reading_le_sqrt (k := e * 2 ^ l) (β := Fin (2 ^ (e * 2 ^ l))) (by simp) fun (v : H.σ → c) j => ⟨_, h (v j)⟩
  refine (phase_mono (by simp [funext_iff]) _).trans (k.trans ?_)
  have : √(e * 2 ^ l : ℕ) ≤ e * 2 ^ l := Real.sqrt_le_iff.2 ⟨by positivity, mod_cast Nat.le_self_pow two_ne_zero _⟩
  grw [Real.sqrt_div (Nat.cast_nonneg _), this]; exact le_of_eq (by ring)

theorem Layout.exists_slot (h : Layout H T V S) (two : ∀ x : L.M, x + x = 0 → x = 0) (cU : U.Countable) (dU : Disjoint U V) (s : Scales L U c e)
    (k0 : 0 < K) (b0 : 0 < b) (bn : 4 * b ≤ n) (big : 2 ^ b ≤ Fintype.card A) (near : phase (swap (cell H)) (rep (H.σ → c) H.ν) ≤ 1 / (16 * K))
    {P Q : A → J → H.σ → L.Sub c} (compl : ∀ a l j, IsCompl (P a l j) (Q a l j)) (oP : ∀ a l j, On (S j) (P a l j)) (oQ : ∀ a l j, On (S j) (Q a l j))
    (few : Fintype.card J ≤ e) (smooth : ∀ a l j, s.Smooth (P a l j)) {l₁ : I → J} (gap : ∀ a j, Gaps e fun k => P a (l₁ k) j) :
    ∃ (pt : H.σ → A) (i : H.σ) (z : GaussianFoundations.Flag _) (ω : Bool → Big c H → ℝ) (ε : ℝ), z.In (Splits (cell H i)) ∧
      ε < 300000 * e ^ 3 * K ^ 3 / √b * ∑ a, |∑ p with pt (H.π p.2 i) = a, (ω true p - ω false p)| ∧
      ∀ s, Good V S (fun l j => P (pt j) l j) i z (ω s) ε := by
  obtain ⟨F, calm, sp, loss⟩ := exists_gentle (cell (c := c) H) two cU s.scale s.m
  set ν := rep (H.σ → c) H.ν
  have oν : ν.In (On T ·) := fun t => (On T).right (h.lies t)
  have close : normalisedDist ν (F ν) ≤ 1 / (8 * K) := by
    have := normalisedDist_le_normalisedDist (calm.d2_le ν (nearestSplitFlag (swap (cell H)) ν))
    rw [calm.fix (nearestSplitFlag_mem (On.closed _) (fun t => On.compl (oν t) (dU.mono_right h.flag)) _) (splits_nearestSplitFlag _ _), normalisedDist_comm] at this
    grw [normalisedDist_triangle, this, ← phase, near]; exact le_of_eq (by ring)
  obtain ⟨pt, f, small, wide⟩ := H.exists_block k0 close b0 bn big
  obtain ⟨z, m, oz, mean, m0, dz, sm, split⟩ := h.exists_split two (fun l j => compl (pt j) l j) (fun _ _ => oP ..) fun _ _ => oQ ..
  have n0 : 0 < n := by omega
  have e1 : (1 : ℝ) ≤ e := mod_cast (Fintype.card_pos_iff.2 (.map l₁ ‹_›)).trans_le few
  obtain ⟨δ, δ0, eδ⟩ : ∃ δ > 0, K / √n = δ := ⟨_, by positivity, rfl⟩
  rw [mul_div_assoc, eδ] at dz sm
  grw [few] at dz sm
  have N0 := Fintype.card_pos (α := Big c H)
  have NN := Real.mul_self_sqrt (Fintype.card (Big c H)).cast_nonneg
  obtain ⟨Λ, Λ0, eΛ⟩ : ∃ Λ ≥ (0 : ℝ), Fintype.card (Big c H) * √(Fintype.card H.σ) * (e ^ 2 * δ) = Λ := ⟨_, by positivity, rfl⟩
  grw [le_self_pow₀ e1 two_ne_zero] at dz
  have dΛ : z.d2 ν * √(Fintype.card (Big c H) * Fintype.card H.σ) ≤ 4 * Λ := by
    grw [Flag.d2_comm, dz, Real.sqrt_mul (Nat.cast_nonneg _), ← eΛ]; linear_combination 4 * e ^ 2 * δ * √(Fintype.card H.σ) * NN
  have ph (l) {f : c → ℕ} (k : ∀ v, f v < 2 ^ (e * 2 ^ l)) : phase (fun p i => f (cell H i p)) z ≤ 2 ^ l * (8 * e ^ 2 * δ) := by
    have : normalisedDist z ν ≤ 4 * e ^ 2 * δ * 1 := by rw [normalisedDist_comm, normalisedDist, Nat.card_eq_fintype_card, div_le_iff₀ (by positivity)]; linarith
    have p := phase_clusters (H := H) k0 k
    grw [eδ, le_self_pow₀ e1 two_ne_zero] at p; grw [one_le_pow₀ (n := l) (one_le_two (α := ℝ))] at this
    grw [phase_le (splits_nearestSplitFlag _ ν), normalisedDist_triangle _ ν, ← phase]; linarith
  choose ω ε pair sum good using h.exists_good (E := 2056 * Λ) (P := fun l j => P (pt j) l j) (calm.lies (dU.mono_right h.flag) oν)
    (calm.splits fun _ => splits_right _) (calm.lies dU oz) (by rw [calm.mean, calm.mean, mean]) (fun _ _ => oP ..) (fun _ => gap _ _)
    (by grw [calm.d2_le, dΛ]; linarith) fun G l I => by
      have cut (z : GaussianFoundations.Flag (L.Sub _)) (X : H.σ → L.Sub c) :
          ∑ i, z.meanOn (inSlot H i fun j => if i ∈ I then X j else ⊥) = ∑ i ∈ I, z.meanOn (inSlot H i X) :=
        (sum_subset_zero_on_sdiff (subset_univ I) (by simp +contextual) (by simp +contextual)).symm
      have a := loss z (fun i => inSlot H i fun j => if i ∈ I then P (pt j) l j else ⊥) _ _ (fun t => On.compl (oz t) dU)
        (fun i => inSlot_mem _ fun j => by split; exacts [On.compl (oP ..) (dU.mono_right (h.tags j)), Class.bot _]) (fun _ _ => splits_inSlot)
        (fun k lt i => rankExcess_along_cell_le_card_div _ fun j => by split; exacts [smooth _ _ _ k lt, by simp; positivity])
        ((phase_mono (by simp [funext_iff, Fin.val_inj, swap]) _).trans (ph s.m fun v => (Fintype.equivFin c v).2.trans_le s.big)) fun k lt => ph k (s.few k lt)
      have b := h.sum_le_rep (X := fun i j => if i ∈ I then Q (pt j) l j else ⊥) oz mean fun i j => by split; exacts [On.inl (oQ ..), Class.bot _]
      classical
      grw [dΛ, calm.pair_le ν (fun _ => axes_mem ..) fun _ => by rw [observable_apply, axes_eq_diag]; exact splits_diag _ _, G.pair_obs_le_sum_level] at b
      have r (i j) : rk (if i ∈ I then Q (pt j) l j else ⊥) / Fintype.card c = if i ∈ I then 1 - rk (P (pt j) l j) / Fintype.card c else 0 := by
        split <;> simp [eq_sub_iff_add_eq', ← add_div, Maass.rk_add_of_isCompl (compl ..)]
      simp only [r, sum_ite_mem, univ_inter, sum_mul] at b; rw [sum_comm] at b
      have c' := sum_le_sum fun i (_ : i ∈ I) => split l i
      simp only [cut, sub_mul, one_mul, sum_sub_distrib, G.sum_level, calm.mean, sum_add_distrib, ← mul_sum, mean, Nat.card_eq_fintype_card] at a b c' ⊢
      have : √(Fintype.card (Big c H)) * ∑ i ∈ I, m i ≤ 4 * Λ := by
        grw [sum_le_univ_sum_of_nonneg m0, sm, ← eΛ]; linear_combination 4 * e ^ 2 * δ * √(Fintype.card H.σ) * NN
      linarith only [a, b, c', this, eΛ, mul_nonneg (eΛ ▸ Λ0) (show (0 : ℝ) ≤ (3 / 8) ^ s.m * 2 ^ s.m by positivity)]
  let g (s : Bool) (a : H.α) := cond s (-∑ i, f i (pt (H.π a i))) (∑ i, f i (pt (H.π a i)))
  set Δ := fun i => ∑ a, |∑ p with pt (H.π p.2 i) = a, (ω (g true) p - ω (g false) p)|
  have lower : b / (2 * K * √n) * Fintype.card (Big c H) ≤ 8 * K * √b / √(Fintype.card H.σ) * ∑ i, Δ i := by
    rw [wid, Nat.card_eq_fintype_card, le_div_iff₀ (by positivity)] at wide
    refine (wide.trans_eq (b := -((F ν).pair (obs fun p => g false p.2) + (F ν).pair (obs fun p => g true p.2)))
      (c := ∑ p, (∑ i, f i (pt (H.π p.2 i))) * (ω (g true) p - ω (g false) p)) (by rw [pair, pair]; simp [g, mul_sub, ← sub_eq_add_neg])).trans ?_
    simp only [sum_mul]; rw [sum_comm, mul_sum]; gcongr with i
    rw [← sum_fiberwise univ fun p : Big c H => pt (H.π p.2 i), mul_sum]; gcongr with a
    rw [sum_congr rfl fun p m => by rw [(mem_filter.1 m).2], ← mul_sum]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact small ..)
  have r0 : 0 < Fintype.card H.σ := Nat.pos_of_ne_zero fun h => (lower.trans_eq (by simp [h])).not_gt (show 0 < _ by positivity)
  obtain ⟨i, -, lt⟩ : ∃ i ∈ univ, ε (g true) i + ε (g false) i < 300000 * e ^ 3 * K ^ 3 / √b * Δ i := by
    apply exists_lt_of_sum_lt; simp only [sum_add_distrib, ← mul_sum]
    have : (2 * e + 1 + Fintype.card J : ℝ) ≤ 4 * e := by grw [few]; linarith
    grw [sum, sum, this, ← (div_le_iff₀' (by positivity)).2 lower, ← eΛ, ← eδ]
    field_simp; simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith [show (0 : ℝ) < b by positivity]
  refine ⟨pt, i, F z, fun s => ω (g s), _, sp _ _, lt, fun s => (good _ i).2 _ ?_⟩
  cases s <;> linarith [(good (g true) i).1, (good (g false) i).1]

structure SlotData (S₀ : Set Site) (P : A → J → L.Sub c) (C : ℝ) where
  β : Type
  [fintype : Fintype β]
  pt : β → A
  S : Set Site
  countable : S.Countable
  disjoint : Disjoint S₀ S
  z : GaussianFoundations.Flag (L.Sub (c × β))
  w : Bool → β → ℝ
  ε : ℝ
  small : ε < C * ∑ a, |∑ b with pt b = a, (w true b - w false b)|
  splits : z.In (Splits Prod.fst)
  mean (s) : ∑ b, w s b * Fintype.card c = z.mean
  upper (s) (X : A → L.Sub c) : (∀ a, On Sᶜ (X a)) → z.meanOn (columns fun b => X (pt b)) ≤ ∑ b, w s b * rk (X (pt b)) + ε * Fintype.card c
  lower (s l) : ∑ b, w s b * rk (P (pt b) l) ≤ z.meanOn (columns fun b => P (pt b) l) + ε * Fintype.card c

attribute [instance] SlotData.fintype

variable [Products L]

omit [Complete L] [Nonempty c] in
theorem exists_turn {I : Type} [Countable I] (cS : S₀.Countable) (cV : V.Countable) (d : Disjoint S₀ V) (g : Laurent.Sym) {X : I → L.Sub c}
    (o : ∀ i, On S₀ (X i)) : ∃ θ : Op L, IsUnit θ ∧ On (g '' S₀ ∪ Vᶜ) θ.graph ∧ ∀ i, Galois.turn θ.graph (X i) = perm g (X i) := by
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ cS (cV.mono (Set.sdiff_subset (t := g '' S₀))) g 1 (d.mono_right Set.sdiff_subset)
    (by simpa using Set.disjoint_sdiff_right)
  obtain ⟨f, i⟩ := exists_injective_nat I
  obtain ⟨_, -, l, p, e⟩ := Products.out.swaps k _ (ι := fun _ => c) (Function.extend f X ⊥) (cV.mono Set.sdiff_subset) b fun _ => trivial
  obtain ⟨θ, u, rfl⟩ := Op.exists_unit p
  exact ⟨θ, u, Set.compl_sdiff ▸ l, fun j => by simpa [i.extend_apply, On.congr (o j) a] using e (f j)⟩

theorem slotData (hard : HardWith L K) (two : ∀ x : L.M, x + x = 0 → x = 0) (cU : U.Countable) (c0 : S₀.Countable) (dU : Disjoint U S₀) (s : Scales L U c e)
    (b0 : 0 < b) (big : 2 ^ b ≤ Fintype.card A) {P Q : A → J → L.Sub c} (compl : ∀ a l, IsCompl (P a l) (Q a l)) (oP : ∀ a l, On S₀ (P a l))
    (oQ : ∀ a l, On S₀ (Q a l)) (few : Fintype.card J ≤ e) (smooth : ∀ a l, s.Smooth (P a l)) {l₁ : I → J} (gap : ∀ a, Gaps e fun k => P a (l₁ k)) :
    Nonempty (SlotData S₀ P (300000 * e ^ 3 * K ^ 3 / √b)) := by
  have k0 : 0 < K := one_pos.trans_le hard.1
  obtain ⟨n, ⟨H⟩, bn, near⟩ := (hard.2.and_eventually ((Filter.eventually_ge_atTop (4 * b)).and
    (((tendsto_const_div_atTop_nhds_zero_nat (Nat.card c : ℝ)).sqrt.const_mul (4 * K)).eventually_le_const (u := 1 / (16 * K)) (by simpa)))).exists
  obtain ⟨H, T, unif, cT, dT, oν⟩ : ∃ (H : HardFlag L K n) (T : Set Site), H.IsUniform ∧ T.Countable ∧ Disjoint (U ∪ S₀) T ∧ ∀ t, On T (H.ν t) := by
    obtain ⟨T, cT, o⟩ := Maass.exists_on_of_stronglyMeasurable H.ν.antitone.stronglyMeasurable
    obtain ⟨g, d⟩ := Site.exists_disjoint cT (cU.union c0)
    exact ⟨_, _, (H.map (perm g)).isUniform_uniform, cT.image g, d, fun t => (On _).right (On.image (o t) g)⟩
  obtain ⟨g, cg, fresh⟩ := exists_copies H.σ cU c0 (c0.union cT) dU
  simp only [Set.disjoint_union_left, forall_and] at fresh dT
  obtain ⟨V, h, uV, dV⟩ : ∃ V, Layout H T V (g · '' S₀) ∧ Disjoint U V ∧ Disjoint S₀ V :=
    ⟨T ∪ ⋃ j, g j '' S₀, ⟨unif, oν, cT.union (Set.countable_iUnion fun _ => c0.image _), Set.subset_union_left,
      fun j => (Set.subset_iUnion (g · '' S₀) j).trans Set.subset_union_right, cg.pairwise, fresh.2⟩,
      dT.1.union_right (Set.disjoint_iUnion_right.2 cg.shared), dT.2.union_right (Set.disjoint_iUnion_right.2 fresh.1)⟩
  obtain ⟨pt, i, z, ω, ε, sp, small, good⟩ := h.exists_slot two cU uV s k0 b0 bn big ((HardFlag.phase_reading_le_sqrt _ Nat.lt_two_pow_self.le id).trans near)
    (P := fun a l j => perm (g j) (P a l)) (fun a l j => Maass.isCompl_hom (compl a l) (perm (g j)).toHom) (fun _ _ _ => On.image (oP ..) _)
    (fun _ _ _ => On.image (oQ ..) _) few (fun a l j k lt => by rw [← perm_spread (s.scale k).lies (cg.fix j), Emb.excess_hom_eq]; exact smooth a l k lt)
    (l₁ := l₁) fun a j w => (gap a w).trans_eq (by
      congr! 2; rw [gapOf, gapOf, Emb.rk_eq, ← (Flag.Map.isEmb_ofEmb (perm (L := L) (g j))).meanOn, ← RamanujanBound.extend, extend_observable]; rfl)
  choose θ unit oθ ex using fun j => exists_turn c0 h.countable dV (g j) fun p : A × J => oP p.1 p.2
  obtain ⟨β, _, ρ, tag, e1, e2, e3⟩ := exists_rest (c := c) H i
  let m : Flag.Map (L.Sub (Big c H)) (L.Sub (c × β)) := .ofRk (opPre (fun p => θ (H.π p.2 i)) ρ.symm) (fun _ _ l _ m => mem_opPre.2 (l (mem_opPre.1 m)))
    (by ext; simp) (rk_opPre (fun _ => unit _) ρ.symm.bijective)
  have emb : m.IsEmb := ⟨⟨rk_opPre (fun _ => unit _) ρ.symm.bijective⟩, fun _ _ => opPre_inf⟩
  have mean (X : A → L.Sub c) : (z.map m).meanOn (columns fun b => X (pt (tag b))) = z.meanOn (inSlot H i fun j => Galois.turn (θ j).graph (X (pt j))) := by
    rw [← emb.meanOn z, e3]; congr 1; ext; change _ ↔ _ ∈ opPre _ _ _; simp [e2, Op.apply_mem_turn (unit _)]
  have total (s) (f : H.σ → ℝ) : ∑ b, (𝔼 v, ω s (ρ (v, b))) * f (tag b) = ∑ p, f (H.π p.2 i) / Fintype.card c * ω s p := by
    rw [← ρ.sum_comp, Fintype.sum_prod_type_right]; simp only [e2, ← mul_sum, Fintype.expect_eq_sum_div_card]; congr! 1; ring
  have c1 : (0 : ℝ) < Fintype.card c := mod_cast Fintype.card_pos
  refine ⟨β, fun b => pt (tag b), V, h.countable, dV, z.map m, fun s b => 𝔼 v, ω s (ρ (v, b)), ε / Fintype.card c, ?_,
    fun t => ((sp t).mono fun p q k => by simpa [← e1] using k).opPre _, fun s => ?_, fun s X o => ?_, fun s l => ?_⟩
  · rw [div_lt_iff₀ c1, mul_assoc _ (∑ _, _), sum_mul]; convert small using 3 with a
    rw [← abs_of_pos c1, ← abs_mul, sum_sub_distrib, sum_sub_distrib, sub_mul]; congr 2 <;>
      simpa [sum_filter, sum_mul, ite_div] using total _ fun j => if pt j = a then Fintype.card c else 0
  · rw [total s fun _ => _, emb.mean, ← (good s).mean]; simp
  · rw [mean, total s fun j => rk (X (pt j)), div_mul_cancel₀ _ c1.ne']
    simpa only [Galois.rk_turn (Op.isPacking_graph.2 (unit _))] using (good s).upper (fun j => Galois.turn (θ j).graph (X (pt j)))
      fun j => (On _).pack ((On _).packAlong (oθ j)) ((On _).left (On.inr (o _)))
  · rw [mean (P · l), total s fun j => rk (P (pt j) l), div_mul_cancel₀ _ c1.ne']
    simpa only [Emb.rk_eq, fun j => ex j (pt j, l)] using (good s).lower l

end Grand.Code
