import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.DivisorReduction

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Graphs MeasureTheory Filter Function
open Set hiding pair_comm
open Nullstellensatz (IsShadow)
open scoped BigOperators ENNReal
variable {L : Lin} [World L] {I T C K : Type} [Fintype I] [Fintype T] [Fintype C] [DecidableEq C] [Fintype K]

def Carries (B : ℝ) (N : T → L.Sub Unit) (m : L.SubspaceFlag) : Prop := ∀ {β : Type} [Lattice β] [BoundedOrder β] [RankLattice β]
  (f : Flag.Map (L.Sub Unit) β) (y : GaussianFoundations.Flag β), y.mean = 0 → pair y (m.map f) = B * 𝔼 t, y.meanOn (f (N t))

variable [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {x : ℝ} (S : I → Spot P x) {N N' : I → L.Sub Unit} {A A' Y E R : L.SubspaceFlag}

def Spot.resp (s : Spot P x) (N : L.Sub Unit) (Y : L.SubspaceFlag) : ℝ := (s.red Y).meanOn (jet _ N)

def gain (N : I → L.Sub Unit) (Y : L.SubspaceFlag) : ℝ := ∑ i, (S i).μ * (S i).resp (N i) Y - Y.height.toReal

variable (P x) in
structure Good (Y : L.SubspaceFlag) : Prop where
  gen : Y.In (Gen P x)
  finite : Y.height ≠ ∞
  mean : Y.mean = 0

structure IsAvg (N : I → L.Sub Unit) (A : L.SubspaceFlag) : Prop extends Good P x A where
  le {Y : L.SubspaceFlag} : Good P x Y → gain S N Y ≤ pair A Y
  eq : gain S N A = ‖A‖ ^ 2

variable {S} (p : 0 ≤ x)
include p

theorem isAvg_of_isShadow (n : ∀ i, P.ConstW (N i)) (h : IsShadow (Bdl ·) (fun X => -ht X - ∑ i, excMod (S i).J X (N i)) E)
    (r : E.In fun X => P.Rat X ∧ P.IsSubspaceOfW X) (s : E.LawSupportedIn (Icc (-x) 0)) : IsAvg S N (E.shift (-E.mean)) := by
  have top : Gen P x ⊤ := Spot.gen_const p ⟨P.Const.top, (On _).top⟩
  obtain ⟨lo, hi⟩ := lawSupportedIn_Icc_iff.1 s
  have low {t} (l : t ≤ -x) : E t = ⊤ := top_unique (lo ▸ E.antitone l)
  have am (t) : Ample x (E t) := by
    obtain l | l := le_total t (-x)
    · exact low l ▸ top.ample
    refine ample_iff.2 ⟨h.mem t, h0_le ⟨Bdl.bot, h.mem t, bot_le⟩ fun X b _ k => ?_⟩
    have a := h.max t b
    have c := Finset.sum_le_sum (s := .univ) fun i _ => excMod_mono (J := (S i).J) (S i).regular.integrable (S i).regular.nonneg k (le_refl (N i))
    simp only [ht_bot, rk_bot]
    nlinarith [rk_mono k]
  have g : Good P x (E.shift (-E.mean)) := by
    refine ⟨In.shift (fun t => ⟨(r t).1, (r t).2, am t⟩) _, ?_, by simp⟩
    rw [height_shift]
    refine ne_top_of_le_ne_top (b := ∫⁻ t, (Icc (-x) 0).indicator (fun _ => .ofReal x) t) (by simp; finiteness) (lintegral_mono fun t => ?_)
    by_cases m : t ∈ Icc (-x) 0
    · have := (am t ⊥ Bdl.bot).2
      simp only [sup_bot_eq, ht_bot, excess_bot₂] at this
      rw [indicator_of_mem m, eheight_le_iff p]
      exact ⟨h.mem t, by nlinarith [rk_le_one (E t)]⟩
    · obtain l | l : t ≤ -x ∨ 0 < t := by grind
      · simp [low l]
      · simp [hi t l]
  have int {Y} (y : Good P x Y) : Integrates (fun t => -ht (Y t) - ∑ i, excMod (S i).J (Y t) (N i) -
      if t ≤ 0 then -ht (⊤ : L.Sub Unit) - ∑ i, excMod (S i).J ⊤ (N i) else 0) (gain S N Y) := by
    refine ((Integrates.sum .univ fun i => ((integrates_meanOn ((S i).red Y) (jet _ (N i))).sub (integrates_mean Y)).mul (S i).μ).sub
      (integrates_ht y.finite)).congr (fun t => ?_) (by simp [gain, Spot.resp, y.mean])
    simp only [Spot.excMod_eq _ p (y.gen t) (n _), Spot.excMod_eq _ p top (n _), Spot.red_apply _ p y.gen, Plane.Γ, Factor.Γ_top, Map.top,
      top_inf_eq, ht_top]
    split_ifs <;> simp only [mul_sub, Finset.sum_sub_distrib, sub_zero] <;> ring
  refine ⟨g, fun {Y} y => ?_, ?_⟩
  · simpa [pair_shift_left, y.mean] using h.integral_le (int y) fun t => (y.gen t).ample.isBundle_of_ample
  · rw [← pair_self, pair_shift_left, g.mean, mul_zero, add_zero]
    exact h.integral_eq (int g) fun t => by rw [shift_apply]; exact h.eq _

theorem Spot.abs_resp_sub_le (s : Spot P x) (a : A.In (Gen P x)) (b : A'.In (Gen P x)) (X) : |s.resp X A - s.resp X A'| ≤ d2 A A' := by
  simp only [Spot.resp, ← pair_ind]
  exact (abs_pair_sub_le ..).trans ((mul_le_of_le_one_right (d2_nonneg ..) (by simpa using sh_le_one ..)).trans (s.d2_le p a b))

theorem IsAvg.d2_le (h : IsAvg S N A) (k : IsAvg S N' A') {s : Finset I} (e : ∀ i ∉ s, N i = N' i) : d2 A A' ≤ 2 * ∑ i ∈ s, (S i).μ := by
  have l : ∑ i, (S i).μ * ((S i).resp (N i) A - (S i).resp (N i) A' - ((S i).resp (N' i) A - (S i).resp (N' i) A')) ≤
      (∑ i ∈ s, (S i).μ) * (2 * d2 A A') := by
    rw [← Finset.sum_subset s.subset_univ fun i _ m => by simp [e i m], Finset.sum_mul]
    gcongr with i
    · exact (S i).pos.le
    have := (S i).abs_resp_sub_le p h.gen k.gen
    linarith [abs_le.1 (this (N i)), abs_le.1 (this (N' i))]
  have a := h.le k.1
  have b := k.le h.1
  have c := h.eq
  have d := k.eq
  simp only [gain, mul_sub, Finset.sum_sub_distrib] at *
  nlinarith [d2_sq A A', pair_comm A A', Finset.sum_nonneg (s := s) fun i _ => (S i).pos.le]

theorem le_expect_gain [Nonempty K] {N : (C → K) → I → L.Sub Unit} {A : (C → K) → L.SubspaceFlag} (h : ∀ t, IsAvg S (N t) (A t)) {c : I → C}
    (e : ∀ t u i, t (c i) = u (c i) → N t i = N u i) {μ : ℝ} (m : ∀ j, ∑ i with c i = j, (S i).μ ≤ μ) :
    𝔼 t, ‖A t‖ ^ 2 - (∑ i, (S i).μ) * (2 * μ) ≤ 𝔼 t, 𝔼 u, gain S (N u) (A t) := by
  simp only [← (h _).eq, gain, Finset.expect_sub_distrib, Fintype.expect_const, Finset.expect_sum_comm, ← Finset.mul_expect]
  rw [sub_right_comm, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  gcongr with i
  · exact (S i).pos.le
  have inv : Involutive fun q : (C → K) × (C → K) => (update q.1 (c i) (q.2 (c i)), update q.2 (c i) (q.1 (c i))) := fun q => by simp
  rw [← Finset.expect_product', Finset.univ_product_univ, ← Fintype.expect_equiv inv.toPerm _ _ fun _ => rfl, ← Finset.univ_product_univ,
    Finset.expect_product, ← Fintype.expect_const (ι := C → K) (2 * μ), ← Finset.expect_sub_distrib]
  refine Finset.expect_le_expect fun t _ => Finset.le_expect Finset.univ_nonempty fun u _ => ?_
  have a := (h t).d2_le p (h (update t (c i) (u (c i)))) (s := {j | c j = c i}) fun j n => e _ _ _ (by rw [update_of_ne (by simpa using n)])
  have b := (abs_le.1 ((S i).abs_resp_sub_le p (h t).gen (h (update t (c i) (u (c i)))).gen (N t i))).2
  simp only [Involutive.coe_toPerm, e (update u (c i) (t (c i))) t i (by simp)]
  linarith [m (c i)]

theorem compare [Nonempty T] [Nonempty K] {N : T → I → L.Sub Unit} {N' : (C → K) → I → L.Sub Unit} {A : T → L.SubspaceFlag} {A' : (C → K) → L.SubspaceFlag}
    (h : ∀ t, IsAvg S (N t) (A t)) (h' : ∀ t, IsAvg S (N' t) (A' t)) {B μ η η' ε : ℝ} (sum : ∑ i, (S i).μ = B) (pB : 0 < B) {c : I → C}
    (e : ∀ t u i, t (c i) = u (c i) → N' t i = N' u i) (small : ∀ j, ∑ i with c i = j, (S i).μ ≤ μ) (r : R.In P.ConstW) (r0 : R.mean = 0)
    {U : Set Site} (o : ∀ t, (A' t).In (On U ·)) (o' : R.In (On Uᶜ ·)) (pη : 0 ≤ η + η') (pε : 0 < ε)
    (near : ∀ i, ∃ m m₀ m', Carries B (N · i) m ∧ Carries B (N' · i) m₀ ∧ d2 m₀ m' ≤ η' ∧ 0 ≤ pair R m' ∧ d2 (m + R) (m' + R) ≤ η ∧
      m.In P.ConstW ∧ m₀.In P.ConstW ∧ m'.In P.ConstW) :
    ε * ((1 - ε - (η + η')) * 𝔼 t, ‖A' t‖ ^ 2 - (η + η') - 4 * B * μ - 𝔼 t, ‖A t‖ ^ 2) ≤ 2 * (η * ‖R‖ + 𝔼 t, pair (A t) R) := by
  have key (t) : ε * 𝔼 u, gain S (N' u) (A' t) ≤ ε / 2 * (1 + ε + (η + η')) * ‖A' t‖ ^ 2 +
      ((η + η') * ε / 2 + η * ‖R‖ + (𝔼 v, pair (A v) R + ε / 2 * 𝔼 v, ‖A v‖ ^ 2)) := by
    have a := (h' t).1
    have b := Spot.gen_smul pε a.gen
    have o := (o t).smul (isLat_class _) ε
    have ht : (ε • A' t + R).height ≤ .ofReal ε * (A' t).height := by
      simpa [height_eq_zero.2 fun t => P.neutral_of_const (r t).1] using height_add_le (ε • A' t) R
    have fin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ε)) a.finite
    have g : Good P x (ε • A' t + R) := ⟨gen_add b r o o', ne_top_of_le_ne_top fin ht, by simp [mean_smul _ pε.le, a.mean, r0]⟩
    replace ht := ENNReal.toReal_mono fin ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal pε.le] at ht
    set δ := (ε * ‖A' t‖) ^ 2 / 2 + η * (ε * ‖A' t‖ + ‖R‖) + η' * (ε * ‖A' t‖) with hδ
    have cell (i) : ε * 𝔼 u, (S i).resp (N' u i) (A' t) ≤ 𝔼 v, (S i).resp (N v i) (ε • A' t + R) + δ / B := by
      obtain ⟨m, m₀, m', k, k', d', z, d, w, w₀, w'⟩ := near i
      have q := pair_sub_le (m.map (jet (S i).K)) (m'.map (jet _)) ((S i).red R) ((S i).red (ε • A' t))
      rw [← (S i).red_add p b r o o', k _ _ (((S i).mean_red p g.gen).trans g.mean), (S i).norm_red p b, Flag.norm_smul _ pε.le,
        (S i).red_smul p pε a.gen, pair_smul_left _ _ pε.le,
        (S i).norm_red p fun t => Spot.gen_const p (r t), (S i).red_const p r] at q
      rw [← sub_le_iff_le_add', le_div_iff₀ pB]
      have := mul_le_mul_of_nonneg_right (((S i).d2_jet_add_le p w w' r).trans d) (add_nonneg (mul_nonneg pε.le (A' t).norm_nonneg) R.norm_nonneg)
      have l := (abs_le.1 (abs_pair_sub_le ((S i).red m₀) ((S i).red m') ((S i).red (A' t)))).2.trans <| mul_le_mul_of_nonneg_right
        (((S i).d2_le p (fun t => Spot.gen_const p (w₀ t)) fun t => Spot.gen_const p (w' t)).trans d') (Flag.norm_nonneg _)
      rw [(S i).red_const p w₀, (S i).red_const p w', pair_comm, k' _ _ (((S i).mean_red p a.gen).trans a.mean), pair_comm, (S i).norm_red p a.gen] at l
      simp only [Spot.resp]; linarith [(S i).le_pair_jet p r w', mul_le_mul_of_nonneg_left l pε.le]
    have l := Finset.sum_le_sum (s := .univ) fun i _ => mul_le_mul_of_nonneg_left (cell i) (S i).pos.le
    have u : 𝔼 v, gain S (N v) (ε • A' t + R) ≤ 𝔼 v, (pair (A v) R + ε / 2 * (‖A v‖ ^ 2 + ‖A' t‖ ^ 2)) :=
      Finset.expect_le_expect fun v _ => ((h v).le g).trans (by
        have := (abs_le.1 (abs_pair_sub_le (R + ε • A' t) R (A v))).2
        rw [d2_add_self, Flag.norm_smul _ pε.le, add_comm, pair_comm, pair_comm R] at this
        nlinarith [mul_nonneg pε.le (sq_nonneg (‖A v‖ - ‖A' t‖))])
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ ε, ← Finset.mul_sum] at l
    rw [show ∑ i, ∫ v, (S i).J v = B from sum, mul_div_cancel₀ _ pB.ne'] at l
    simp only [gain, Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const, Finset.expect_sum_comm, ← Finset.mul_expect] at u ⊢
    nlinarith [mul_nonneg (mul_nonneg pη pε.le) (sq_nonneg (‖A' t‖ - 1))]
  have a := Finset.expect_le_expect (s := .univ) fun t _ => key t
  have b := mul_le_mul_of_nonneg_left (le_expect_gain p h' e small) pε.le
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect, ← Finset.mul_expect] at a
  rw [sum] at b
  linarith

end FiniteCoverTheory.Generic.Descent
