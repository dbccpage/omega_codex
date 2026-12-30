import Gln.GaussianModel.AllRanks.CountingFunctions.Saturation

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {φ : Scaling k} {H : Sizes k} {𝒰 : Ultrafilter I} {d : ℕ}

variable (φ H 𝒰 d) in
structure Pad (B : I → Sys Ω) (ε δ : ℝ) (𝒵 : Set (I → Sys Ω)) (T : ℤ → I → Sys Ω) (κ : I → ℝ) : Prop where
  ε0 : 0 < ε
  ε1 : ε ≤ 1 / 2
  δ0 : 0 < δ
  pos (n) : 0 < κ n
  boxes (c a : ℤ) : (fun n => φ.box (B n) c a) ∈ 𝒵
  step {a b : ℤ} : a ≤ b → ∀ᶠ n in 𝒰, T a n * φ.box (B n) a b = T b n
  small : ∃ s, ∀ a : ℤ, ∀ t > 0, H.Within 𝒰 (T a) t (s * 2 ^ a)
  lo (a : ℤ) : ∀ᶠ n in 𝒰, (1 - ε ^ 4 / 2) * ((2 ^ a) ^ d * κ n) ≤ (T a n).hull k ((2 ^ a) ^ d * κ n)
  hi (a : ℤ) {Z} : Z ∈ 𝒵 → H.Within 𝒰 Z (2 ^ a) (δ * 2 ^ a) →
    ∀ᶠ n in 𝒰, (T a n * Z n).hull k (2 / ε ^ 4 * ((2 ^ a) ^ d * κ n)) ≤ (1 + ε ^ 4 / 2) * ((2 ^ a) ^ d * κ n)

variable {B N Z : I → Sys Ω} {ε ε' δ δ' Λ : ℝ} {𝒵 𝒵' : Set (I → Sys Ω)} {S T : ℤ → I → Sys Ω} {κ κ' : I → ℝ} {a : ℤ}

theorem Pad.systems (t : Pad φ H 𝒰 d B ε δ 𝒵 T κ) (a : ℤ) : Systems k 𝒰 (T a) := have ⟨_, h⟩ := t.small; (h a 1 one_pos).systems

theorem Pad.mono (t : Pad φ H 𝒰 d B ε δ 𝒵 T κ) (l : ε ≤ ε') (l' : ε' ≤ 1 / 2) : Pad φ H 𝒰 d B ε' δ 𝒵 T κ := by
  have := t.ε0
  have p := t.ε0.trans_le l
  refine ⟨p, l', t.δ0, t.pos, t.boxes, t.step, t.small, fun a => (t.lo a).mono fun n h => ?_, fun a Z m z => (t.hi a m z).mono fun n h => ?_⟩ <;> have := t.pos n
  · exact le_trans (by gcongr) h
  · exact (Sys.hull_mono (by positivity) (by gcongr)).trans (h.trans (by gcongr))

theorem Pad.flow (t : Pad φ H 𝒰 d B ε δ 𝒵 T κ) (sc : ∀ h ∈ H, φ.Scales h) (e : ℤ) :
    Pad φ H 𝒰 d B ε δ ((fun Z n => φ.flow (2 ^ e) (Z n)) '' 𝒵) (fun a n => φ.flow (2 ^ e) (T (a - e) n)) fun n => ((2 ^ e) ^ d)⁻¹ * κ n := by
  have p : (0 : ℝ) < 2 ^ e := by positivity
  have sub (a : ℤ) : (2 : ℝ) ^ (a - e) = (2 ^ e)⁻¹ * 2 ^ a := by rw [zpow_sub₀ two_ne_zero]; ring
  have un (a : ℤ) (n) : (2 ^ a) ^ d * (((2 ^ e) ^ d)⁻¹ * κ n) = (2 ^ (a - e)) ^ d * κ n := by rw [sub, mul_pow, inv_pow]; ring
  refine ⟨t.ε0, t.ε1, t.δ0, fun n => mul_pos (by positivity) (t.pos n), fun c a => ⟨_, t.boxes (c - e) (a - e), by simp [φ.flow_box]⟩,
    fun l => (t.step (sub_le_sub_right l e)).mono fun n h => by simp [← h, φ.flow_box], t.small.imp fun s h a y y0 => ?_,
    fun a => by simpa only [un, φ.hull_flow] using t.lo (a - e), ?_⟩
  · convert (h (a - e) (y / 2 ^ e) (by positivity)).flow sc p (by positivity) using 1
    · field_simp
    · rw [sub]; field_simp
  · rintro a _ ⟨Z, m, rfl⟩ z
    simp only [un, ← map_mul, φ.hull_flow]
    refine t.hi _ m ?_
    simpa only [φ.flow_flow (inv_pos.2 p) p, inv_mul_cancel₀ p.ne', φ.flow_one, sub, mul_left_comm δ] using z.flow sc (inv_pos.2 p) (by positivity)

variable [Complete Ω] (r : Rough φ H 𝒰 d B)
include r

theorem Rough.exists_pad [Unbounded (𝒰 : Filter I)] (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2) :
    ∃ δ > 0, ∀ s : Set (I → Sys Ω), s.Countable → ∃ 𝒵 T κ, s ⊆ 𝒵 ∧ Pad φ H 𝒰 d B ε δ 𝒵 T κ := by
  obtain ⟨δ, δ0, K, h⟩ := r.exists_isPad (η := ε ^ 4 / 2) (by positivity) (by grw [ε1]; norm_num)
  obtain ⟨w, h⟩ := eventually_atTop.1 h
  refine ⟨δ, δ0, fun s c => ?_⟩
  obtain ⟨Z, e⟩ := (c.union (Set.countable_range fun (p : ℤ × ℤ) n => φ.box (B n) p.1 p.2)).exists_eq_range (Set.range_nonempty _).inr
  obtain ⟨y, -, box⟩ := r.bounded.exists_slow_box r.scales
  obtain ⟨m, lim, box, pad⟩ := (slow_tendsto.and <| box.and <| slow_of_eventually (l := (𝒰 : Filter I)) <| .of_forall fun m : ℕ =>
    (h (2 * m + w) (by simp) (-m)).mono fun n h => h _ ((Set.finite_Iic m).image (Z · n))).exists
  have some (n : I) : ∃ P κ, 0 < κ ∧ ((∃ P κ, IsPad φ H d (B n) (ε ^ 4 / 2) δ K ((Z · n) '' Set.Iic (m n)) (-m n) (-m n + (2 * m n + w : ℕ)) P κ) →
      IsPad φ H d (B n) (ε ^ 4 / 2) δ K ((Z · n) '' Set.Iic (m n)) (-m n) (-m n + (2 * m n + w : ℕ)) P κ) := by
    by_contra! x
    obtain ⟨P, κ, i⟩ := (x 1 1 one_pos).1
    exact (x P κ i.pos).2 i
  choose P κ pos i using some
  replace pad := pad.mono i
  have mem (a : ℤ) : ∀ᶠ n in 𝒰, a ∈ Finset.Icc (-m n : ℤ) (-m n + (2 * m n + w : ℕ)) :=
    (lim.eventually_ge_atTop a.natAbs).mono fun n l => by rw [Finset.mem_Icc]; omega
  have neg : H.Negligible 𝒰 P := fun s p => by
    filter_upwards [pad, mem 0, (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp lim)).eventually (eventually_mul_zpow_le K p)] with n i m l
    exact ⟨i.over, (H.tilt_mono _ zero_le_one (one_le_zpow₀ one_le_two (Finset.mem_Icc.1 m).2)).trans (i.small.trans l)⟩
  refine ⟨Set.range Z, fun a => P * fun n => φ.box (B n) (-m n) a, κ, e ▸ Set.subset_union_left, ε0, ε1, δ0, pos, fun c a => e ▸ .inr ⟨(c, a), rfl⟩,
    fun {a b} l => (mem a).mono fun n m => ?_, ⟨1 + 2 * y, fun a t p => ?_⟩, fun a => (pad.and (mem a)).mono fun n h => h.1.lo a h.2, ?_⟩
  · simp only [Pi.mul_apply]; rw [mul_assoc, φ.box_mul_box _ (Finset.mem_Icc.1 m).1 l]
  · exact ((neg.within (s := 2 ^ a) p.le (by positivity)).mul (box a t p) p.le).mono (le_of_eq (by ring))
  · rintro a _ ⟨j, rfl⟩ z
    filter_upwards [pad, mem a, z, lim.eventually_ge_atTop j] with n i m z l
    simpa only [inv_div, Pi.mul_apply] using i.hi a m _ ⟨j, l, rfl⟩ z.1 z.2

theorem Pad.compare (s : Pad φ H 𝒰 d B ε δ 𝒵 S κ) (t : Pad φ H 𝒰 d B ε δ' 𝒵' T κ') (z : H.Within 𝒰 Z (2 ^ a) (δ / 3 * 2 ^ a)) (mem : ∀ c, T c * Z ∈ 𝒵)
    (x : Systems k 𝒰 N) (l : 0 ≤ Λ) : ∀ᶠ c in atBot, hullIn k 𝒰 (S c * (Z * N)) κ Λ ≤ hullIn k 𝒰 (T a * N) κ' Λ + 9 * ε * Λ := by
  have ⟨ε0, ε1, δ0, _, _, _, _, _, _⟩ := s
  have ε2 : ε ^ 4 / 2 ≤ ε ^ 2 := by linarith [pow_le_pow_of_le_one ε0.le (by linarith) (show 2 ≤ 4 by simp), sq_nonneg ε]
  obtain ⟨y, small⟩ := t.small
  obtain ⟨y', -, box⟩ := r.bounded.exists_box r.scales
  obtain ⟨b, ab, big⟩ := ((eventually_ge_atTop a).and (eventually_le_mul_zpow (y' * 2 ^ a) t.δ0)).exists
  filter_upwards [eventually_le_atBot a, eventually_mul_zpow_le y (show 0 < δ / 3 * 2 ^ a by positivity)] with c ca low
  refine le_of_tendsto_of_tendsto (tendsto_hullIn ((s.systems c).mul (z.systems.mul x)) s.pos l) ((tendsto_hullIn ((t.systems a).mul x) t.pos l).add_const _) ?_
  filter_upwards [x, z.systems, r.bounded.systems, s.systems c, s.systems b, t.systems a, t.systems b, s.step ca, s.step (ca.trans ab), t.step ca, t.step ab,
    t.lo a, t.lo b, s.lo b, t.hi b (t.boxes c a) ((box c a _ (by positivity)).mono big),
    s.hi a (mem c) (((small c _ (by positivity)).mul z (by positivity)).mono (by linarith))] with n x z o sc sb ta tb e₁ e₂ e₃ e₄ full lo' lo hi few
  have := s.pos n
  have := t.pos n
  have un (y : ℝ) : κ n / κ' n * (y * κ' n) = y * κ n := by field_simp
  have h : Controls k ε (κ n / κ' n) (T a n) (S c n * Z n) := by
    refine controls (u := (2 ^ a) ^ d * κ' n) (v := (2 ^ b) ^ d * κ' n) r.rich ta (sc.mul z) (φ.over_box o c b) ε0 ε1 (by positivity) (by positivity)
      (by positivity) (le_trans (by gcongr) full) ?_ ?_ ?_
    · rw [un, show S c n * Z n * T a n = S a n * (T c * Z) n by rw [← e₁, ← e₃, Pi.mul_apply]; ac_rfl]; exact few.trans (by gcongr)
    · rw [un, mul_right_comm (S c n), e₂]; exact le_trans (by gcongr) (lo.trans (Sys.hull_le_mul r.rich sb.source z (by positivity)))
    · rw [show T a n * φ.box (B n) c b = T b n * φ.box (B n) c a by rw [← e₄, ← φ.box_mul_box _ ca ab]; ac_rfl]
      have : 2 ≤ 2 / ε ^ 4 := le_div_self zero_le_two (by positivity) (pow_le_one₀ ε0.le (by linarith))
      have h := (Sys.hull_mono (Λ := 2 * ((2 ^ b) ^ d * κ' n)) (by positivity) (by gcongr ?_ * _)).trans hi
      linarith [lo'.trans (Sys.hull_le_mul r.rich tb.source (φ.over_box o c a) (by positivity))]
  have le := h.hull_le (Λ := Λ * κ' n) ta (sc.mul z) ε0.le (by positivity) x (by positivity)
  rw [un, mul_assoc (S c n)] at le
  exact (div_le_iff₀ (s.pos n)).2 (le.trans_eq (by simp only [Pi.mul_apply]; field_simp))

end Grand.Count
