import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Exponent

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {φ : Flow k} {𝓣 : Smallness φ} {𝒰 : Ultrafilter I} {S X W Z : I → Sys Ω} {κ : I → ℝ} {v ε : ℝ}

theorem HasFewFunctionsInMean.exists_hullIn_second_difference_neg (f : HasFewFunctionsInMean k 𝒰 X κ v) (x : Systems k 𝒰 X) (p : ∀ n, 0 < κ n) (pos : 0 < hullIn k 𝒰 X κ 1) (e : 0 < ε) :
    ∃ a > 0, ∃ d > 0, 2 * d ≤ ε * a ∧ 0 < 2 * hullIn k 𝒰 X κ (a + d) - hullIn k 𝒰 X κ a - hullIn k 𝒰 X κ (a + 2 * d) := by
  by_contra! h
  have flat {a} (a0 : 0 < a) : hullIn k 𝒰 X κ (a + ε * a / 2) ≤ hullIn k 𝒰 X κ a := by
    have d0 : 0 < ε * a / 2 := by positivity
    have small : 2 * (ε * a / 2) ≤ ε * a := by linarith
    generalize ε * a / 2 = d at *
    have step (j : ℕ) : hullIn k 𝒰 X κ (a + d) - hullIn k 𝒰 X κ a ≤ hullIn k 𝒰 X κ (a + j * d + d) - hullIn k 𝒰 X κ (a + j * d) ∧
        j * (hullIn k 𝒰 X κ (a + d) - hullIn k 𝒰 X κ a) ≤ hullIn k 𝒰 X κ (a + j * d) := by
      induction j with
      | zero => simpa using hullIn_nonneg x p a0.le
      | succ j ih =>
        have := h (a + j * d) (by positivity) d d0 (by linarith [show 0 ≤ ε * (j * d) by positivity])
        rw [Nat.cast_succ, show a + (j + 1) * d = a + j * d + d by ring, add_assoc _ d d, ← two_mul]
        constructor <;> linarith [ih.1, ih.2]
    by_contra! lt
    obtain ⟨j, big⟩ := exists_nat_gt (v / (hullIn k 𝒰 X κ (a + d) - hullIn k 𝒰 X κ a))
    exact ((div_lt_iff₀ (sub_pos.2 lt)).1 big).not_ge ((step j).2.trans (f _ (by positivity)))
  have down (j : ℕ) : hullIn k 𝒰 X κ 1 ≤ hullIn k 𝒰 X κ ((1 + ε / 2)⁻¹ ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine ih.trans (le_of_eq_of_le (congrArg _ ?_) (flat (by positivity)))
      rw [pow_succ]; generalize (1 + ε / 2)⁻¹ ^ j = y; field_simp
  obtain ⟨j, l⟩ := exists_pow_lt_of_lt_one pos (inv_lt_one_of_one_lt₀ (show 1 < 1 + ε / 2 by linarith))
  exact l.not_ge ((down j).trans (hullIn_le x p (by positivity)))

namespace Smallness

local notation "D" => dim 𝓣 𝒰 W

variable (𝓣 𝒰 W) in
structure Sharp (Z S : I → Sys Ω) (κ : I → ℝ) : Prop where
  negligible : 𝓣.Negligible 𝒰 S
  pos (n) : 0 < κ n
  lo {t : ℚ} : 0 < t → (t : ℝ) ^ 𝓣.dim 𝒰 W ≤ hullIn k 𝒰 (S * φ.along t W) κ ((t : ℝ) ^ 𝓣.dim 𝒰 W)
  hi {t : ℚ} : 0 < t → HasFewFunctionsInMean k 𝒰 (S * (Z * φ.along t W)) κ ((t : ℝ) ^ 𝓣.dim 𝒰 W)

namespace IsRuler
variable [Complete Ω] [Unbounded (𝒰 : Filter I)] (w : 𝓣.IsRuler 𝒰 W)
include w

theorem exists_even (z : 𝓣.Negligible 𝒰 Z) : ∃ S κ v, 𝓣.Negligible 𝒰 S ∧ (∀ n, 0 < κ n) ∧ HasFewFunctionsInMean k 𝒰 (S * W) κ v ∧ 0 < hullIn k 𝒰 (S * W) κ 1 ∧
    ∀ Y, Y = 1 ∨ Y = Z → ∀ t > (0 : ℚ), ∀ Λ ≥ 0, hullIn k 𝒰 (S * (Y * φ.along t W)) κ ((t : ℝ) ^ D * Λ) = (t : ℝ) ^ D * hullIn k 𝒰 (S * W) κ Λ := by
  obtain ⟨A, a, flows⟩ := exists_above w.rich fun x : {x : ℚ // 0 < x} => z.along x.2
  obtain ⟨T, μ, m, neg, p, pos, all⟩ := w.exists_power a
  obtain ⟨g, eq⟩ : ∃ g : ℚ → ℝ → ℝ, ∀ t > (0 : ℚ), ∀ Λ, hullIn k 𝒰 (T * φ.along t W) μ ((t : ℝ) ^ D * Λ) = (t : ℝ) ^ D * g t Λ :=
    ⟨fun t Λ => hullIn k 𝒰 (T * φ.along t W) μ ((t : ℝ) ^ D * Λ) / (t : ℝ) ^ D, fun t (_ : 0 < t) Λ => (mul_div_cancel₀ _ (by positivity)).symm⟩
  have bound {t Λ} (t0 : 0 < t) (l : 0 ≤ Λ) : g t Λ ≤ m :=
    le_of_mul_le_mul_left ((eq t t0 Λ).ge.trans ((all t t0).1.1 _ (by positivity))) (by positivity)
  have (Λ) (l : 0 ≤ Λ) : ∃ h, g 1 Λ ≤ h ∧ h ≤ m ∧ Tendsto (g · Λ) (𝓝[>] 0) (𝓝 h) := by
    obtain ⟨h, lub⟩ := Real.exists_isLUB (s := (g · Λ) '' Set.Ioi 0) (by simp) ⟨m, Set.forall_mem_image.2 fun _ q => bound q l⟩
    refine ⟨h, lub.1 ⟨1, by simp, rfl⟩, lub.2 (Set.forall_mem_image.2 fun _ q => bound q l), tendsto_order.2
      ⟨fun b lt => ?_, fun b lt => eventually_mem_nhdsWithin.mono fun s q => (lub.1 ⟨s, q, rfl⟩).trans_lt lt⟩⟩
    obtain ⟨_, ⟨t, t0 : 0 < t, rfl⟩, lt⟩ := (lt_isLUB_iff lub).1 lt
    have tD : 0 < (t : ℝ) ^ D := by positivity
    filter_upwards [Ioo_mem_nhdsGT t0, ((tendsto_add_rpow t0 D).mul_const m).eventually_lt_const (lt_add_of_pos_right _ (mul_pos tD (sub_pos.2 lt)))]
      with s ⟨s0, st⟩ near
    have sD : 0 < (s : ℝ) ^ D := by positivity
    have : HasFewFunctionsInMean k 𝒰 (T * φ.along s W) μ ((s : ℝ) ^ D * (g s Λ + ((s + t : ℚ) : ℝ) ^ D * m / (t : ℝ) ^ D - g t Λ)) := fun u (u0 : 0 ≤ u) => by
      have e := (w.expands neg s0 st p).excess_le (u := u + 1) (a := (s : ℝ) ^ D * Λ) (by by_systems) (by by_systems) p ((all t t0).2.1 s s0) (by positivity)
        (by positivity) (by positivity)
      have c := hullIn_le_mul (X := T * φ.along t W) (Y := φ.along s W) (𝒰 := 𝒰) (by by_systems) p w.rich (by by_systems) (mul_nonneg tD.le l)
      rw [← mul_assoc, div_mul_cancel₀ _ sD.ne', eq s s0, mul_right_comm T] at e
      rw [eq t t0] at c
      grw [← c, ← hullIn_mono (by by_systems) p u0 (le_add_of_nonneg_right zero_le_one)] at e
      field_simp at e ⊢; linarith
    have := le_of_mul_le_mul_left ((all s s0).1.2 this) sD
    rw [← mul_add, ← div_lt_iff₀' tD] at near
    linarith
  choose! h lo hi lim using this
  have le := Ultrafilter.of_le (𝓝[>] (0 : ℚ))
  have ev : ∀ᶠ r : ℚ in Ultrafilter.of (𝓝[>] (0 : ℚ)), 0 < r := le self_mem_nhdsWithin
  obtain ⟨S, κ, s, q, reads⟩ := exists_limit (𝓣 := 𝓣) (𝒰 := 𝒰) (S := fun r : ℚ => φ.along r⁻¹ T) (μ := fun (r : ℚ) n => (r : ℝ) ^ D * μ n) _
    (fun δ d => ev.mono fun r r0 => ⟨neg.along (inv_pos.2 r0) δ d, fun n => mul_pos (by positivity) (p n)⟩)
    ((Set.countable_range (1 * φ.along · W)).union (Set.countable_range (Z * φ.along · W)))
  have key (Y) (e : Y = 1 ∨ Y = Z) (t : ℚ) (t0 : 0 < t) (Λ) (l : 0 ≤ Λ) : hullIn k 𝒰 (S * (Y * φ.along t W)) κ ((t : ℝ) ^ D * Λ) = (t : ℝ) ^ D * h Λ := by
    have y : Systems k 𝒰 Y := by obtain rfl | rfl := e <;> by_systems
    have shrink : Tendsto (· * t) (𝓝[>] 0) (𝓝[>] (0 : ℚ)) := by
      simpa using ((continuous_mul_const t).continuousWithinAt (x := 0)).tendsto_nhdsWithin (s := .Ioi 0) (t := .Ioi 0) fun r r0 => mul_pos r0 t0
    refine tendsto_nhds_unique (reads _ (by obtain rfl | rfl := e; exacts [.inl ⟨t, rfl⟩, .inr ⟨t, rfl⟩]) (by by_systems) _ (by positivity))
      (((((lim Λ l).comp shrink).const_mul _).mono_left le).congr' (ev.mono fun r r0 => ?_))
    have rt := mul_pos r0 t0
    have l' : 0 ≤ ((r * t : ℚ) : ℝ) ^ D * Λ := by positivity
    have same : hullIn k 𝒰 (T * (φ.along r Y * φ.along (r * t) W)) μ (((r * t : ℚ) : ℝ) ^ D * Λ) = ((r * t : ℚ) : ℝ) ^ D * g (r * t) Λ := by
      rw [← eq _ rt]
      obtain rfl | rfl := e
      · simp
      exact le_antisymm (le_trans ((((flows ⟨r, r0⟩).mul_right (by by_systems)).mul_left neg.systems).hullIn_le (by by_systems) (by by_systems) p l') ((all _ rt).2.2 _ l'))
        (((Under.mul_self w.rich (by by_systems) (by by_systems)).mul_left neg.systems).hullIn_le (by by_systems) (by by_systems) p l')
    rw [Rat.cast_mul, Real.mul_rpow (by positivity) (by positivity), mul_assoc _ _ Λ] at same
    dsimp only [Function.comp]
    rw [φ.hullIn_along_mul (inv_pos.2 r0), inv_inv, map_mul, φ.along_along r0 t0, hullIn_unit (by by_systems) p (by positivity) (by positivity), same]
    field_simp
  have one (Λ) (l : 0 ≤ Λ) : hullIn k 𝒰 (S * W) κ Λ = h Λ := by simpa using key 1 (by simp) 1 one_pos Λ l
  refine ⟨S, κ, m, s, q, fun Λ l => one Λ l ▸ hi Λ l, pos.trans_le ?_, fun Y e t t0 Λ l => by rw [key Y e t t0 Λ l, one Λ l]⟩
  grw [one 1 zero_le_one, ← lo 1 zero_le_one]
  simpa using (eq 1 one_pos 1).le

theorem exists_near (z : 𝓣.Negligible 𝒰 Z) (e : 0 < ε) : ∃ (T : ℚ → I → Sys Ω) (κ : I → ℝ), (∀ n, 0 < κ n) ∧ (∀ δ > 0, ∀ᶠ s in 𝓝[>] 0, 𝓣.Small 𝒰 δ (T s)) ∧
    ∀ t > (0 : ℚ), ∀ᶠ s in 𝓝[>] 0, (1 - ε) * (t : ℝ) ^ D ≤ hullIn k 𝒰 (T s * φ.along t W) κ ((t : ℝ) ^ D) ∧
      HasFewFunctionsInMean k 𝒰 (T s * (Z * φ.along t W)) κ ((1 + 2 * ε) * (t : ℝ) ^ D) := by
  obtain ⟨A, nA, add⟩ := w.exists_add
  obtain ⟨S, κ, v, neg, p, few, pos, even⟩ := w.exists_even (z.mul nA)
  have eq := even 1 (by simp)
  simp only [one_mul] at eq
  obtain ⟨a, a0, d, d0, short, bend⟩ := few.exists_hullIn_second_difference_neg (by by_systems) p pos e
  obtain ⟨γ, γ0, bend⟩ := exists_pos_mul_lt bend d
  choose! T o piece layer using fun (s : ℚ) (s0 : 0 < s) => exists_layer (X := S * φ.along s W) (𝒰 := 𝒰) (a := (s : ℝ) ^ D * a) (d := (s : ℝ) ^ D * d) w.rich
    (by by_systems) p (by positivity) (by positivity) γ0 <| by
      rw [mul_left_comm 2, ← mul_add, ← mul_add, eq s s0 _ (by positivity), eq s s0 _ (by positivity), eq s s0 _ (by positivity)]
      linear_combination (s : ℝ) ^ D * bend
  refine ⟨T, (a * κ ·), fun n => mul_pos a0 (p n), fun δ δ0 => ?_, fun t (t0 : 0 < t) => ?_⟩
  · obtain ⟨η, η0, h⟩ := 𝓣.exists_piece w.rich γ0 δ0
    filter_upwards [self_mem_nhdsWithin, w.bounded (η / 3) (by positivity)] with s s0 small
    filter_upwards [(neg (η / 3) (by positivity)).mul small, o s s0, piece s s0] with n using h _ _
  replace few := few.mean
  obtain ⟨u, u0, big⟩ : ∃ u > 0, meanIn k 𝒰 (S * W) κ - γ * ε * a / 2 < hullIn k 𝒰 (S * W) κ u := by
    by_contra! h
    have : HasFewFunctionsInMean k 𝒰 (S * W) κ _ := fun Λ (l : 0 ≤ Λ) => (hullIn_mono (by by_systems) p l (le_add_of_nonneg_right zero_le_one)).trans (h _ (by positivity))
    linarith [this.mean_le, show 0 < γ * ε * a by positivity]
  generalize meanIn k 𝒰 (S * W) κ = m at few big
  have tD : 0 < (t : ℝ) ^ D := by positivity
  filter_upwards [Ioo_mem_nhdsGT t0, ((tendsto_add_rpow t0 D).mul_const m).eventually_lt_const (mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.1 big) tD)]
    with s ⟨s0, st⟩ near
  have sD : 0 < (s : ℝ) ^ D := by positivity
  have cancel (y : ℝ) : (t : ℝ) ^ D / (s : ℝ) ^ D * ((s : ℝ) ^ D * y) = (t : ℝ) ^ D * y := by field_simp
  have top : HasFewFunctionsInMean k 𝒰 (S * φ.along s W * (Z * φ.along t W)) κ (((s + t : ℚ) : ℝ) ^ D * m) := by
    refine HasFewFunctionsInMean.under (M := S * (Z * A * φ.along (s + t) W)) (fun Λ (l : 0 ≤ Λ) => ?_) (((add s0 t0).mul_left (neg.mul z).systems).congr (by ac_rfl) (by ac_rfl)) p
    rw [← mul_div_cancel₀ Λ (show ((s + t : ℚ) : ℝ) ^ D ≠ 0 by positivity), even _ (.inr rfl) _ (add_pos s0 t0) _ (by positivity)]
    gcongr; exact few _ (by positivity)
  have key {Y} (y : Systems k 𝒰 Y) (f : HasFewFunctionsInMean k 𝒰 (S * φ.along s W * (Y * φ.along t W)) κ (((s + t : ℚ) : ℝ) ^ D * m)) :=
    layer s s0 (η := ε * a * (t : ℝ) ^ D / 2) (by by_systems) (by positivity) (by positivity) (mul_pos sD u0)
      ((w.expands neg s0 st p).mul_left (by by_systems) (by by_systems) p w.rich y) f <| by
        have c := hullIn_le_mul (X := S * φ.along t W) (Y := Y * φ.along s W) (𝒰 := 𝒰) (by by_systems) p w.rich (by by_systems) (mul_pos tD a0).le
        rw [eq t t0 a a0.le, show S * φ.along t W * (Y * φ.along s W) = S * φ.along s W * (Y * φ.along t W) by ac_rfl] at c
        rw [eq s s0 _ u0.le, eq s s0 _ a0.le, ← mul_sub, cancel, cancel]
        linarith
  simp only [mul_left_comm (2 : ℝ) ((s : ℝ) ^ D), ← mul_add, cancel] at key
  have := o s s0
  constructor
  · have := (key .one (top.under ((Under.mul_self w.rich (by by_systems) z.systems).mul_left (by by_systems) |>.congr (by rw [one_mul]) rfl) p)).1
    rw [one_mul] at this
    rw [hullIn_unit (by by_systems) p a0 tD.le, le_div_iff₀ a0, mul_comm a]; linarith
  · rw [negligible_unit_of_finite_mean a0 p]
    exact (key z.systems top).2.mono (by linear_combination (t : ℝ) ^ D * short)

theorem exists_sharp (z : 𝓣.Negligible 𝒰 Z) : ∃ S κ, 𝓣.Sharp 𝒰 W Z S κ := by
  choose! T μ p small near using fun ε (e : 0 < ε) => w.exists_near z e
  have : ((𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℚ))).NeBot := ⟨fun e => by
    simpa only [eventually_curry_iff, eventually_const] using show ∀ᶠ _ in (𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℚ)), False by simp [e]⟩
  let 𝒱 := Ultrafilter.of ((𝓝[>] (0 : ℝ)).curry (𝓝[>] (0 : ℚ)))
  have ev {P : ℝ × ℚ → Prop} (h : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ s in 𝓝[>] 0, P (ε, s)) : ∀ᶠ j in 𝒱, P j := Ultrafilter.of_le _ h
  have all {P : ℝ × ℚ → Prop} (h : ∀ ε > 0, ∀ᶠ s in 𝓝[>] 0, P (ε, s)) : ∀ᶠ j in 𝒱, P j := ev (eventually_mem_nhdsWithin.mono h)
  have zero : Tendsto Prod.fst 𝒱.toFilter (𝓝 0) := fun U m => ev (Eventually.mono (nhdsWithin_le_nhds m) fun _ h => .of_forall fun _ => h)
  obtain ⟨S, κ, s, q, reads⟩ := exists_limit (𝓣 := 𝓣) (𝒰 := 𝒰) (S := fun j => T j.1 j.2) (μ := (μ ·.1)) 𝒱
    (fun δ d => all fun ε e => (small ε e δ d).mono fun _ h => ⟨h, p ε e⟩) ((Set.countable_range (φ.along · W)).union (Set.countable_range (Z * φ.along · W)))
  refine ⟨S, κ, s, q, fun {t} t0 => ?_, fun {t} t0 Λ l => ?_⟩
  · simpa using le_of_tendsto_of_tendsto ((zero.const_sub 1).mul_const _) (reads (φ.along t W) (.inl ⟨t, rfl⟩) (by by_systems) ((t : ℝ) ^ D) (by positivity))
      (all fun ε e => (near ε e t t0).mono fun _ h => h.1)
  · simpa using le_of_tendsto_of_tendsto (reads (Z * φ.along t W) (.inr ⟨t, rfl⟩) (by by_systems) Λ l) (((zero.const_mul 2).const_add 1).mul_const _)
      (all fun ε e => (near ε e t t0).mono fun _ h => h.2 Λ l)

end IsRuler
end Smallness
end FormsAsCovers.Powers
