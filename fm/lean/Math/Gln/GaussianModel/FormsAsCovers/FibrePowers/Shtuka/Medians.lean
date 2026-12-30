import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Factor
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Rays
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Defs

noncomputable section
namespace FormsAsCovers.Powers.Shtuka
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Real Finset
open Grand.Variety (late)

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {X Y V : Sys Ω} {x y u η c : ℝ} {p : ℕ}

def above (k : SubField Ω) (X : Sys Ω) (x : ℝ) : ℝ := X.hull k (exp x) / exp x

def level (k : SubField Ω) (X : Sys Ω) : ℝ := sInf {x | 0 ≤ x ∧ above k X x ≤ 1 / 2}

theorem above_anti (l : x ≤ y) : above k X y ≤ above k X x := hull_div_anti (exp_pos _) (exp_le_exp.2 l)

theorem above_log {Λ : ℝ} (p : 0 < Λ) : above k X (log Λ) = X.hull k Λ / Λ := by rw [above, exp_log p]

theorem level_nonneg : 0 ≤ level k X := Real.sInf_nonneg fun _ h => h.1

theorem ruzsa {m} (h : IsMeter k m) (o : X.Over k ⊤) (v : V.Over k ⊤) (u b : ℝ) {Λ : ℝ} (l : 0 < Λ) :
    m V (exp (b - u) * Λ) / (exp (b - u) * Λ) ≤ m X Λ / Λ + (1 - above k X u + above k (X * V) b) := by
  have := h.ruzsa o v (exp_pos u) (exp_pos b) (div_pos l (exp_pos u))
  rw [div_mul_cancel₀ _ (exp_ne_zero u), show Λ / exp u * exp b = exp (b - u) * Λ by rw [exp_sub]; ring] at this
  unfold above; linarith

variable [Complete Ω] (r : k.Rich) (o : X.Over k ⊤)
section
include r o

theorem above_le_mul (v : V.Over k ⊤) (x) : above k X x ≤ above k (X * V) x := by unfold above; grw [Sys.hull_le_mul r o.source v (exp_nonneg x)]

theorem level_le (h : above k X x ≤ 1 / 2) : level k X ≤ x := by
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨not_lt.1 fun l => ?_, h⟩
  have : above k 1 x ≤ 1 / 2 := (above_le_mul r .one o x).trans (by rwa [one_mul])
  rw [above, Sys.hull_one (exp_nonneg x), min_eq_right (exp_le_one_iff.2 l.le)] at this
  norm_num at this

theorem above_le (l : level k X < x) : above k X x ≤ 1 / 2 := by
  have big : 1 ≤ X.size / X.rank := (one_le_div o.pos).2 X.rank_le_size
  obtain ⟨y, h, l⟩ := exists_lt_of_csInf_lt (s := {x | 0 ≤ x ∧ above k X x ≤ 1 / 2}) ⟨log (X.size / X.rank * 2), log_nonneg (by linarith), by
    have := hull_mul_le_of_size r .one o (div_mul_cancel₀ X.size o.pos.ne').ge zero_le_two
    rw [one_mul, Sys.hull_one zero_le_two, min_eq_left one_le_two] at this
    rw [above_log (by positivity), div_le_iff₀ (by positivity)]; linarith⟩ l
  exact (above_anti l.le).trans h.2

theorem level_le_mul (v : V.Over k ⊤) : level k X ≤ level k (X * V) :=
  le_of_forall_gt_imp_ge_of_dense fun x l => level_le r o ((above_le_mul r o v x).trans (above_le r (o.mul v) l))

end

structure Amplifies (η : ℝ) (p : ℕ) (c : ℝ) : Prop where
  pos : 0 < p
  lo {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {X : Sys Ω} : k.Rich → X.Over k ⊤ → 1 - η ≤ above k (X ^ p) (level k X - c)
  hi {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {X : Sys Ω} : k.Rich → X.Over k ⊤ → above k X (level k (X ^ p) + c) < η

open Count.Ray in
theorem exists_amplifies (z : 0 < η) : ∃ p c, Amplifies η p c := by
  obtain ⟨θ, θ0, l⟩ := exists_pos_mul_lt (lt_min z one_half_pos) 2
  rw [lt_min_iff] at l
  obtain ⟨p, small⟩ := exists_pow_lt_of_lt_one θ0 (sub_lt_self 1 θ0)
  have key {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {X : Sys Ω} (r : k.Rich) (o : X.Over k ⊤) {x} (h : 2 * θ ≤ above k X (x - log θ)) : 1 - θ ≤ above k (X ^ p) x := by
    rw [above, exp_sub, exp_log θ0] at h
    grw [above, ← le_hull_pow r o (exp_pos x) θ0 h p, mul_div_cancel_right₀ _ (exp_ne_zero x), small.le]
  refine ⟨p, 1 - log θ, Nat.pos_of_ne_zero (by rintro rfl; linarith [l.2]), fun {_ _ _ k X} r o => le_trans (by linarith [l.1]) (key r o (not_lt.1 fun h => ?_)),
    fun {_ _ _ k X} r o => lt_trans (not_le.1 fun h => ?_) l.1⟩
  · linarith [level_le r o (h.trans l.2).le]
  · linarith [key r o (add_sub_assoc _ 1 (log θ) ▸ h), above_le r (o.pow p) (lt_add_one _), l.2]

theorem Amplifies.le_level (a : Amplifies η p c) (r : k.Rich) (o : X.Over k ⊤) (h : η ≤ above k X x) : x ≤ level k (X ^ p) + c :=
  not_lt.1 fun l => (a.hi r o).not_ge (h.trans (above_anti l.le))

theorem Amplifies.gains (a : Amplifies (1 / 8) p c) (r : k.Rich) (H : Count.Sizes k) (d C : ℕ) (s : ℝ) :
    ∃ c', ∀ X V t, H.Size X s → H.Gains d C V t → level k X + d * log t ≤ level k ((X * V) ^ p) + c' := by
  obtain ⟨T, T0, big⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (8 * (2 ^ C * (1 + s))))).exists
  refine ⟨c + 1 + log (8 * T ^ d), fun X V t x g => ?_⟩
  have := g.pos
  have h := g.linear x.over (Λ := exp (level k X - 1) / (8 * T ^ d)) (by positivity) T0 (exp_pos (level k X - 1))
  have half : 1 / 2 < above k X (level k X - 1) := not_le.1 fun h => by linarith [level_le r x.over h]
  have small : 2 ^ C * (1 + H.tilt X T) / T ≤ 1 / 8 := by grw [x.le T0.le, div_le_iff₀ T0]; linarith
  rw [show exp (level k X - 1) / (8 * T ^ d) * T ^ d / exp (level k X - 1) = 1 / 8 by field_simp, ← above, ← above_log (by positivity)] at h
  have := a.le_level r (x.over.mul g.over) (x := log (exp (level k X - 1) / (8 * T ^ d) * t ^ d)) (by linarith)
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity), log_exp, log_pow] at this
  linarith

variable {J : Type} [Fintype J] {𝓕 : J → Factor} {φ : Powers.Flow k} (𝓚 : Compositum 𝓕 φ)

theorem exists_tame_above {𝓕 : Factor} (sharp : 𝓕.IsSharp) (η0 : 0 < η) (s₀ : ℝ) : ∃ T > 0, ∃ K > 0, ∀ N : Sys 𝓕.F, N.Over 𝓕.k ⊤ → 𝓕.H.tilt N T ≤ s₀ →
    ∃ X, 𝓕.H.Size X 1 ∧ 𝓕.𝒯 X ∧ ∀ m, IsMeter 𝓕.k m → ∀ Λ > 0, m N (K * Λ) / (K * Λ) ≤ m X Λ / Λ + η := by
  obtain ⟨E, g⟩ := 𝓕.grows
  have r := 𝓕.stable.rich
  have sc := 𝓕.stable.scales
  let 𝓚 : Compositum (fun _ : Unit => 𝓕) (.ofScaling 𝓕.φ) := ⟨fun _ => .id _, fun _ _ _ _ h => h, fun _ _ _ _ _ _ => rfl⟩
  have self N : 𝓚.prod N = N () := by simp [Compositum.prod_apply, 𝓚]
  obtain ⟨D, K, K0, absorbs⟩ := 𝓕.upLow.absorbs r
  obtain ⟨e, C, M, C0, -, ray⟩ := exists_ray (fun _ : Unit => 𝓕) (fun _ => E) (half_pos η0)
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt one_pos (M * D)
  obtain ⟨T, T1, big⟩ := exists_ge_ge 1 (K (η / 4) * (t⁻¹ * s₀))
  have := K0 (η / 4)
  refine ⟨T / t⁻¹, by positivity, K (η / 4) * T ^ 𝓕.d * C, by positivity, fun N n tl => ?_⟩
  obtain ⟨O, tame, o, h⟩ := absorbs _ T (𝓕.φ.over_flow t⁻¹ n) T1
  obtain ⟨μ, μ1, L, V, ov, one, lo, size, hi⟩ := ray 𝓚 r (fun _ => O) D (fun _ => o) fun _ => g O tame o.over
  replace lo := 𝓚.le_hull_ray r ov one (by positivity) lo
  obtain ⟨size, mem⟩ := size ()
  simp only [self, Pi.mul_apply] at lo hi
  generalize (∏ l ∈ range L, V l ^ 2 ^ l) () = R at *
  refine ⟨_, (size.flow sc t0).mono (by linarith), sharp.flow t0 (Submonoid.closure_induction (Set.forall_mem_range.2 fun t => sharp.flow t.2 tame) sharp.one
    (fun _ _ _ _ => 𝓕.upLow.mul) mem), fun m meter Λ l => ?_⟩
  have a := meter.ruzsa (u := μ) (Λ := K (η / 4) * T ^ 𝓕.d * (C * μ)) (t := Λ / μ) (𝓕.φ.over_flow t size.over) n (by positivity) (by positivity) (by positivity)
  have b := h (η / 4) (by positivity) (by grw [Sizes.tilt_flow' sc N (by positivity) (by positivity), tl, big]) _ (C * μ) size.over (by positivity)
  rw [← 𝓕.φ.hull_flow t, map_mul, 𝓕.φ.flow_flow t0 (by positivity), mul_inv_cancel₀ t0.ne', 𝓕.φ.flow_one, mul_comm N] at b
  rw [div_mul_cancel₀ _ (by positivity), 𝓕.φ.hull_flow, show Λ / μ * (K (η / 4) * T ^ 𝓕.d * (C * μ)) = K (η / 4) * T ^ 𝓕.d * C * Λ by field_simp] at a
  linarith [(le_div_iff₀ (by positivity)).2 lo]

include r

theorem exists_level_prod : ∃ (p : ℕ) (c : ℝ), ∀ Y V : ∀ j, Sys (𝓕 j).F, (∀ j, (Y j).Over (𝓕 j).k ⊤) → (∀ j, (V j).Over (𝓕 j).k ⊤) →
    level k (𝓚.prod V) + ∑ j, level (𝓕 j).k (Y j) ≤ level k (𝓚.prod ((Y ^ p) ^ p)) + ∑ j, level (𝓕 j).k (((Y ^ p * V) ^ p) j) + c := by
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt one_half_pos (1 + Fintype.card J * 2 : ℝ)
  obtain ⟨p, c, a⟩ := exists_amplifies z
  refine ⟨p, c + Fintype.card J * (2 * c), fun Y V y v => ?_⟩
  have o j := (y j).pow p
  have h := 𝓚.hull_prod_le r (O := Y ^ p) (η := 2 * η) (K := fun j => exp (level (𝓕 j).k ((Y j ^ p * V j) ^ p) + c - (level (𝓕 j).k (Y j) - c))) v o (fun _ => exp_pos _)
    (fun j m h Λ l => (ruzsa h (o j) (v j) _ _ l).trans (add_le_add le_rfl (by linarith [a.lo (𝓕 j).stable.rich (y j), a.hi (𝓕 j).stable.rich ((o j).mul (v j))])))
    .one (exp_pos (level k (𝓚.prod (Y ^ p) ^ p) + c))
  rw [mul_one, mul_one, ← exp_sum, ← exp_add, ← above, ← above] at h
  have := level_le r (𝓚.over_prod v) (h.trans (by linarith [a.hi r (𝓚.over_prod (N := Y ^ p) o)]))
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← map_pow] at this
  simp only [Pi.pow_apply, Pi.mul_apply]; linarith

theorem exists_level_le (sharp : ∀ j, (𝓕 j).IsSharp) {R} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) (a : Amplifies (1 / 8) p c) (C : ℝ) : ∃ c', ∀ᶠ t : ℝ in atTop,
    ∀ V : ∀ j, Sys (𝓕 j).F, (∀ j, (𝓕 j).H.Size (V j) (C * t)) → ∃ O : ∀ j, Sys (𝓕 j).F, (∀ j, (𝓕 j).H.Size (O j) 1) ∧ (∀ j, (𝓕 j).𝒯 (O j)) ∧
      ∀ M : Sys Ω, M.Over k ⊤ → level k (𝓚.prod V * M) ≤ level k ((𝓚.prod O * M) ^ p) + 𝓢.D * log t + c' := by
  have w : Systems k late (𝓚.ruler R) := (eventually_all.2 fun j => (R j).bounded.systems).mono fun _ => 𝓚.over_prod
  obtain ⟨δ, δ0, small⟩ := 𝓢.small w (Λ := 32) (by norm_num) one_pos
  obtain ⟨η, η0, few⟩ := exists_pos_mul_lt (a := (1 / 16 : ℝ)) (by norm_num) (Fintype.card J)
  choose s bounded using fun j => (R j).bounded
  choose T T0 K K0 tame using fun j => exists_tame_above (sharp j) η0 (s j + 2 * 1)
  obtain ⟨A, A1, big⟩ := ((eventually_ge_atTop 1).and (eventually_ge_atTop (C / (δ / 3)))).exists
  have lim : Tendsto (fun t : ℝ => (⌈A * t⌉₊ : ℚ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop (by positivity))))
  use c + log (∏ j, K j) + log 32 + 𝓢.D * log (2 * A)
  filter_upwards [lim.eventually (𝓚.bounded_family (fun j => (R j).bounded) (δ / 3) (by positivity)), eventually_ge_atTop 1] with t low t1 V v
  have ceil := And.intro (Nat.le_ceil (A * t)) (Nat.ceil_le_two_mul (a := A * t) (by nlinarith))
  generalize ⌈A * t⌉₊ = τ at low ceil
  have τ0 : 0 < τ := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) ceil.1)
  have τ0' : (0 : ℚ) < τ := by positivity
  have ov := 𝓚.over_prod fun j => (v j).over
  have z := low.mul (M := φ.along (τ : ℚ)⁻¹ fun _ => 𝓚.prod V) <| .of_forall fun n => by
    rw [Flow.along_apply, 𝓚.flow_prod (by positivity)]
    refine 𝓚.tiny_prod (by positivity) fun j => ?_
    have h := (v j).flow (t := ((τ : ℚ)⁻¹ : ℚ)) (𝓕 j).stable.scales (by positivity)
    refine ⟨h.over, (h.le zero_le_one).trans ?_⟩
    push_cast; grw [inv_mul_le_iff₀ (by positivity), ← ceil.1, (div_le_iff₀ (by positivity)).1 big]; linarith
  have up := (𝓢.flow (z.systems.mul w) (Λ := 32) (by norm_num) τ0').trans_le (mul_le_mul_of_nonneg_left (small _ z) (by positivity))
  have sys := (z.systems.mul w).along (φ := φ) τ0'
  simp only [map_mul, φ.along_along_inv τ0', 𝓢.ruler (Λ := 32) (by norm_num), Rat.cast_natCast] at up sys
  obtain ⟨P, κ, -, neg, pos, base⟩ := 𝓢.bases (Set.toFinite {𝓚.ruler R, 𝓚.ruler R * (fun _ => 𝓚.prod V) * φ.along τ (𝓚.ruler R)}).countable
  obtain ⟨Z, negZ, under⟩ := 𝓚.exists_under neg
  have D0 : 0 < (τ : ℝ) ^ 𝓢.D := by positivity
  have lo := eventually_le_hull (c := 7 / 8) (neg.systems.mul w) pos zero_le_one (by rw [(base _ (by simp) w).eq zero_le_one, 𝓢.ruler zero_le_one]; norm_num)
  have hi := eventually_hull_le (Λ := τ ^ 𝓢.D * 32) (c := τ ^ 𝓢.D * 4) (neg.systems.mul sys) pos (by positivity)
    (by grw [(base _ (by simp) sys).eq (by positivity), up]; gcongr; norm_num)
  obtain ⟨n, lo, hi, op, ow, cov, N⟩ := (lo.and <| hi.and <| neg.systems.and <| w.and <| (under (1 / 16) (by norm_num)).and <| eventually_all.2 fun j =>
    (bounded j _ (T0 j)).mul ((negZ j).within (T0 j).le one_pos) (T0 j).le).exists
  choose O size mem le using fun j => tame j _ (N j).1 (N j).2
  refine ⟨O, size, mem, fun M m => ?_⟩
  have κ0 := pos n
  have Kpos : 0 < ∏ j, K j := prod_pos fun j _ => K0 j
  have ow' := φ.over_flow (t := (τ : ℚ)) (by positivity) ow
  set Λ := exp (level k ((𝓚.prod O * M) ^ p) + c) with eΛ
  have h₁ := 𝓚.hull_prod_le r (fun j => (N j).1) (fun j => (size j).over) K0 le m (Λ := Λ) (exp_pos _)
  have h₂ := div_le_div_of_nonneg_right (cov _ (ow.mul m) ((∏ j, K j) * Λ) (by positivity)) (c := (∏ j, K j) * Λ) (by positivity)
  have h₃ := ruzsa (isMeter_hull r m) (op.mul ow) (ov.mul ow') (log (κ n)) (log (τ ^ 𝓢.D * 32 * κ n)) (Λ := (∏ j, K j) * Λ) (by positivity)
  have h₄ := a.hi r ((𝓚.over_prod fun j => (size j).over).mul m)
  rw [show 𝓚.prod (fun j => ((R j).X * Z j) n) = 𝓚.ruler R n * 𝓚.family Z n from map_mul 𝓚.prod _ _] at h₁
  rw [add_div, mul_div_cancel_right₀ _ (by positivity), ← mul_assoc (𝓚.family Z n), mul_comm (𝓚.family Z n), ← mul_assoc (P n), mul_comm _ M] at h₂
  rw [one_mul, ← le_div_iff₀ κ0] at lo
  replace hi : above k (P n * 𝓚.ruler R n * (𝓚.prod V * φ.flow (τ : ℚ) (𝓚.ruler R n))) (log (τ ^ 𝓢.D * 32 * κ n)) ≤ 1 / 8 := by
    rw [above_log (by positivity), div_le_iff₀ (by positivity)]
    simp only [Pi.mul_apply, Flow.along_apply, mul_assoc] at hi ⊢; linarith
  rw [above_log κ0, ← above_log (by positivity), ← mul_assoc M, mul_comm M] at h₃
  grw [level_le r (ov.mul m) ((above_le_mul r (ov.mul m) ow' _).trans (h₃.trans (by simp only [Pi.mul_apply] at lo; unfold above at h₄; linarith)))]
  simp (disch := positivity) only [log_mul, eΛ, log_exp, log_rpow]
  have := mul_le_mul_of_nonneg_left (log_le_log (by positivity) ceil.2) 𝓢.nonneg
  simp (disch := positivity) only [log_mul] at this
  linarith

end FormsAsCovers.Powers.Shtuka
