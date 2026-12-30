import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.BandUnits
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.BandPoles

noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open Grand Grand.Limit NumberField FormsAsCovers.Infinity.Pole Real FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders
open scoped SchwartzMap

variable {n : ℕ} {P : Type} [Divisors P] {F G : 𝓢(Euc (Fin n), ℝ)}

theorem exists_rapid [NeZero n] (p : IsPair F G) (a : F 0 = 0) (b : G 0 = 0) (K : ℕ) : ∃ C ≥ 0, ∀ σ O, |theta F σ O| ≤ C * exp (-K * |σ|) := by
  have one {F : 𝓢(Euc (Fin n), ℝ)} (z : F 0 = 0) (K : ℕ) : ∀ᶠ C in Filter.atTop, ∀ σ ≤ 0, ∀ O, |theta F σ O| ≤ C * exp (K * σ) := let ⟨u, s, l⟩ := Wild.exists_terms z K 0
    (Filter.eventually_ge_atTop (∑' v, u v)).mono fun _ k σ m O => (tsum_of_norm_bounded (s.hasSum.mul_right _) (l σ m O)).trans (by gcongr)
  obtain ⟨C, C0, x, y⟩ := ((Filter.eventually_ge_atTop 0).and ((one a K).and (one b (K + 1)))).exists
  refine ⟨C, C0, fun σ O => (le_total σ 0).elim (fun l => by simpa [abs_of_nonpos l] using x σ l O) fun l => ?_⟩
  grw [p.theta_eq, abs_mul, y _ (neg_nonpos.2 l), abs_exp, mul_left_comm, ← exp_add, abs_of_nonneg l]; exact le_of_eq (by push_cast; ring_nf)

variable [HasField n]

def capped (c : P → Chain n) : AddSubmonoid (P → ℝ) where
  carrier := {D | ∃ L, IsConvex L ∧ (∀ p, IsFinite (c p) → L p + D p ≤ 0) ∧ ∃ C, ∀ p, IsQuaternion (c p) → L p ≤ C * ((c p).z + (c p).mirror.z)}
  zero_mem' := ⟨0, Divisors.unit_mem (zero_mem _), by simp, 0, by simp⟩
  add_mem' := fun ⟨_, a, b, C, l⟩ ⟨_, x, y, D, k⟩ => ⟨_, Divisors.add_mem a x, fun p h => by dsimp; linarith [b p h, y p h], C + D, fun p h => by dsimp; linarith [l p h, k p h]⟩

def IsCapped {P : Type} (c : P → Chain n) (u : P → ℝ) : Prop := ∀ {Q : Type} [Divisors Q] (ι : Q → P), IsChains (c ∘ ι) → |u ∘ ι| ∈ capped (c ∘ ι)

variable {c : P → Chain n} {D E u : P → ℝ}

theorem capped_of_le (h : D ∈ capped c) (l : ∀ p, IsFinite (c p) → E p ≤ D p) : E ∈ capped c := Exists.imp (fun _ => .imp_right <| .imp_left fun k p z => by grw [l p z, k p z]) h

theorem capped_unit (m : u ∈ Divisors.units P) (C) (l : ∀ p, IsQuaternion (c p) → -u p ≤ C * ((c p).z + (c p).mirror.z)) : u ∈ capped c :=
  ⟨-u, Divisors.unit_mem (neg_mem m), by simp, C, l⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)] [NeZero n] (two : n = 2) (k : IsChains c)
include two k

theorem exists_abs_mem_capped_of_exp_decay : ∃ K : ℕ, ∀ ⦃u : P → ℝ⦄ ⦃C⦄, 0 ≤ C → (∀ p, IsFinite (c p) → ∃ θ : ℝ → ℝ, HasSum (fun σ => graph (c p) σ * θ σ) (u p) ∧ ∀ σ, |θ σ| ≤ C * exp (-K * |σ|)) →
    |u| ∈ capped c := by
  obtain ⟨j, B, bound⟩ := k.bound
  obtain ⟨A, A0, (gauge : ∀ t, (thetaUnit n t).val.gauge j ≤ A * exp (2 * j * |t|))⟩ :=
    (IsPair.gauge_le (F := seedMap n) (G := seedMap n) (by simpa using isPair_seed) (by simp) (by simp) j).imp fun _ => And.imp_right (· · (.refl ..))
  obtain ⟨M, M0, order⟩ := exists_isOrder_theta two
  obtain ⟨a, a0, low⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_forall_le' (decays_profile (d := n) 0).choose_spec.continuous.continuousOn fun σ _ => profile_pos two.le σ
  obtain ⟨K, eK⟩ : ∃ K : ℕ, (K : ℝ) = 2 * j + 17 := ⟨2 * j + 17, by simp⟩
  refine ⟨K, fun u C C0 h => ?_⟩
  obtain ⟨w, w0, ew⟩ : ∃ w : ℤ → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ t, w t = C * exp K / a * exp (-K * |(t : ℝ)|) := ⟨_, fun _ => by positivity, fun _ => rfl⟩
  have sum {b : ℝ} (l : b < K) (x) : Summable fun t : ℤ => w t * (x * exp (b * |(t : ℝ)|)) := by
    have s := summable_exp_nat_mul_iff.2 (sub_neg.2 l)
    exact ((Summable.of_nat_of_neg (f := fun t : ℤ => exp (|(t : ℝ)| * (b - K))) (by simpa using s) (by simpa using s)).mul_left (C * exp K / a * x)).congr fun t => by
      rw [ew, mul_mul_mul_comm, ← exp_add]; ring_nf
  have size (t : ℤ) : SizeLE (fun p => -w t * (c p).G (thetaUnit n t)) (w t * (|B| * A * exp (2 * j * |(t : ℝ)|))) := fun p => by
    have := w0 t; have := Divisors.majorant_pos p; have := Test.gauge_nonneg (thetaUnit n t).val j
    grw [norm_mul, norm_neg, norm_of_nonneg (w0 t), norm_eq_abs, bound, le_abs_self B, gauge]; exact le_of_eq (by ring)
  have first := sum (b := 2 * j) (by linarith) (|B| * A)
  have total p := ((first.mul_right _).of_norm_bounded fun t => size t p).hasSum
  refine ⟨_, IsConvex.tsum (f := fun (t : ℤ) p => -w t * (c p).G (thetaUnit n t)) (fun t => Divisors.unit_mem (Submodule.smul_mem _ (-w t) (k.unit _))) size first,
    fun p z => ?_, _, fun p q => hasSum_le (fun t => ?_) (total p)
    ((sum (b := 16) (by linarith [j.cast_nonneg (α := ℝ)]) M).hasSum.mul_right _)⟩
  swap
  · have := (abs_le.1 ((order t _ (k.fixed p)).pole q)).1; rw [Chain.val_apply] at this
    linarith [mul_le_mul_of_nonneg_left this (w0 t), mul_nonneg (w0 t) (mul_nonneg (depth_nonneg (c p)) (profile_pos two.le (spot (c p) - t)).le)]
  obtain ⟨θ, band, decay⟩ := h p z
  have each (t : ℤ) := (((order t _ (k.fixed p)).finite z).mul_left (w t))
  have pos (t : ℤ) σ : 0 ≤ w t * (graph (c p) σ * profile n (σ - t)) := mul_nonneg (w0 t) (mul_nonneg (graph_nonneg ..) (profile_pos two.le _).le)
  replace total := (total p).neg; simp only [neg_mul, neg_neg, Chain.val_apply] at total each ⊢
  refine le_neg_iff_add_nonpos_left.1 (le_of_tendsto' (Filter.Tendsto.abs band) fun I => ?_)
  refine ((I.abs_sum_le_sum_abs _).trans ?_).trans ((Finset.sum_le_sum fun t _ => sum_le_hasSum I (fun σ _ => pos t σ) (each t)).trans
    (sum_le_hasSum (I.image Int.floor) (fun t _ => (each t).nonneg (pos t)) total))
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ m => le_trans ?_ (Finset.single_le_sum (fun t _ => pos t σ) (Finset.mem_image_of_mem _ m))
  have := graph_nonneg (c p) σ; have := w0 ⌊σ⌋
  grw [abs_mul, abs_of_nonneg (graph_nonneg ..), decay, ← low (σ - ⌊σ⌋) ⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩, ew,
    show -K * |σ| ≤ K + -K * |(⌊σ⌋ : ℝ)| by
      linarith [mul_le_mul_of_nonneg_left (show |(⌊σ⌋ : ℝ)| ≤ |σ| + 1 by have a := Int.floor_le σ; have b := Int.lt_floor_add_one σ; clear * - a b; grind) K.cast_nonneg], exp_add]
  exact le_of_eq (by field_simp)

theorem abs_mem_capped_of_rapid_decay (h : ∀ K : ℕ, ∃ C ≥ 0, ∀ p, IsFinite (c p) → ∃ θ : ℝ → ℝ, HasSum (fun σ => graph (c p) σ * θ σ) (u p) ∧ ∀ σ, |θ σ| ≤ C * exp (-K * |σ|)) : |u| ∈ capped c :=
  let ⟨K, main⟩ := exists_abs_mem_capped_of_exp_decay two k; let ⟨_, p, h⟩ := h K; main p h

theorem capped_pair (p : IsPair F G) (a : F 0 = 0) (b : G 0 = 0) : |fun q => (c q).G (squareFrame n • Test.cell F 0 1)| ∈ capped c := abs_mem_capped_of_rapid_decay two k fun K =>
  (exists_rapid p a b K).imp fun _ => .imp_right fun l q z => ⟨_, hasSum_graph (k.fixed q) z p a b, (l · _)⟩

end FormsAsCovers.Summit.Far.Scales
