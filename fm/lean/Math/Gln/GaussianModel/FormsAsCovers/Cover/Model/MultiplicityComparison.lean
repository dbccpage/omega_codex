import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Ruzsa

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology FormsAsCovers.Powers
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {a b t u v v' Λ ε : ℝ}

@[simp] theorem sysMap_id (X : Sys Ω) : sysMap (.id _) X = X := X.sys_source

variable [Complete Ω]

theorem ruzsa (r : k.Rich) {S X V : Sys Ω} {κ μ : ℝ} (o : S.Over k ⊤) (x : X.Over k ⊤) (y : V.Over k ⊤) (p : 0 < κ) (q : 0 < μ) (a0 : 0 < a) (t0 : 0 < t) (u0 : 0 < u)
    (v0 : 0 ≤ v) (l : v ≤ Λ) (big : t * v ≤ (S * V).hull k (t * Λ * μ) / μ) :
    (X.hull k (u * κ) / κ - (S * X).hull k (a * μ) / μ / t) / u * ((S * V).hull k (t * Λ * μ) / μ - t * v) ≤
      t * ((X * V).hull k (Λ * κ) / κ - (X * V).hull k (v * κ) / κ) + t * Λ * ((S * X).hull k (a * μ) / μ / a) := by
  obtain ⟨s, lo, hi⟩ := (isReadingFunction_hull (σ := .id Ω) id r r o).exists_share (t := t * μ / κ) x y (mul_pos a0 q) (by positivity) (mul_nonneg v0 p.le)
    (mul_le_mul_of_nonneg_right l p.le)
  have un (y : ℝ) : t * μ / κ * (y * κ) = t * y * μ := by field_simp
  specialize lo (u * κ) (by positivity)
  simp only [un, sysMap_id, mul_comm _ S] at lo hi
  refine (mul_le_mul_of_nonneg_right (c := s) ?_ (sub_nonneg.2 big)).trans ?_
  · grw [lo]; generalize Sys.hull _ k (a * μ) = B; exact le_of_eq (by field)
  generalize (X * V).hull k (Λ * κ) = A, (X * V).hull k (v * κ) = A', Sys.hull _ k (a * μ) = B, Sys.hull _ k (t * Λ * μ) = C at hi ⊢
  convert div_le_div_of_nonneg_right hi q.le using 1 <;> field

variable {φ : Scaling k} {H H' : Count.Sizes k} {I : Type} {𝒰 : Ultrafilter I} {d : ℕ} {W Y : I → Sys Ω}

structure Common (𝓢 : Stable φ H 𝒰 d) (𝓢' : Stable φ H' 𝒰 d) (W : I → Sys Ω) (v v' : ℝ) : Prop where
  le : H ⊆ H'
  bounded : H'.Bounded 𝒰 W
  pos : 0 < v
  pos' : 0 < v'
  eq : ∀ Λ ≥ 0, 𝓢.hull W Λ = min v Λ
  eq' : ∀ Λ ≥ 0, 𝓢'.hull W Λ = min v' Λ

namespace Common
variable {𝓢 : Stable φ H 𝒰 d} {𝓢' : Stable φ H' 𝒰 d} (h : Common 𝓢 𝓢' W v v')
include h

theorem dyadic (j : ℤ) : Common 𝓢 𝓢' (φ.dyadic W j) ((2 ^ j) ^ d * v) ((2 ^ j) ^ d * v') :=
  ⟨h.le, h.bounded.flow 𝓢'.scales (by positivity), mul_pos (by positivity) h.pos, mul_pos (by positivity) h.pos',
    fun _ => 𝓢.hull_dyadic_min h.bounded.systems h.eq j, fun _ => 𝓢'.hull_dyadic_min h.bounded.systems h.eq' j⟩

protected theorem ruzsa (y : Systems k 𝒰 Y) (a0 : 0 < a) (t0 : 0 < t) (u0 : 0 < u) (e : t * Λ = v) (l : v' < Λ) :
    (𝓢'.hull Y u - 𝓢.hull Y a / t) / u * (v - t * v') ≤ t * (𝓢'.hull (Y * W) Λ - 𝓢'.hull (Y * W) v') + v * (𝓢.hull Y a / a) := by
  have w := h.bounded.systems
  obtain ⟨P, κ, r, r'⟩ := 𝓢'.exists_reads₂ y (y.mul w)
  obtain ⟨S, μ, s, s'⟩ := 𝓢.exists_reads₂ r.systems w
  have A := s.tendsto a0.le
  have B := s'.tendsto h.pos.le
  rw [𝓢.hull_negligible (r.negligible.subset h.le) y a0.le] at A
  rw [h.eq _ h.pos.le, min_self] at B
  refine le_of_tendsto_of_tendsto ((((r.tendsto u0.le).sub (A.div_const t)).div_const u).mul (B.sub_const _))
    ((((r'.tendsto (h.pos'.trans l).le).sub (r'.tendsto h.pos'.le)).const_mul t).add ((A.div_const a).const_mul v)) ?_
  subst e
  filter_upwards [s.negligible.systems, r.systems, w, B.eventually_const_le (mul_lt_mul_of_pos_left l t0)] with n o x y big
  rw [Pi.mul_apply Y, ← mul_assoc (P n)]
  exact ruzsa 𝓢.rich o x y (r.pos n) (s.pos n) a0 t0 u0 h.pos'.le l.le big

theorem eventually_lt (b0 : 0 < b) (u0 : 0 < u) (lt : b / u < v / v') : ∀ᶠ a in atTop, ∀ Y, H'.Bounded 𝒰 Y → u ≤ 𝓢'.hull Y u → b < 𝓢.hull Y a := by
  obtain ⟨t, lo, hi⟩ := exists_between lt
  have t0 : 0 < t := lo.trans' (by positivity)
  have v0 := h.pos
  have gap := sub_pos.2 ((lt_div_iff₀ h.pos').1 hi)
  have pos := mul_pos (div_pos (sub_pos.2 ((div_lt_comm₀ u0 t0).1 lo)) u0) gap
  filter_upwards [eventually_gt_atTop 0, ((tendsto_id.const_div_atTop b).const_mul v).eventually_lt_const ((mul_zero v).trans_lt pos)] with a a0 small Y y full
  refine not_le.1 fun few => small.not_ge ?_
  have l := (lt_div_comm₀ t0 h.pos').1 hi
  have lim {Λ} (l : v' ≤ Λ) : Tendsto (fun j => 𝓢'.hull (φ.dyadic Y j * W) Λ) atBot (𝓝 v') := by
    simpa only [h.eq' _ (h.pos'.le.trans l), min_eq_left l] using 𝓢'.tendsto_hull_dyadic y h.bounded.systems (h.pos'.le.trans l)
  refine (ge_of_tendsto' ((((lim l.le).sub (lim le_rfl)).const_mul t).add_const (v * (b / a))) fun j => ?_).trans_eq (by simp)
  have q : (0 : ℝ) < (2 ^ j) ^ d := by positivity
  have := h.ruzsa (y.systems.dyadic φ j) (mul_pos q a0) t0 (mul_pos q u0) (mul_div_cancel₀ v t0.ne') l
  rw [𝓢.hull_dyadic y.systems j a0.le, 𝓢'.hull_dyadic y.systems j u0.le, mul_div_mul_left _ _ q.ne', mul_div_assoc, ← mul_sub, mul_div_mul_left _ _ q.ne'] at this
  exact le_trans (by gcongr) (this.trans (by gcongr))

theorem exists_small (l : 0 ≤ Λ) (e : 0 < ε) : ∃ δ > 0, ∀ N, H'.Bounded 𝒰 N → H.Within 𝒰 N 1 δ → 𝓢'.hull (N * W) Λ ≤ v' + 2 * ε := by
  have v0 := h.pos
  have u0 := add_pos h.pos' e
  obtain ⟨b, lo, hi⟩ := exists_between ((div_lt_iff₀ u0).1 (div_lt_div_of_pos_left v0 h.pos' (lt_add_of_pos_right v' e)))
  obtain ⟨a, le, big⟩ := ((eventually_ge_atTop v).and (h.eventually_lt (v0.trans lo) u0 ((div_lt_iff₀ u0).2 hi))).exists
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt e Λ
  have w := h.bounded.systems
  refine (𝓢.small w (v0.le.trans le) (mul_pos η0 (sub_pos.2 lo))).imp fun δ => .imp_right fun small N x within => ?_
  have m := x.mul h.bounded
  obtain ⟨P, κ, base⟩ := 𝓢'.exists_base fun _ : Unit => m.systems
  specialize base ()
  have all := base.negligible.bounded.mul m
  obtain ⟨Y, σ, ⟨σ0, -⟩, sub, share, corank, top⟩ := exists_minimisers all.systems base.pos u0.le
  rw [base.eq u0.le] at corank
  have few : σ ≤ η := not_lt.1 fun lt => by
    have y := all.part (.of_tendsto all.systems sub share (η0.trans lt))
    have := 𝓢.hull_sub_le all.systems η0 (Y := Y) (by
      filter_upwards [sub, all.systems, share.eventually_const_le lt] with n s o l using ⟨s, (le_div_iff₀ o.pos).1 l⟩) v0.le le
    have neg := base.negligible.subset h.le
    grw [𝓢.hull_negligible neg m.systems v0.le, 𝓢.hull_negligible neg m.systems (v0.le.trans le), small N within, 𝓢.hull_le y.systems v0.le,
      ← 𝓢.hull_le_mul_left w x.systems v0.le, h.eq _ v0.le, h.eq _ (v0.le.trans le), min_self, min_eq_left le] at this
    nlinarith [big Y y (base.le_hull m sub share corank (η0.trans lt) u0.le)]
  specialize top Λ l
  rw [base.eq l, base.eq u0.le] at top
  nlinarith [𝓢'.hull_le m.systems u0.le]

end Common
end FormsAsCovers.Cover.Model
