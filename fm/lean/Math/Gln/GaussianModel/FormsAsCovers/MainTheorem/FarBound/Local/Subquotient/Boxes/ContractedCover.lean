import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.FlatBand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.SurfaceBundle

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Grand Grand.Limit NumberField FormsAsCovers.Infinity FormsAsCovers.Infinity.Pole FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders Wild.Base Scales

variable {n N d : ℕ} [HasField n] {P Q : Type} {c : P → Chain n}

theorem Cross.Shares.exists_holds [Meets 1 P] {M : Model P 2} {Y : M.Over} {ι : Q → P} {π : Pencils Y} (h : π.Over ι) (finite : ∀ p, p ∈ Set.range ι ↔ IsFinite (c p)) {e f}
    {R : Cross (surface Y ⊤) f} {X : Cross (surface Y ⊤) e} (s : R.Shares X) (cap : R.A ∈ capped c) (fast : ∃ t : ℕ, f ≤ t • (π.u⁺ + π.v⁺))
    (nil : ∃ k : ℕ, ∀ p, 0 < R.U p → 0 < R.z p → R.z p + k * max (π.u p) (π.v p) ≤ 0)
    (other : ∃ k : ℝ, ∀ p, 0 < X.U p → 0 < X.z p → IsFinite (c p) ∨ IsQuaternion (c p) ∧ π.A p ≤ k * X.z p ∧ (c p).z + (c p).mirror.z ≤ k * X.z p) :
    ∃ D x y A a b z E a' b' z', (h.wider (D := D) x y).Holds (R.more (A := A) a b z) ∧ (R.more a b z).Shares (X.more (A := E) a' b' z') := by
  obtain ⟨⟨L, cv, low, C, pole⟩, ⟨j, nil⟩, ⟨k, other⟩, t, le⟩ := And.intro cap (And.intro nil (And.intro other s.le))
  have x := Divisors.add_mem cv R.mem; have y q : (L + R.A) (ι q) ≤ 0 := low _ ((finite _).1 ⟨q, rfl⟩)
  have node {p} (a b) : max (π.u p) (π.v p) < 0 := neg_of_mul_neg_right (by linarith [nil p a b]) (j.cast_nonneg (α := ℝ))
  have ⟨a, b⟩ := (h.wider x y).chart
  have z p i o := ((max_lt_iff.1 (node i o)).elim ((h.wider x y).node p)).antisymm (b p)
  obtain ⟨m, big⟩ := exists_nat_ge (k ⊔ (|C| * k + t))
  obtain ⟨E, a', b', z', shares⟩ := s.more a b z m fun p i o => by
    obtain fin | ⟨q, first, second⟩ := other p i o
    · obtain ⟨q, rfl⟩ := (finite p).2 fin; exact (max_le (h.poles q) (y q)).trans (by positivity)
    have zero : X.A p = 0 := by have e := congrFun X.apart p; dsimp at e; clear * - e i o; grind
    have := (c p).z_nonneg; have := (c p).mirror.z_nonneg
    grw [← big, max_mul_of_nonneg _ _ o.le]
    exact max_le_max first (by grw [Pi.add_apply, pole p q, le p, le_abs_self C, second]; simp [zero, add_mul, mul_assoc])
  refine ⟨_, x, y, _, a, b, z, E, a', b', z', ⟨⟨1, (le_add_of_nonneg_left R.nonneg).trans (one_nsmul _).ge⟩, 
    let ⟨⟨s, a⟩, t, b⟩ := And.intro fast (h.wider x y).poles; ⟨s * t, a.trans ((nsmul_le_nsmul_right b s).trans (mul_smul ..).ge)⟩,
    ⟨L, cv, 2, (add_assoc ..).ge.trans ((add_le_add le_sup_right le_rfl).trans (two_nsmul _).ge)⟩, j, fun p => ?_⟩, shares⟩
  obtain off | on := le_or_gt (min (R.U p) (R.z p)) 0
  · exact add_nonpos off (mul_nonpos_of_nonneg_of_nonpos j.cast_nonneg (min_le_right ..))
  exact le_trans (add_le_add (min_le_right ..) (mul_le_mul_of_nonneg_left (min_le_left ..) j.cast_nonneg)) ((lt_min_iff.1 on).elim (nil p))

open Real

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)] [NeZero n] [Divisors P] {ψ : ℝ → ℝ} {M : ℝ} {V : P → ℝ}

theorem capped_fibre (k : IsChains c) (m : ℕ) : (c · |>.zp m) ∈ capped c := capped_of_le (capped_unit (u := (c · |>.anomaly m)) (k.unit _) (log m) fun p ⟨_, _, b⟩ => by
  obtain ⟨_, _, b⟩ := b
  obtain rfl | o := eq_or_ne m 0
  · simp [Chain.anomaly, Chain.shrink]
  rw [b.anomaly_eq (Nat.cast_ne_zero.2 o), Rat.cast_natCast]; linarith [mul_nonneg (log_natCast_nonneg m) (c p).mirror.z_nonneg]) fun _ z => (zp_eq_anomaly_of_z_eq_zero z.1 m).le

variable (h : True.Base.IsStrict c ψ N d M V) (ψ0 : 0 ≤ ψ)
include h ψ0

theorem capped_poles (k : IsChains c) : V⁻ ∈ capped c := capped_of_le (add_mem (capped_fibre k N) (capped_fibre k d)) fun p z => by
  have := ((h.order.choose_spec.2 p).finite z).nonneg fun σ => mul_nonneg (graph_nonneg ..) (ψ0 σ)
  rw [z.1, z.2] at this
  apply max_le <;> dsimp <;> linarith [(c p).fibreWeight_nonneg N, (c p).fibreWeight_nonneg d]

theorem exists_legs (k : IsChains c) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1) (v) : ∃ t : ℕ, ∀ p, IsFinite (c p) → 0 < (c p).zFin v → t * (c p).zFin v < V p →
    4 * (c p).zFin v ≤ 5 * (c p).fieldMirror.zFin v ∧ 4 * (c p).fieldMirror.zFin v ≤ 5 * (c p).zFin v := by
  obtain ⟨A, single⟩ := (Wild.eventually_single (n := n) (exp_pos 1).le).exists
  obtain ⟨t, big⟩ := exists_nat_ge (A * step v)
  refine ⟨t, fun p fin z deep => ?_⟩
  obtain ⟨W, sum, le⟩ : ∃ W, HasSum (fun σ => graph (c p) σ * ψ σ) W ∧ 4 * V p ≤ W :=
    ⟨_, (h.order.choose_spec.2 p).finite fin, by rw [fin.1, fin.2]; linarith [(c p).fibreWeight_nonneg N, (c p).fibreWeight_nonneg d]⟩
  have V0 : 0 < V p := lt_of_le_of_lt (by positivity) deep
  have z' : 0 < (c p).fieldMirror.zFin v := (Chain.zFin_nonneg ..).lt_of_ne' fun e => by
    have zero σ : graph (c p) σ = 0 := by_contra fun ne => (mul_pos z (step_pos (v := v))).ne (by
      simpa only [e, zero_mul, mul_zero] using (graph_mass (k.fixed p) ne v).2 (min_lt_of_right_lt (by simpa [e] using (graph_nonneg ..).lt_of_ne' ne)))
    linarith [sum.unique (by simpa only [zero, zero_mul] using hasSum_zero : HasSum _ (0 : ℝ))]
  have := abs_le.1 (near (log ((c p).fieldMirror.zFin v / (c p).zFin v)) fun e => by
    have := le_of_abs_le (single (k.fixed p) z z' sum fun σ => by
      rw [abs_of_nonneg (ψ0 σ), ← exp_add]; exact (eq_or_ne (ψ σ) 0).elim (·.trans_le (exp_pos _).le) fun ne => (one σ).trans (one_le_exp (by linarith [near σ ne])))
    rw [e] at this; linarith [mul_le_mul_of_nonneg_right big z.le])
  have a := (one_sub_inv_le_log_of_pos (div_pos z' z)).trans this.2; have b := this.1.trans (log_le_sub_one_of_pos (div_pos z' z))
  field_simp at a b; constructor <;> linarith

end FormsAsCovers.Summit.Far.Boxes
