import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.BoundedUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Prime.Polytope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.HalfBallUnits

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Real Filter Grand NumberField FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders FormsAsCovers.Infinity.Pole FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch
open IsDedekindDomain (HeightOneSpectrum)

variable {P : Type} {n m : ℕ} {ψ : ℝ → ℝ} {V : P → ℝ} {ε : ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero n] {c : P → Chain (base n)}

theorem IsNode.isTamed {B J : Type} {v : B → _} {W} {w : B → J → _} (h : IsNode c v V W w) (fixed : ∀ p, (c p).IsFixed) (K) {b} (m0 : m ≠ 0)
    (divides : FinitePlace.mk (v b) (m : Fld (base n)) < 1) : IsTamed K c {p | ∀ j, 0 < (c p).val (w b j)} := fun o large => by
  obtain ⟨⟨R, ratio⟩, ⟨r, r0, multiple⟩, a, leg⟩ := And.intro h.ratio (And.intro (exists_multiple m0 divides) (exists_legUnit (v b)))
  obtain ⟨C, C0, bound⟩ := large.nodes (v b) (log R)
  refine ⟨C • (margin _ m + a), fun p on => ?_⟩
  obtain ⟨fin, -, j, le⟩ := h.inside b on
  obtain ⟨x, y⟩ := ratio b p on fin
  have z := (on j).trans_le le; have z' := ((c p).fieldMirror.zFin_nonneg (v b)).lt_of_ne' (right_ne_zero_of_mul (z.trans_le x).ne')
  have first := (mul_pos r0 z).trans_le (multiple (fixed p)).1; have τ0 := theta_nonneg (rank_eq K.f).le (fixed p) fin
  have second : 0 < (c p).mirror.zp m := by simpa using (mul_pos r0 z').trans_le (multiple (fixed p).isFixed_fieldMirror).1
  rw [map_smul, map_add, margin_eq fin, leg (fixed p) fin.1, add_right_comm, smul_eq_mul]
  exact ⟨by positivity, bound (fixed p) z z' (abs_le'.2 ⟨log_le_log (by positivity) ((div_le_iff₀ z).2 y),
    by rw [← log_inv, inv_div]; exact log_le_log (by positivity) ((div_le_iff₀ z').2 x)⟩) first second⟩

theorem exists_curve [Limit.Divisors P] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {N o r η} {pr : P → Pair n} {A : Exact.TubeFamily N pr r} (band : A.IsBand o ψ V) (bell : Near.IsBell η ψ)
    (m0 : m ≠ 0) (pos : 0 < ε) : ∃ (I : Type) (_ : Fintype I) (i₀ : I) (g : I → Exponent (base n)), (∀ p, (∀ i, 0 < (pr p).det.val (g i)) → (pr p).det.val (g i₀) ≤ V p) ∧
      ∃ k ≥ (0 : ℝ), ∃ t ≥ (0 : ℝ), ∀ ⦃v p⦄, 0 < level (pr · |>.det) V m ε p → 0 < (pr p).det.zFin v → 0 < (pr p).det.zp m → ∀ i, V p ≤ k * (t * (pr p).det.zp m + (pr p).det.val (g i)) := by
  obtain ⟨y, global⟩ := Radial.exists_global hi two band bell pos
  obtain ⟨⟨I, _, i₀, g, k, k0, on, low, -⟩, M, prime, M0⟩ := And.intro global.exists_units ((global.prime m m0).and (eventually_ge_atTop 0)).exists
  obtain ⟨D, D0, below⟩ := exists_le_profile (d := base n) (show base n = 2 from two).le bell.smooth.continuous bell.compact
  refine ⟨I, ‹_›, i₀, g, on, D * k, by positivity, M / k + ∑ a ∈ {N, A.d}, (a : ℝ), by positivity, fun v p deep z above i => ?_⟩
  obtain ⟨deep, V0⟩ := max_lt_iff.1 (sub_pos.1 deep)
  obtain ⟨fin, W, le, sum⟩ := finite_of_pos band V0 z
  grw [← le, hasSum_le (fun σ => (mul_le_mul_of_nonneg_left (le_of_abs_le (below σ)) (graph_nonneg ..)).trans_eq (by rw [sub_zero, mul_left_comm])) sum
    ((hasSum_thetaUnit (pr p).det_fixed fin 0).mul_left D), prime p above V0 (by rw [add_assoc, ← margin_eq fin]; exact deep.le), low i, fin.1, fin.2,
    Finset.sum_le_sum (g := fun a : ℕ => a * (pr p).det.zp m) fun a _ => show (pr p).det.zp a ≤ _ from max_le ((eq_or_ne a 0).elim
      (fun e => by simp [e, Chain.anomaly, Chain.shrink]) fun ne => (anomaly_le above ne).trans (by linarith)) (by positivity), ← Finset.sum_mul]
  exact le_of_eq (by field_simp; ring)

variable [Subsingleton (InfinitePlace (Fld n))] (v : HeightOneSpectrum (𝓞 (Fld (base n))))

theorem exists_leg : ∃ a : Exponent (base n), IsFast a ∧ ∃ κ > (0 : ℝ), ∀ ⦃c : Chain (base n)⦄, c.IsFixed → (c.val a)⁺ = κ * c.zFin v := by
  obtain ⟨a, b, eq, -, span, val⟩ := exists_generator (n := base n) (v := v)
  obtain ⟨w⟩ : Nonempty (InfinitePlace (Fld (base n))) := inferInstance
  have : Subsingleton (InfinitePlace (Fld (base n))) := ‹_›
  have pos := log_pos (x := w b.1) <| not_le.1 fun l => by
    have k := NumberField.HeightOneSpectrum.one_lt_absNorm v; have := pow_le_one₀ (n := w.mult) (apply_nonneg ..) l
    rw [← Fintype.prod_subsingleton (fun w : InfinitePlace (Fld (base n)) => w b.1 ^ w.mult) w, InfinitePlace.prod_eq_abs_norm, eq, ← Algebra.coe_norm_int] at this
    rw [span, Ideal.absNorm_span_singleton] at k
    norm_cast at this; grind
  have ℓ := step_pos (v := v)
  have key {c : Chain (base n)} (fixed : c.IsFixed) : letI x := c.val ((log (w b.1))⁻¹ • anomalyExponent b); x⁻ = c.z ∧ x⁺ = (log (w b.1))⁻¹ * step v * c.zFin v := by
    rw [show c.val ((log (w b.1))⁻¹ • anomalyExponent b) = (log (w b.1))⁻¹ * c.val (anomalyExponent b) from map_smul c.G .., val_anomalyExponent]
    obtain z | z := c.z_nonneg.eq_or_lt
    · have := c.zFin_nonneg v
      rw [val fixed z.symm, negPart_eq_zero.2 (by positivity), posPart_eq_self.2 (by positivity)]; exact ⟨z, by ring⟩
    rw [fixed.fieldAnomaly_of_z_pos z, Subsingleton.elim c.place w, mul_neg, mul_comm c.z, inv_mul_cancel_left₀ pos.ne', c.zFin_of_z_pos z]; simp [z.le]
  exact ⟨_, fun _ f => (key f).1, _, by positivity, fun _ f => (key f).2⟩

def legOver : Exponent (base n) := (exists_leg v).choose

theorem legOver_spec : IsFast (legOver v) ∧ ∃ κ > (0 : ℝ), ∀ ⦃c : Chain (base n)⦄, c.IsFixed → (c.val (legOver v))⁺ = κ * c.zFin v := (exists_leg v).choose_spec

variable (c V m ε) in
def primePoint : P → ℝ := level c V m ε ⊓ fun p => (c p).val (legOver v)

theorem exists_primePoints (fixed : ∀ p, (c p).IsFixed) (m0 : m ≠ 0) : ∃ (𝒱 : Finset _) (k : ℕ), (∀ v ∈ 𝒱, FinitePlace.mk v (m : Fld (base n)) < 1) ∧ ∀ ε ≥ (0 : ℝ),
    V ⊓ (c · |>.anomaly m) ≤ k • ∑ v ∈ 𝒱, (primePoint m V ε c v)⁺ + ε • (fun p => (c p).G (margin _ m))⁺ := by
  have finite : {v | FinitePlace.mk v (m : Fld (base n)) < 1}.Finite :=
    (Set.Finite.preimage (fun _ _ _ _ => FinitePlace.mk_eq_iff.1) (FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.2 m0))).subset fun _ l => ne_of_lt (α := ℝ) l
  choose κ κ0 zeros using fun v => (legOver_spec (n := n) v).2
  obtain ⟨k, k1, big⟩ := ((eventually_ge_atTop 1).and (finite.eventually_all.2 fun v _ =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const (κ0 v)).eventually_ge_atTop (-log (FinitePlace.mk v (m : Fld (base n)))))).exists
  refine ⟨finite.toFinset, k, fun _ => finite.mem_toFinset.1, fun ε ε0 p => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.posPart_apply, Pi.inf_apply, nsmul_eq_mul _ (_ : ℝ), smul_eq_mul]
  obtain off | on := le_or_gt ((c p).anomaly m) 0
  · exact min_le_of_right_le (off.trans (by positivity))
  have eq := (max_eq_left on.le).symm.trans (Horoball.primeOrder_eq_neg_mul_log (fixed p) ((c p).z_nonneg.eq_of_not_lt' fun z => (lt_max_of_lt_left on).ne' ((c p).zp_eq_zero_of_z_pos z m)) m0)
  have z := (c p).zFin_nonneg (c p).prime
  have mem : FinitePlace.mk (c p).prime (m : Fld (base n)) < 1 := not_le.1 fun l => by linarith [mul_nonneg z (log_nonneg l)]
  grw [← Finset.single_le_sum (fun v _ => posPart_nonneg (primePoint m V ε c v p)) (finite.mem_toFinset.2 mem), primePoint, Pi.inf_apply]
  obtain e | e := min_choice (level c V m ε p) ((c p).val (legOver (c p).prime)) <;> rw [e]
  · grw [min_le_left, ← k1, ← le_posPart (level ..)]; simp [level, posPart_def, mul_max_of_nonneg _ _ ε0]
  grw [min_le_right, zeros _ (fixed p), ← mul_assoc, ← big _ mem, ← posPart_nonneg]; linarith

end FormsAsCovers.Summit.Far.Boxes
