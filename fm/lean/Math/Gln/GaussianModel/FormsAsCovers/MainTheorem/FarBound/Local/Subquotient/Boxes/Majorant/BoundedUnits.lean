import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.ContractedCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.Main

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Real Grand Grand.Limit NumberField FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch FormsAsCovers.Infinity.Pole Scales

variable {P Q : Type} {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero n]

set_option maxHeartbeats 500000 in
theorem capped_val [Divisors P] [RankOne n] {c : P → Chain n} (two : n = 2) (k : IsChains c) (φ : Exponent n) : |fun p => (c p).val φ| ∈ capped c := by
  have pole (c : Chain n) {m : ℕ} (z : m ≠ 0) : -c.anomaly m ≤ log m * c.z := by
    obtain s | ⟨_, _, _, _, b⟩ := c.sharp_or_blurred
    · exact (neg_nonpos.2 (s.anomaly_nonneg z)).trans (mul_nonneg (log_natCast_nonneg m) c.z_nonneg)
    rw [b.anomaly_eq (Nat.cast_ne_zero.2 z), Rat.cast_natCast, neg_neg, mul_comm]
  have one (K : ℕ) (φ : Exponent n) : ∃ C ≥ 0, ∃ D ∈ capped c, 0 ≤ D ∧ ∀ p, IsFinite (c p) → ∃ m, HasSum (fun σ => graph (c p) σ * exp (-(K + 1) * |σ|)) m ∧ (c p).val φ ≤ C * m + D p := by
    obtain ⟨j, C, C0, level⟩ := exists_level n K
    obtain ⟨ψ, e⟩ : ∃ ψ, (squareFrame n)⁻¹ • φ = ψ := ⟨_, rfl⟩
    obtain ⟨t, big⟩ := exists_nat_ge ((ψ.val.gauge j + ψ.val.mirror.gauge j) * C)
    have pos p := And.intro ((c p).fibreWeight_nonneg ψ.val.level) ((c p).mirror.fibreWeight_nonneg ψ.val.mirror.level)
    refine ⟨t * 288, by positivity, t • fun p => (c p).zp ψ.val.level + (c p).mirror.zp ψ.val.mirror.level, nsmul_mem (add_mem (capped_fibre k _) ?_) t,
      nsmul_nonneg (fun p => add_nonneg (pos p).1 (pos p).2) t, fun p z => (exists_splits two (k.fixed p) z K).imp fun m ⟨s, sum, splits⟩ => ⟨sum, ?_⟩⟩
    · refine capped_of_le (capped_unit (u := (c · |>.mirror.anomaly ψ.val.mirror.level)) (by simp only [Chain.anomaly, Chain.mirror_G]; exact k.unit _) (log ψ.val.mirror.level)
        fun p _ => (pole _ (Test.level_ne_zero _)).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (c p).z_nonneg) (log_natCast_nonneg _))) fun _ z => (zp_eq_anomaly_of_z_eq_zero z.2 _).le
    have m0 := sum.nonneg fun _ => mul_nonneg (graph_nonneg ..) (exp_pos _).le; have ⟨x, y⟩ := pos p
    obtain ⟨x, x0, ex⟩ : ∃ x ≥ 0, (c p).zp ψ.val.level = x := ⟨_, x, rfl⟩
    obtain ⟨y, y0, ey⟩ : ∃ y ≥ 0, (c p).mirror.zp ψ.val.mirror.level = y := ⟨_, y, rfl⟩
    have half {b : Chain n} {s : ℝ} (h : Splits K b s (288 * m)) (f : Test (Fin n) ℝ) (z : f 0 = 0) (l : b.zp f.level ≤ x + y) : b.upto s f ≤ f.gauge j * (C * (288 * m + (x + y))) := by
      have one : (1 : ℝ) ≤ f.level := Nat.one_le_cast.2 f.level_pos; have le : b.anomaly f.level ≤ b.zp f.level := le_max_left ..
      exact level (h.mono (le_add_of_nonneg_right (add_nonneg x0 y0))) (by positivity) f z (by grw [← one]; linarith only [le, l, m0])
    have same := And.intro (square_chainWeight (c p) ψ.val.level).1 (square_chainWeight (c p) ψ.val.mirror.level).2
    have both := add_le_add (half splits ψ.val ψ.2 ((same.1.trans ex).trans_le (le_add_of_nonneg_right y0)))
      (half splits.mirror ψ.val.mirror ((Test.mirror_apply_zero _).trans ψ.3) ((same.2.trans ey).trans_le (le_add_of_nonneg_left x0)))
    rw [Chain.upto_add_mirror, ← Chain.val_apply, square, Chain.smul_val, inv_inv, smul_eq_iff_eq_inv_smul _ |>.2 e.symm, ← add_mul, ← mul_assoc] at both
    grw [both, big]
    exact le_of_eq (by rw [Pi.smul_apply, ex, ey, nsmul_eq_mul]; ring)
  obtain ⟨K, main⟩ := exists_abs_mem_capped_of_exp_decay two k
  obtain ⟨⟨a, a0, A, mA, A0, first⟩, b, b0, B, mB, B0, second⟩ := And.intro (one K φ) (one K (-φ))
  refine capped_of_le (add_mem (main (u := fun p => (a + b) * band (c p) fun σ => exp (-(K + 1) * |σ|)) (add_nonneg a0 b0) fun p z =>
    ⟨fun σ => (a + b) * exp (-(K + 1) * |σ|), ((first p z).choose_spec.1.summable.hasSum.mul_left _).congr_fun fun _ => mul_left_comm .., fun σ => by
      dsimp only; rw [abs_of_nonneg (by positivity)]; gcongr; simp⟩) (add_mem mA mB)) fun p z => ?_
  obtain ⟨⟨m, sum, x⟩, _, other, y⟩ := And.intro (first p z) (second p z)
  have m0 := sum.nonneg fun _ => mul_nonneg (graph_nonneg ..) (exp_pos _).le
  rw [other.unique sum, map_neg] at y
  simp only [Pi.add_apply, Pi.abs_apply, show band _ _ = m from sum.tsum_eq]
  grw [← le_abs_self (_ * m)]
  exact abs_le'.2 (by constructor <;> linarith [mul_nonneg a0 m0, mul_nonneg b0 m0, show 0 ≤ A p from A0 p, show 0 ≤ B p from B0 p])

variable {K : Complexify (base n) 1} {c : P → Chain (base n)} {𝒮 : Set P}

variable (K c 𝒮) in
def IsTamed : Prop := ∀ ⦃o⦄, Bounds K o → ∃ g, ∀ p ∈ 𝒮, 0 ≤ (c p).G g ∧ BoundsTestsByGauge o ((c p).G g) (c p)

theorem IsTamed.move (h : IsTamed K c 𝒮) {b : Q → Chain (base n)} {ρ : Q → P} (γ : GL (Fin (base n)) 𝔸) (eq : ∀ q, c (ρ q) = γ • b q) {𝒯} (sub : 𝒯 ⊆ ρ ⁻¹' 𝒮) : IsTamed K b 𝒯 :=
  fun o large => by
  obtain ⟨⟨g, h⟩, C, C0, move⟩ := And.intro (h large) (large.move γ⁻¹)
  obtain ⟨_, _, _, exponent⟩ := Build.exists_exponent (HasField.pos (base n)).ne' 0
  obtain ⟨φ, -, val⟩ := exponent g
  refine ⟨C • (γ⁻¹ • φ).val, fun q m => ?_⟩
  rw [map_smul, ← Chain.val_apply, ← Chain.smul_val, ← eq, ← val]
  exact ⟨mul_nonneg C0 (h _ (sub m)).1, (inv_smul_eq_iff.2 (eq q)) ▸ (h _ (sub m)).elim (move · ·)⟩

theorem isTamed_pole {V ψ M} (h : IsPolar K c V ψ M) : IsTamed K c {p | IsQuaternion (c p) ∧ 0 < V p} := fun o large => by
  obtain ⟨⟨C, pole⟩, a, eq⟩ := And.intro large.pole (Exact.exists_anomaly (base n))
  refine ⟨C • ((thetaUnit _ 0).val + C • a), fun p ⟨q, on⟩ => ?_⟩
  have z : (c p).G a = (c p).z := by have x := eq (c p); have y := q.2.choose_spec.z_pos; clear * - x y; grind
  simpa only [map_smul, map_add, z] using! pole h q on

end FormsAsCovers.Summit.Far.Boxes
