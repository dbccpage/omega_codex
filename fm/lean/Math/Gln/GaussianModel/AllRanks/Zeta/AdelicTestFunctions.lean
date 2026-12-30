import Gln.GaussianModel.AllRanks.Column.AdelicTestFunctions
import Gln.GaussianModel.AllRanks.Zeta.EulerProductHypotheses

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Grand.Column (lift tate)

variable {n j N : ℕ} [HasField n]

def leadForm (Ψ : Test (Fin n × Fin (frank n)) ℂ) (f : GA (frank n) (Fld n) → ℂ) (s : ℂ) (o : ℕ) (g : GA (frank n) (Fld n)) : ℂ :=
  iteratedDeriv (o + 1) (op (lift Ψ) · f g) s

theorem tilde_lift (Ψ : Test (Fin n × Fin j) ℂ) : tilde (lift Ψ) = lift (tate Ψ) := funext (Column.hat_lift Ψ)

theorem usual_of_level (ne : N ≠ 0) : ∃ S, ∀ F : Test (Fin n × Fin j) ℂ, F.level ∣ N → IsUsual S (lift F) := by
  obtain ⟨S, one⟩ : ∃ S : Finset (Place (Fld n)), ∀ v ∉ S, ‖((latticeDenominator n * N : ℕ) : v.adicCompletion (Fld n))‖ = 1 :=
    ⟨(eventually_cofinite.1 (eventually_norm_nat (Fld n) (mul_ne_zero (latticeDenominator_ne_zero n) ne))).toFinset, by simp⟩
  refine ⟨S, fun F l => ⟨fun {X} z v o i j => ?_, fun {X Y} p q r e => Column.lift_periodic l fun i j => ⟨?_, fun v => ?_⟩⟩⟩
  · simpa only [map_mul, map_natCast, norm_mul, one v o, one_mul] using Column.lift_support l z i j v
  · simpa [sub_eq_zero] using congrFun₂ r i j
  rw [map_sub]
  by_cases o : v ∈ S
  · rw [show ev v (X i j) = ev v (Y i j) from congrFun₂ (e v o) i j, sub_self, norm_zero]; apply norm_nonneg
  · exact (norm_sub_le_max ..).trans ((max_le (p v o i j) (q v o i j)).trans (one v o).ge)

variable (n j) in
theorem lift_le (k) : ∃ C ≥ 0, ∀ {N} {F : Test (Fin n × Fin j) ℂ}, F.level ∣ N → ∀ X, ‖lift F X‖ ≤ C * F.gauge (frank n * j * k) * major (latticeDenominator n * N) k X := by
  obtain ⟨C, c, d⟩ := Column.lift_decay n j (frank n * j * k)
  refine ⟨C, c.le, fun {N F} l X => ?_⟩
  by_cases z : lift F X = 0
  · rw [z, norm_zero]; exact mul_nonneg (mul_nonneg c.le (F.gauge_nonneg _)) (major_nonneg ..)
  have p := length_pos X
  have : length X ≤ (1 + ‖fun p : Fin (frank n) × Fin j => arch (X p.1 p.2)‖) ^ (frank n * j) := (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ =>
    add_le_add le_rfl (norm_le_pi_norm (fun p : Fin (frank n) × Fin j => arch (X p.1 p.2)) p)).trans (by simp)
  grw [Fits.major (Column.lift_support l z), le_mul_inv_iff₀' (by positivity), this, ← pow_mul]
  exact (d F X).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (F.seminorm_nonneg _) (one_le_pow₀ (mod_cast F.level_pos))) c.le)

variable (n j) in
theorem under_lift (k) : ∃ D ≠ 0, ∃ l, ∃ C ≥ 0, ∀ F : Test (Fin n × Fin j) ℂ, Under (D * F.level) k (C * F.gauge l) (lift F) := by
  obtain ⟨l, C, p, h⟩ := Column.gauge_tate_le n j (frank n * j * k)
  obtain ⟨D, ne, d⟩ := Column.level_tate n j
  obtain ⟨A, q, a⟩ := lift_le n j k
  refine ⟨latticeDenominator n * D, mul_ne_zero (latticeDenominator_ne_zero n) ne, max (frank n * j * k) l, A * max 1 C, by positivity, fun F => ?_⟩
  have := F.gauge_nonneg (max (frank n * j * k) l)
  rw [mul_assoc (latticeDenominator n), mul_assoc A]
  refine ⟨by positivity, fun X => (a (dvd_mul_left ..) X).trans (mul_le_mul_of_nonneg_right ?_ (major_nonneg ..)), fun X =>
    congr(‖$(tilde_lift F) X‖).trans_le ((a (d F) X).trans (mul_le_mul_of_nonneg_right ?_ (major_nonneg ..)))⟩ <;> refine mul_le_mul_of_nonneg_left ?_ q
  · grw [← le_max_left 1 C, one_mul]; exact F.gauge_mono (by simp)
  · grw [h, ← le_max_right 1 C, F.gauge_mono (le_max_right (frank n * j * k) l)]

end Grand.Jacquet
