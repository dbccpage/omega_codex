import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmResidue.Derivation
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.LimitFormula
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem mul_laurentDerivation_padicLog {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] [IsUltrametricDist K] [CompleteSpace K]
    (L : Lr r S K) (hd : ∀ x y : K, L.de (x * y) = x * L.de y + y * L.de x ∧ L.de (x + y) = L.de x + L.de y ∧ ‖L.de x‖ ≤ ‖x‖)
    (h1 : ‖(1:K)‖ ≤ 1) {l : ℕ} (hp : l.Prime) (hl : ∀ x : K, ‖(l : K) * x‖ = ‖x‖ / l) (hI : IsUnit (l : K))
    (u : K) (hu : ‖u - 1‖ < 1) : u * L.de (lo l u) = L.de u := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast hp.one_lt
  have hl0 : (0:ℝ) < l := by linarith
  have hil : 1 / (l : ℝ) < 1 := by rw [div_lt_one hl0]; exact hl1
  have hil0 : 0 < 1 / (l : ℝ) := by positivity
  have hcont : Continuous (LaurentDerivationAddHom L hd) :=
    AddMonoidHomClass.continuous_of_bound (LaurentDerivationAddHom L hd) 1 (fun x => by show ‖L.de x‖ ≤ 1 * ‖x‖; rw [one_mul]; exact (hd x x).2.2)
  have hconv := tendsto_logarithm_approx hp hl h1 hI u hu
  have ht1 : Tendsto (fun n => u * L.de (Ring.inverse (l : K) ^ n * (u ^ l ^ n - 1))) atTop (nhds (u * L.de (lo l u))) :=
    ((hcont.tendsto _).comp hconv).const_mul u
  have hid : ∀ n, u * L.de (Ring.inverse (l : K) ^ n * (u ^ l ^ n - 1)) = u ^ l ^ n * L.de u := by
    intro n
    have hN : Ring.inverse (l : K) ^ n * (((l ^ n : ℕ)) : K) = 1 := by
      push_cast; rw [← mul_pow, Ring.inverse_mul_cancel _ hI, one_pow]
    have hc : L.de (Ring.inverse (l : K) ^ n) = 0 := laurentDerivation_eq_zero_of_mul_eq_one L hd _ (((l ^ n : ℕ)) : K) (laurentDerivation_natCast L hd _) hN
    have hs : L.de (u ^ l ^ n - 1) = L.de (u ^ l ^ n) - L.de 1 := map_sub (LaurentDerivationAddHom L hd) _ _
    rw [(hd _ _).1, hc, mul_zero, add_zero, hs, laurentDerivation_one L hd, sub_zero]
    calc u * (Ring.inverse (l : K) ^ n * L.de (u ^ l ^ n)) = Ring.inverse (l : K) ^ n * (u * L.de (u ^ l ^ n)) := by ring
      _ = Ring.inverse (l : K) ^ n * ((((l ^ n : ℕ)) : K) * u ^ l ^ n * L.de u) := by rw [mul_laurentDerivation_pow L hd]
      _ = (Ring.inverse (l : K) ^ n * (((l ^ n : ℕ)) : K)) * (u ^ l ^ n * L.de u) := by ring
      _ = _ := by rw [hN, one_mul]
  obtain ⟨n0, hn0⟩ := exists_norm_pow_prime_pow_sub_one_le hp hl h1 u hu
  have hpow : Tendsto (fun n => u ^ l ^ n) atTop (nhds 1) := by
    rw [← tendsto_add_atTop_iff_nat n0, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun m => (1 / (l : ℝ)) ^ m * (1 / l)) (fun m => ?_) ?_
    · rw [← pow_succ, add_comm]; exact hn0 m
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hil0.le hil).mul_const (1 / (l : ℝ))
  have ht2 : Tendsto (fun n => u ^ l ^ n * L.de u) atTop (nhds (1 * L.de u)) := hpow.mul_const _
  rw [one_mul] at ht2
  exact tendsto_nhds_unique (ht1.congr hid) ht2
end PadicSections.G.LocalCurveModels
