import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.HomogeneousMultiplication
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.NonzeroMinor

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.P
theorem aeval_scaledShift_smul {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (κ : k) (w : Ω) (q : Polynomial k) (x : Ω) (h : k → Polynomial Ω) :
    Polynomial.aeval (scaledShift κ w) q (fun ξ => x • h ξ) = fun ξ => x • Polynomial.aeval (scaledShift κ w) q h ξ := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq]
    funext ξ
    rw [LinearMap.add_apply, Pi.add_apply, Pi.add_apply, smul_add]
  | monomial n a =>
    funext ξ
    rw [aeval_scaledShift_monomial, aeval_scaledShift_monomial, smul_comm (w ^ n) x, smul_comm a x]
theorem placedSeries_shift_system {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (j : PowerSeries k →ₐ[k] Ω) {κ : k} (κ0 : κ ≠ 0) {r m : ℕ} (μ : Fin r → k) (σ : k) (Bt : Matrix (Fin r) (Fin r) (Polynomial (Polynomial k)))
    (hw : ∀ a b (i j' : ℕ), ((Bt a b).coeff j').coeff i ≠ 0 → (i + 2 * j') * κ = μ b - μ a + κ) (γ : (Fin m → Fin r) → k) (v : (Fin m → Fin r) → PolynomialPowerSeries Ω)
    (e : ∀ I, PowerSeries.X * (WeightedDerivative (algebraMap k Ω (2 * κ)) (v I) + algebraMap k Ω (∑ a, μ (I a) - σ) • v I) =
      ∑ a, ∑ c, (j (PowerSeries.C κ * PowerSeries.X) • mp j.toRingHom (mgX (Bt (I a) c))) * v (Function.update I a c) + PowerSeries.C (Polynomial.C (algebraMap k Ω (γ I) * j PowerSeries.X ^ 2)) * v I)
    (I : Fin m → Fin r) :
    mgH (fun ξ => placedSeries κ (v I) (ξ - (∑ a, μ (I a) - σ))) =
      κ • ∑ a, ∑ c, Polynomial.aeval (scaledShift κ (j PowerSeries.X)) (Polynomial.X * (Bt (I a) c).eval 1) (fun ξ => placedSeries κ (v (Function.update I a c)) (ξ - (∑ a', μ (Function.update I a c a') - σ)))
      + γ I • (scaledShift κ (j PowerSeries.X) ^ 2) (fun ξ => placedSeries κ (v I) (ξ - (∑ a, μ (I a) - σ))) := by
  funext ξ
  have su : ∀ a c, ∑ a', μ (Function.update I a c a') = ∑ a', μ (I a') - μ (I a) + μ c := fun a c => by
    have h1 := Finset.sum_update_of_mem (Finset.mem_univ a) (fun a' => μ (I a')) (μ c)
    have h2 := Finset.add_sum_erase Finset.univ (fun a' => μ (I a')) (Finset.mem_univ a)
    rw [Finset.sdiff_singleton_eq_erase] at h1
    rw [show (fun a' => μ (Function.update I a c a')) = Function.update (fun a' => μ (I a')) a (μ c) from funext fun a' => Function.apply_update (fun _ => μ) I a c a', h1]
    linear_combination h2
  have E := e I
  generalize hθ : ∑ a, μ (I a) - σ = θ at E ⊢
  have L : placedSeries κ (PowerSeries.X * (WeightedDerivative (algebraMap k Ω (2 * κ)) (v I) + algebraMap k Ω θ • v I)) (ξ - (θ - 2 * κ)) = mgH (fun ξ => placedSeries κ (v I) (ξ - θ)) ξ := by
    rw [placedSeries_X_mul κ0, placedSeries_add κ0, placedSeries_Dv κ0, smul_eq_C_C_mul, placedSeries_C_mul κ0, mgH_apply_eq_smul_add_derivative, show ξ - (θ - 2 * κ) - 2 * κ = ξ - θ by ring, ← Polynomial.smul_eq_C_mul, algebraMap_smul, sub_smul]
    abel
  have R2 : placedSeries κ (PowerSeries.C (Polynomial.C (algebraMap k Ω (γ I) * j PowerSeries.X ^ 2)) * v I) (ξ - (θ - 2 * κ)) = (γ I • (scaledShift κ (j PowerSeries.X) ^ 2) (fun ξ => placedSeries κ (v I) (ξ - θ))) ξ := by
    rw [placedSeries_C_mul κ0, Pi.smul_apply, scaledShift_pow_apply, ← Polynomial.smul_eq_C_mul, mul_smul, algebraMap_smul]
    congr 3
    push_cast
    ring
  have R1 : ∀ a c, placedSeries κ ((j (PowerSeries.C κ * PowerSeries.X) • mp j.toRingHom (mgX (Bt (I a) c))) * v (Function.update I a c)) (ξ - (θ - 2 * κ)) =
      κ • Polynomial.aeval (scaledShift κ (j PowerSeries.X)) (Polynomial.X * (Bt (I a) c).eval 1) (fun ξ => placedSeries κ (v (Function.update I a c)) (ξ - (∑ a', μ (Function.update I a c a') - σ))) ξ := fun a c => by
    have tg : scaledShift κ (j PowerSeries.X) (fun ξ => placedSeries κ (v (Function.update I a c)) (ξ - (∑ a', μ (Function.update I a c a') - σ))) =
        fun ξ' => j PowerSeries.X • placedSeries κ (v (Function.update I a c)) (ξ' - (θ - 2 * κ + (μ c - μ (I a) + κ))) := funext fun ξ' => by
      rw [scaledShift_apply, su, ← hθ]
      congr 2
      ring
    rw [smul_eq_C_C_mul, mul_assoc, placedSeries_C_mul κ0, placedSeries_homogeneous_mul j κ0 (hw (I a) c) _ (θ - 2 * κ) ξ, mul_comm Polynomial.X, map_mul (Polynomial.aeval (scaledShift κ (j PowerSeries.X))), Polynomial.aeval_X, Module.End.mul_apply, tg, aeval_scaledShift_smul, map_mul j,
      show j (PowerSeries.C κ) = algebraMap k Ω κ from j.commutes κ, ← Polynomial.smul_eq_C_mul, mul_smul, algebraMap_smul]
  rw [← L, E, placedSeries_add κ0, placedSeries_sum κ0, R2, Pi.add_apply]
  congr 1
  rw [Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [placedSeries_sum κ0, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => R1 a c
end ProPGrothendieck.SO.A.U
