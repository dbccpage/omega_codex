import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.BoundedGrowth

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m) {n : ℕ} {a : Fin m → ℕ∞}

theorem specialize_eq_self_of_fraction_atEveryPrime {z : LeafSeriesFractionField m Z.G.CC} {f g u : PS m Z.G.CC} {b : ℕ} (hf : sp a f = f) (hg : sp a g = g) (g0 : g ≠ 0)
    (e : z * ik g = ik f) (e' : z * sK m Z.G.CC ^ b = ik u) : sp a u = u := by
  have h1 : u * g = f * MvPowerSeries.X 0 ^ b :=
    toFraction_injective₂ (by rw [map_mul, map_mul, map_pow, ← e, ← e', fractionCoord_eq_X_zero]; ring)
  have h2 := congrArg (specializeRingHom a) h1
  rw [map_mul, map_mul, map_pow, specializeRingHom_apply, specializeRingHom_apply, specializeRingHom_apply, specializeRingHom_apply, hf, hg, specialisation_X_zero, ← h1] at h2
  exact mul_right_cancel₀ g0 h2

theorem normBound_of_levelZeroBoundedFraction_atEveryPrime (hN : CoordinateNormProperties p) (n : ℕ) (a : Fin m → ℕ∞) : ∃ C, ∀ z K, (∃ K', NLe (zb a Z.β) (rd p Z.R Z.δ n a) z K') →
    levelZeroBoundedFractionAtEveryPrime Z n a z K → NLe (zb a Z.β) (rd p Z.R Z.δ n a) z (C * K) := by
  obtain ⟨C, hC, h⟩ := exists_holomorphicBound_mul_coordinateNorm Z.Q0 (m1_gen_atEveryPrime Z n a)
  refine ⟨C, fun z K ⟨K', b, u, e, hu⟩ hz => ⟨b, u, e, ?_⟩⟩
  have V := ultrametricNorm_levelZeroRing_atEveryPrime Z n a
  have hs : sp a u = u := by
    obtain ⟨f, g, hf, hg, g0, e1, -⟩ := hz
    exact specialize_eq_self_of_fraction_atEveryPrime Z (mem_specializedHolomorphicRing.1 hf).2 (mem_specializedHolomorphicRing.1 hg).2 g0 e1 e
  have hH : u ∈ HolomorphicFunctions Z.β (rd p Z.R Z.δ n a) := ⟨_, HLe_tr (leafRadius_nonneg_atEveryPrime Z n a) (exists_zb_eq_form (m1_add_atEveryPrime Z) a) hu⟩
  have hb := Fr_indep V hz (mem_specializedHolomorphicRing.2 ⟨hH, hs⟩) (Subring.pow_mem _ X_zero_mem_specializedHolomorphicRing b) (by rw [map_pow]; exact e)
  rw [ultrametricMulNorm_pow V X_zero_mem_specializedHolomorphicRing, (level_norms_X_zero_atEveryPrime Z n a hN).1] at hb
  have := hle_specialisation (leafRadius_nonneg_atEveryPrime Z n a) a (h u hH)
  rw [hs] at this
  rw [mul_assoc]
  exact HLe_mono this (mul_le_mul_of_nonneg_left hb hC)

theorem sm_pol_comm_atEveryPrime (W : Z.M0) (W' : Z.M1) (h1 : Z.IsDirectImageModule W W') (P : Polynomial Z.G.CC) (x : _) :
    Z.sm a (W'.pol Z.B.wt a P x) = W.pol Z.B.wt a P (Z.sm a x) := by
  funext l
  simp only [LeafModuleData.pol, Polynomial.sum, ← sm_nabla_iterate_atEveryPrime Z W W' h1, LeafData₂AtEveryPrime.sm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem directImage_mem_projector_mulVec_atEveryPrime (W' : Z.M1) (x : _) : W'.In a ((W'.mK a W'.e).mulVec x) := by
  have hq := pow_ne_zero W'.N (toFraction_ne_zero (specialize_q_ne_zero_atEveryPrime Z a))
  rw [LeafModuleData.In, Matrix.mulVec_mulVec]
  congr 1
  ext i j
  have h1 := congrArg ((ik : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC).comp (specializeRingHom a)) (congrFun (congrFun W'.e_idem i) j)
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, RingHom.comp_apply,
    specializeRingHom_apply] at h1
  simp only [Matrix.mul_apply, LeafModuleData.mK, Matrix.map_apply, div_mul_div_comm, ← Finset.sum_div, h1]
  exact mul_div_mul_left _ _ hq

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
