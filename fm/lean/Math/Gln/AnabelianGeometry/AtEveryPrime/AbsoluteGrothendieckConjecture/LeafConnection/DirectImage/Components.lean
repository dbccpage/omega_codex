import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.Components
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.ClassSeparation

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m)

theorem m1_cmp_uniq_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) (f : Fin Z.Nx → PS m Z.G.CC)
    (hf : ∀ i, f i ∈ HolomorphicFunctions (lev Z.j Z.β) (rd p Z.R Z.δ n a)) (h0 : ∑ i, br (zb a Z.β) (Z.ξ i) * f i = 0) : f = 0 := by
  classical
  choose K T g e hg using hf
  let c : Fin Z.Nx → (Fin (m + 1) → Fin Z.M.h → ℤ_[p]) → Fin (m + 1) → Fin Z.M.h → ℤ_[p] := fun k d =>
    Fin.cons (Z.ξ k + (p : ℤ_[p]) ^ Z.j • d 0) fun i => (if a i = ⊤ then 0 else Z.ξ k) + d i.succ
  have e2 : ∀ k, br (zb a Z.β) (Z.ξ k) * f k = ∑ d ∈ T k, ex (fun i => Z.β i (c k d i)) * g k d := fun k => by
    rw [e k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_assoc, br, expSeries_mul_expSeries]
    congr 2
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [c, zb, lev, Pi.add_apply, Fin.cons_zero, m1_add_atEveryPrime Z, beta_prime_pow_smul_level_atEveryPrime]
    · simp only [c, zb, lev, Pi.add_apply, Fin.cons_succ, m1_add_atEveryPrime Z]
      split_ifs
      · simp [additiveForm_apply_zero (m1_add_atEveryPrime Z)]
      · rfl
  funext k
  have := m1_uniq_atEveryPrime Z n a T c g (fun k t ht => (hg k t ht).1)
    (fun k t _ => by simpa only [c, Fin.cons_zero, add_sub_cancel_left] using prime_pow_smul_mem_powerDivisibleExponents_atEveryPrime Z (t 0))
    (by simp only [← e2]; exact h0) k
  rw [← e2] at this
  exact (mul_eq_zero.mp this).resolve_left (expSeries_ne_zero₂ _)

theorem m1_cmp_ex_atEveryPrime (n : ℕ) (a : Fin m → ℕ∞) {f : PS m Z.G.CC} {K : ℝ}
    (hf : HLe Z.β (rd p Z.R Z.δ n a) f K) (hs : sp a f = f) : ∃ u : Fin Z.Nx → PS m Z.G.CC,
      f = ∑ i, br (zb a Z.β) (Z.ξ i) * u i ∧ ∀ i, HLe (lev Z.j Z.β) (rd p Z.R Z.δ n a) (u i) K ∧ sp a (u i) = u i := by
  classical
  have hr := m0_Gen_nn (m1_gen_atEveryPrime Z n a)
  obtain ⟨T, g, e, hg⟩ := hf
  choose k hk _ using Z.reps
  choose b hb using hk
  let d : (Fin (m + 1) → Fin Z.M.h → ℤ_[p]) → Fin (m + 1) → Fin Z.M.h → ℤ_[p] := fun c =>
    Fin.cons (b (c 0)) fun i => if a i = ⊤ then 0 else c i.succ - Z.ξ (k (c 0))
  refine ⟨fun l => ∑ c ∈ T.filter (fun c => k (c 0) = l), ex (fun i => lev Z.j Z.β i (d c i)) * sp a (g c),
    ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [← hs, e, ← specializeRingHom_apply, map_sum,
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun c => k (c 0)) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [specializeRingHom_apply, specialize_mul, specialize_exp, ← mul_assoc, br, expSeries_mul_expSeries, ← (Finset.mem_filter.mp hc).2]
    congr 2
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [d, zb, lev, specializationFactors, Pi.add_apply, Fin.cons_zero, ← hb, m1_sub_atEveryPrime]; ring
    · simp only [d, zb, lev, specializationFactors, Pi.add_apply, Fin.cons_succ]
      split_ifs
      · simp [additiveForm_apply_zero (m1_add_atEveryPrime Z)]
      · rw [m1_sub_atEveryPrime]; ring
  · exact HLe_sum hr _ _ fun c hc => HLe_ex _ (polydiscBound_specialize hr a (hg c (Finset.mem_filter.mp hc).1))
  · rw [← specializeRingHom_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [specializeRingHom_apply, specialize_mul, specialize_exp, specialize_specialize]
    congr 2
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [specializationFactors]
    · simp only [d, lev, specializationFactors, Fin.cons_succ]
      split_ifs
      · simp [additiveForm_apply_zero (m1_add_atEveryPrime Z)]
      · simp

theorem m1_cmp_atEveryPrime' : ComparisonStatementAtEveryPrime p := fun m Z n a _ => by
  refine ⟨m1_cmp_uniq_atEveryPrime Z n a, ?_⟩
  obtain ⟨C, hC⟩ := Z.Q0.down _ (m1_gen_atEveryPrime Z n a)
  refine ⟨max C 0, fun f hf hs => ?_⟩
  obtain ⟨K, hK⟩ := hf
  have h1 := m1_Le_gauss (Z.Q0.up _ (m1_gen_atEveryPrime Z n a) f _ (le_max_right K 0) (HLe_mono hK (le_max_left K 0)))
  obtain ⟨f', e, hf'⟩ := hC _ _ h1
  obtain rfl : f' = f := CoordinateNorm.coordSubst_injective Z.Q0.l_zero Z.Q0.l_one e
  have h0 : 0 ≤ Z.Q0.nu (rd p Z.R Z.δ n a) f' := MvPowerSeries.gaussNorm_nonneg _ _ _ fun _ => norm_nonneg _
  obtain ⟨u, hu, hu'⟩ := m1_cmp_ex_atEveryPrime Z n a (HLe_mono hf' (mul_le_mul_of_nonneg_right (le_max_left C 0) h0)) hs
  exact ⟨u, hu, fun i => ⟨⟨_, (hu' i).1⟩, (hu' i).2,
    m1_gauss_le (Z.Q1.up _ (m1_gen_lev_atEveryPrime Z n a) _ _ (mul_nonneg (le_max_right C 0) h0) (hu' i).1)⟩⟩

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
