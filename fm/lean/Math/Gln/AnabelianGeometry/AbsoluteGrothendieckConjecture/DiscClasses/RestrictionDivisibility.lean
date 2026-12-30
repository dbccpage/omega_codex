import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator

namespace AbsoluteGrothendieck.DiscClassDeformation.RestrictionDivisibility
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC]

theorem exists_X_pow_dvd_of_ord_line {x : LeafSeriesFractionField 0 CC} {a : ℤ} (hx : Ord x a 1) : ∃ (B : ℕ) (g : PS 0 CC), x * sK 0 CC ^ B = ik g ∧
    ∀ n : ℕ, (n : ℤ) ≤ B + a ∨ n = 0 → MvPowerSeries.X 0 ^ n ∣ g := by
  obtain ⟨B, g, e, hg⟩ := hx
  exact ⟨B, g, e, fun n hn => MvPowerSeries.X_pow_dvd_iff.2 fun I hI => hg I (by simp [dg]) (by omega)⟩

theorem exists_powerSeries_s_pow_mul_of_ord_line {x : LeafSeriesFractionField 0 CC} {a : ℤ} (hx : Ord x a 1) (A : ℕ) (hA : 0 ≤ a + A) :
    ∃ g : PS 0 CC, sK 0 CC ^ A * x = ik g := by
  obtain ⟨B, g, e, hg⟩ := exists_X_pow_dvd_of_ord_line hx
  obtain ⟨g1, rfl⟩ := hg (B - A) (by omega)
  refine ⟨MvPowerSeries.X 0 ^ (A - B) * g1, mul_right_cancel₀ (pow_ne_zero B fractionCoord_ne_zero) ?_⟩
  rw [mul_assoc, e, map_mul, map_mul, map_pow, map_pow, ← fractionCoord_eq_algebraMap_X, ← mul_assoc, ← pow_add, mul_right_comm, ← pow_add]
  congr 2
  omega

theorem eq_zero_of_forall_ord_line {x : LeafSeriesFractionField 0 CC} (hx : ∀ a, Ord x a 1) : x = 0 := by
  obtain ⟨g0, h0⟩ := exists_powerSeries_s_pow_mul_of_ord_line (hx 0) 0 (by simp)
  rw [pow_zero, one_mul] at h0
  have : g0 = 0 := by
    ext I
    obtain ⟨B, g, e, hg⟩ := exists_X_pow_dvd_of_ord_line (hx (I 0 + 1 : ℕ))
    have e2 : g = MvPowerSeries.X 0 ^ B * g0 := toFraction_injective₂ (by rw [← e, h0, map_mul, map_pow, ← fractionCoord_eq_algebraMap_X, mul_comm])
    have h1 := hg (B + (I 0 + 1)) (Or.inl (by push_cast; omega))
    rw [e2, pow_add, mul_dvd_mul_iff_left (pow_ne_zero B (mvPowerSeries_X_ne_zero₂ 0))] at h1
    exact MvPowerSeries.X_pow_dvd_iff.1 h1 I (Nat.lt_succ_self _)
  rw [h0, this, map_zero]

theorem restriction_divisibility_properties (p : ℕ) [Fact p.Prime] : BRes p := by
  intro hN hB hM CC _ _ _ _ _ h R f L r r' μ ⟨hh, U, hD⟩ ⟨q0, Φ, a0, c1, c2, _⟩ hg hle hC q v γ hG
  have hr : ∀ i, 0 < r i := fun i => (hg i).1
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hr i).le
  have hr1 : ∀ i, 0 ≤ r' i := fun i => (hD.rg.gen i).1.le
  have hrr : ∀ i, r i ≤ r' i := fun i => by rwa [Subsingleton.elim (α := Fin 1) i 0]
  have mono : ∀ g ∈ HolomorphicFunctions L.β r', g ∈ HolomorphicFunctions L.β r := fun g ⟨K, hK⟩ => ⟨K, HLe_mono_r hr0 hrr hK⟩
  have hD1 : StD L r hh U := ⟨⟨hD.rg.np, hD.rg.add, hD.rg.bdd, hg⟩, hD.w0, fun i j => mono _ (hD.holT i j),
    fun i => mono _ (hD.hold i), fun k i => mono _ (hD.holρ k i), fun i => mono _ (hD.coeffHolomorphic i),
    fun k i => mono _ (hD.holU k i), hD.auxiliaryDerivationDatum, hD.dρ, hD.ρth, hD.hd, hD.hU⟩
  have hC' : Cond L μ r' := ⟨hC.1, hC.2.1.trans (mul_le_mul_of_nonneg_left hle hC.1.le), fun i => i.elim0⟩
  obtain ⟨-, -, -, -, b01, -, -, bT1, -, -, -, ⟨C, -, -, bC⟩, bn, bM, -⟩ := hB CC 0 h R f L r hh U hD1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨C', -, -, bC'⟩, -, bM', -⟩ := hB CC 0 h R f L r' hh U hD
  have hs : sK 0 CC ≠ 0 := fractionCoord_ne_zero
  have b0 : br L.β 0 = 1 := by
    rw [← expSeries_zero_eq_one]
    exact congrArg ex (funext fun i => additiveForm_apply_zero hD.rg.add i)
  have sm : ∀ (g : PS 0 CC) (K : ℝ) ψ, HasGaussNormLe r' g K → IsCocycleWithLocalizedMinors L r' ψ → IsCocycleWithLocalizedMinors L r' ((ik g : LeafSeriesFractionField 0 CC) • ψ) :=
    fun g K ψ hg ⟨a1, K', a2⟩ => ⟨L.W1.smul_mem _ a1, _, classNormLe_smul L hr1 expSeries_mul_expSeries hD.rg.add
      (NLe_of_HLe (HLe_of_Le (additiveForm_apply_zero hD.rg.add) hg)) a2⟩
  refine ⟨⟨hh, U, hD1⟩, fun k => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨h1, K, hK⟩ := hG.1 k
    have h2 : IsCocycleWithLocalizedMinors L r' (v k) := ⟨h1, _, by simpa only [pow_zero, connectionPolynomial_one] using hK 0⟩
    obtain ⟨a, ha⟩ := (bM' _).1 h2.2
    have h3 := ((c2 _ h2).2.2.2 a 1).1 fun j l => ⟨0, ⟨⟨0, NLe_zero⟩, fun _ => ⟨0, 0, by simp, by simp⟩⟩, by
      rw [sub_zero]; exact ha j l⟩
    obtain ⟨A, hA⟩ : ∃ A : ℕ, 0 ≤ a - a0 + A := ⟨(a - a0).natAbs, by omega⟩
    have h4 : ∀ n : ℕ, IsCocycleWithLocalizedMinors L r' (sK 0 CC ^ n • v k) ∧ Φ (sK 0 CC ^ n • v k) = sK 0 CC ^ n • Φ (v k) := fun n => by
      induction n with
      | zero => simpa using h2
      | succ n ih =>
        rw [pow_succ', mul_smul, mul_smul, ← ih.2]
        exact ⟨sm _ _ _ (gaussLe_X hr1 0) ih.1, (c2 _ ih.1).2.1 0⟩
    have h5 : ∀ n : ℕ, IsCocycleWithLocalizedMinors L r' (L.pol ((Polynomial.X - Polynomial.C (γ k)) ^ n) (sK 0 CC ^ A • v k)) ∧
        ∀ l, ∃ g : PS 0 CC, Φ (L.pol ((Polynomial.X - Polynomial.C (γ k)) ^ n) (sK 0 CC ^ A • v k)) l = ik g :=
      fun n => by
      induction n with
      | zero =>
        rw [pow_zero, connectionPolynomial_one, (h4 A).2]
        exact ⟨(h4 A).1, fun l => exists_powerSeries_s_pow_mul_of_ord_line (h3 l) A hA⟩
      | succ n ih =>
        rw [pow_succ', connectionPolynomial_mul, sub_eq_add_neg, ← map_neg, connectionPolynomial_add, connectionPolynomial_X, connectionPolynomial_C, map_neg,
          ← sub_eq_add_neg]
        obtain ⟨⟨a1, K', a2⟩, a3⟩ := ih
        have a4 : IsCocycleWithLocalizedMinors L r' _ := ⟨nabla_mem_of_theta_stable L _ bT1 a1, _, ((bC' _ _).1 a2).1⟩
        have a5 := sm _ _ _ (gaussLe_C (-γ k)) ⟨a1, K', a2⟩
        refine ⟨⟨L.W1.add_mem a4.1 a5.1, a4.2.elim fun _ x => a5.2.elim fun _ y => ⟨_, classNormLe_add L hr1 x y⟩⟩,
          fun l => ?_⟩
        obtain ⟨g, hg⟩ := a3 l
        refine ⟨MvPowerSeries.pderiv (R := CC) 0 g + MvPowerSeries.C (-γ k) * g, ?_⟩
        rw [c1 _ _ a4 a5, Pi.add_apply, (c2 _ ⟨a1, K', a2⟩).2.2.1, (c2 _ ⟨a1, K', a2⟩).1, Pi.smul_apply, hg, fractionEuler_toFraction,
          euler_eq_sum_pderiv, Fin.sum_univ_one, hD.w0, map_add, map_mul, map_mul, map_mul, ← fractionCoord_eq_algebraMap_X, smul_eq_mul]
        simp only [Int.cast_one, map_one]
        field_simp
    have h6 := (hM CC 0 h R f L r' μ ⟨hh, U, hD⟩ hC' (γ k) (v k) (max K 0) (le_max_right _ _) ⟨h1, fun n =>
      classNormLe_mono L (hr1 0) (hK n) (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hC.1.le n))⟩).1 0 _ _ 0
      (Le_X_pow hr1 0 A)
    rw [b0, Pi.zero_apply, additiveForm_apply_zero hD.rg.add, add_zero, pow_zero, one_mul, one_mul, map_pow, ← fractionCoord_eq_algebraMap_X] at h6
    set K1 := r' 0 ^ A / r' 0 ^ 0 * max K 0
    have hK1 : 0 ≤ K1 := by have := hr1 0; positivity
    have h7 : GrK L r μ (γ k) (sK 0 CC ^ A • v k) (K1 * r' 0 ^ a0 / r 0 ^ a0) := ⟨h6.1, fun n i j => by
      obtain ⟨z, z1, y, y1, y2⟩ := ((c2 _ (h5 n).1).2.2.2 0 1).2 (fun l => by
        obtain ⟨g, hg⟩ := (h5 n).2 l
        exact ⟨0, g, by simpa using hg, fun I _ hI => absurd hI (by simp)⟩) i j
      rw [eq_zero_of_forall_ord_line z1.2, sub_zero] at y2
      have e := congrArg (· * sK 0 CC ^ a0) y2
      simp only [zero_sub, zpow_neg, zpow_natCast] at e
      rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hs), one_mul] at e
      have := (hN CC 0 h L.β r' hD.rg).1 _ _ a0 y (mul_nonneg hK1 (pow_nonneg hC.1.le n)) (h6.2 n i j) e y1
      refine ⟨a0, y, e, HLe_mono (HLe_mono_r hr0 hrr this) (le_of_eq ?_)⟩
      have := hr 0
      field_simp⟩
    have h8 := (hM CC 0 h R f L r μ ⟨hh, U, hD1⟩ hC (γ k) _ _ (by have := hr1 0; have := hr0 0; positivity) h7).1 0 1 1 A
      (gaussLe_one₂ r)
    rw [b0, Pi.zero_apply, additiveForm_apply_zero hD.rg.add, add_zero, one_mul, map_one, mul_one, smul_smul, ← mul_pow, inv_mul_cancel₀ hs, one_pow,
      one_smul] at h8
    exact ⟨h8.1, _, h8.2⟩
  · have h1 : ∀ j, IsCocycleWithLocalizedMinors L r' (pj L U (Pi.single j 1)) := fun j => by
      have h2 : ∀ i, NLe L.β r' ((Pi.single j 1 : Fin R → LeafSeriesFractionField 0 CC) i) 1 := fun i => by
        by_cases hi : i = j
        · subst hi
          simpa using NLe_of_HLe (HLe_of_Le (additiveForm_apply_zero hD.rg.add) (gaussLe_one₂ r'))
        · simpa [hi] using NLe_zero
      exact ⟨(bn _).2.1, _, ((bC' _ _).2 ((bC' _ _).2 h2).2).1⟩
    choose c hc1 hc2 using fun j => hG.2 _ (h1 j)
    obtain ⟨h6, K, hK⟩ := hψ
    obtain ⟨n1, -, -, -⟩ := bn ψ
    obtain ⟨-, -, n2, n3⟩ := bn (nr L hh ψ)
    rw [n2 (by simpa using L.W1.sub_mem h6 (b01 n1))] at n3
    refine ⟨fun k => ∑ j, nr L hh ψ j * c j k, fun k => ?_, ?_⟩
    · refine Finset.sum_induction _ (MemLocalizationAwayS L.β r) (fun a b ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, NLe_add hr0 ha hb⟩)
        ⟨0, NLe_zero⟩ fun j _ => ?_
      obtain ⟨K', B, g, e, hK'⟩ := hc1 j k
      refine ⟨_, NLe_mul hr0 hD.rg.add (((bC _ _).1 hK).2 j) (L := K' * r' 0 ^ B / r 0 ^ B)
        ⟨B, g, e, HLe_mono (HLe_mono_r hr0 hrr hK') (le_of_eq ?_)⟩⟩
      have := hr 0
      field_simp
    · have := L.W0.add_mem n1 (L.W0.sum_mem (t := Finset.univ) fun j _ => L.W0.smul_mem (nr L hh ψ j) (hc2 j))
      simp only [smul_sub, Finset.sum_sub_distrib, ← n3, sub_add_sub_cancel, Finset.smul_sum, smul_smul] at this
      rw [Finset.sum_comm] at this
      simpa only [Finset.sum_smul] using this

end
end AbsoluteGrothendieck.DiscClassDeformation.RestrictionDivisibility
