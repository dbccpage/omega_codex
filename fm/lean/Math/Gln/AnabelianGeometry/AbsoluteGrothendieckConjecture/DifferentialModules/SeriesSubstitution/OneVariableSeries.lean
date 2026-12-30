import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.FamilyOfPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}

theorem inV_coeff (i : Fin (m + 1)) (g : PowerSeries CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (inV i g : PS m CC) = if I = Finsupp.single i (I i) then PowerSeries.coeff (I i) g else 0 := by
  classical
  unfold inV
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (by simp))]
  split_ifs with h
  · rw [finsum_eq_single _ (I i)]
    · rw [X_pow_eq, coeff_monomial, if_pos h, smul_eq_mul, mul_one]
    · intro k hk
      rw [X_pow_eq, coeff_monomial, if_neg, smul_zero]
      intro e
      exact hk (by rw [e]; simp)
  · refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    rw [X_pow_eq, coeff_monomial, if_neg, smul_zero]
    intro e
    exact h (by rw [e]; simp)

theorem kill_inV (S : Fin (m + 1) → Prop) (i : Fin (m + 1)) (g : PowerSeries CC) :
    (¬ S i → kill S (inV i g) = inV i g) ∧
      (S i → kill S (inV i g) = MvPowerSeries.C (PowerSeries.constantCoeff g)) := by
  classical
  constructor
  · intro hi
    ext I
    rw [kill_coeff]
    split_ifs with h
    · rfl
    · rw [inV_coeff, if_neg]
      intro e
      apply h
      intro j hj
      have hji : j ≠ i := fun hji => hi (hji ▸ hj)
      rw [e, Finsupp.single_apply, if_neg (fun h' => hji h'.symm)]
  · intro hi
    ext I
    rw [kill_coeff, coeff_C]
    by_cases h0 : I = 0
    · subst h0
      rw [if_pos (fun _ _ => by simp), if_pos rfl, inV_coeff, if_pos (by simp)]
      simp
    · rw [if_neg h0]
      split_ifs with h
      · rw [inV_coeff, if_neg]
        intro e
        apply h0
        rw [e, h i hi]
        simp
      · rfl

theorem norm_coeff_single_oneVariableSeries_mul_prod (i : Fin (m + 1)) (g : PowerSeries CC) (ρ : Fin (m + 1) → ℝ) (n : ℕ) :
    ‖coeff (Finsupp.single i n) (inV i g : PS m CC)‖ * (Finsupp.single i n).prod (ρ · ^ ·) =
      ‖PowerSeries.coeff n g‖ * ρ i ^ n := by
  rw [inV_coeff, if_pos (by simp), Finsupp.prod_single_index (h := fun x1 x2 => ρ x1 ^ x2) (pow_zero _)]
  simp

theorem norm_coeff_oneVariableSeries_mul_eq_zero_of_ne_single (i : Fin (m + 1)) (g : PowerSeries CC) (ρ : Fin (m + 1) → ℝ) (I : Fin (m + 1) →₀ ℕ)
    (h : I ≠ Finsupp.single i (I i)) : ‖coeff I (inV i g : PS m CC)‖ * I.prod (ρ · ^ ·) = 0 := by
  rw [inV_coeff, if_neg h, norm_zero, zero_mul]

theorem isRestricted_oneVariableSeries_iff_tendsto (i : Fin (m + 1)) (g : PowerSeries CC) (ρ : Fin (m + 1) → ℝ) :
    IsRestricted ρ (inV i g : PS m CC) ↔
      Tendsto (fun n : ℕ => ‖PowerSeries.coeff n g‖ * ρ i ^ n) atTop (𝓝 0) := by
  classical
  constructor
  · intro h
    have hinj : Function.Injective (Finsupp.single i : ℕ → Fin (m + 1) →₀ ℕ) := Finsupp.single_injective i
    have h2 := h.comp hinj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h2
    exact h2.congr fun n => norm_coeff_single_oneVariableSeries_mul_prod i g ρ n
  · intro h
    rw [← Nat.cofinite_eq_atTop] at h
    refine Filter.tendsto_def.2 fun U hU => ?_
    have h1 : ((fun n : ℕ => ‖PowerSeries.coeff n g‖ * ρ i ^ n) ⁻¹' U)ᶜ.Finite :=
      Filter.mem_cofinite.1 (Filter.tendsto_def.1 h U hU)
    refine Filter.mem_cofinite.2 ((h1.image (Finsupp.single i)).subset ?_)
    intro I hI
    simp only [Set.mem_compl_iff, Set.mem_preimage] at hI
    by_cases e : I = Finsupp.single i (I i)
    · refine ⟨I i, ?_, e.symm⟩
      simp only [Set.mem_compl_iff, Set.mem_preimage]
      rw [← norm_coeff_single_oneVariableSeries_mul_prod i g ρ (I i), ← e]
      exact hI
    · exact absurd (by rw [norm_coeff_oneVariableSeries_mul_eq_zero_of_ne_single i g ρ I e]; exact mem_of_mem_nhds hU) hI

theorem le1_iff (i : Fin (m + 1)) (g : PowerSeries CC) (ρ : Fin (m + 1) → ℝ) (K : ℝ)
    (hρ : ∀ j, 0 < ρ j) :
    BoundedOnClosedDisc (ρ i) g K ↔ IsRestricted ρ (inV i g : PS m CC) ∧ polyradiusGaussNorm ρ (inV i g : PS m CC) ≤ K := by
  constructor
  · rintro ⟨ht, hb⟩
    have hK : 0 ≤ K := (mul_nonneg (norm_nonneg _) (pow_nonneg (hρ i).le _)).trans (hb 0)
    refine ⟨(isRestricted_oneVariableSeries_iff_tendsto i g ρ).2 ht, polyradiusGaussNorm_le_of_forall_le hK fun I => ?_⟩
    by_cases e : I = Finsupp.single i (I i)
    · rw [e, norm_coeff_single_oneVariableSeries_mul_prod]
      exact hb _
    · rw [norm_coeff_oneVariableSeries_mul_eq_zero_of_ne_single i g ρ I e]
      exact hK
  · rintro ⟨hr, hg⟩
    refine ⟨(isRestricted_oneVariableSeries_iff_tendsto i g ρ).1 hr, fun n => ?_⟩
    rw [← norm_coeff_single_oneVariableSeries_mul_prod i g ρ n]
    exact (norm_coeff_mul_le_polyradiusGaussNorm hr _).trans hg

theorem oneVariableSeriesInclusion_holds (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] (m : ℕ) :
    OneVariableSeriesInclusion CC m := fun i g =>
  ⟨inV_coeff i g, fun S => kill_inV S i g, fun ρ K hρ => le1_iff i g ρ K hρ⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
