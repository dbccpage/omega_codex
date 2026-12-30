import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneDecomposition.Injectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.BinomialBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.GaussNormMultiplicative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.TateAlgebraImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.ADec AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem k_mono_pt (n i : ℕ) (f : (rankOneBase P).PS) :
    levelRestriction P n ((rankOneBase P).mono (scaledLatticePoint P n i) f) =
      (1 + MvPowerSeries.X 0) ^ i * MvPowerSeries.subst (fun _ : Fin 1 => scaledLogSeries Cp p n) f := by
  rw [mono_scaledLatticePoint, map_mul, map_pow, levelRestriction_levelGenerator, levelRestriction_seriesToAinf]

theorem qnorm_le_k (hp3 : 3 ≤ p) (hpK : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (n : ℕ)
    (x : (rankOneBase P).Ainf) (hx : x ∈ (rankOneBase P).A n ⊤) :
    (rankOneBase P).qnorm x ≤
      (levelRadius p n ^ (p ^ (n + 1) - 1))⁻¹ * polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n x) := by
  have hp : p.Prime := Fact.out
  obtain ⟨f, hf, rfl⟩ := exists_eq_sum_mono_scaledLatticePoint P hp3 n x hx
  obtain ⟨π, hπ⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.exists_norm_eq_levelRadius₂ (Cp := Cp) p hpK n
  have hft : ∀ i, f i ∈ tateAlgebraEqualRadius Cp 1 1 := fun i => OP_tate P (f i) (hf i)
  have hk : levelRestriction P n (∑ i : Fin (p ^ (n + 1)), (rankOneBase P).mono (scaledLatticePoint P n i) (f i)) =
      binomialBasisSum (scaledLogSeries Cp p n) (p ^ (n + 1)) f := by
    rw [map_sum]
    unfold binomialBasisSum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [k_mono_pt]
  rw [hk]
  have hb := (binomialBasisSum_bound hp hp3 hpK n hπ f hft).1
  have hr0 : 0 < levelRadius p n := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hrq : 0 < levelRadius p n ^ (p ^ (n + 1) - 1) := pow_pos hr0 _
  have hq1 : 1 ≤ p ^ (n + 1) := Nat.one_le_pow _ _ hp.pos
  have hbddM : BddAbove (Set.range fun i => polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i)) :=
    (Set.finite_range _).bddAbove
  have hM0 : 0 ≤ ⨆ i, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i) :=
    (oneVarGaussNorm_nonneg (r := 1) (f ⟨0, hq1⟩)).trans (le_ciSup hbddM _)
  have hrad : (rankOneBase P).rad = fun _ => (1 : ℝ) := funext (rankOneBase_rad_eq_one P)
  have hq : (rankOneBase P).qnorm (∑ i : Fin (p ^ (n + 1)), (rankOneBase P).mono (scaledLatticePoint P n i) (f i)) ≤
      ⨆ i, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i) := by
    refine qnorm_sum_mono_le (rankOneBase P) Finset.univ (fun i : Fin (p ^ (n + 1)) => scaledLatticePoint P n i) f hM0
      fun i _ => ⟨hf i, ?_⟩
    show MvPowerSeries.gaussNorm _ (rankOneBase P).rad (f i) ≤ _
    rw [hrad]
    exact le_ciSup hbddM i
  refine hq.trans ?_
  rw [inv_mul_eq_div, le_div_iff₀ hrq, mul_comm]
  exact hb

theorem snorm_le (hp3 : 3 ≤ p) (hpK : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (n : ℕ)
    (x : (rankOneBase P).Ainf) (hx : x ∈ (rankOneBase P).A n ⊤) :
    (rankOneBase P).snorm x ≤ polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n x) := by
  have hp : p.Prime := Fact.out
  have hr : 0 < levelRadius p n := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hkx := levelRestriction_mem P hp3 n x hx
  set Gx := polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n x) with hGx
  have hG0 : 0 ≤ Gx := oneVarGaussNorm_nonneg _
  set C := (levelRadius p n ^ (p ^ (n + 1) - 1))⁻¹ with hCdef
  have hC0 : 0 < C := inv_pos.2 (pow_pos hr _)
  have hq0 : ∀ z, 0 ≤ (rankOneBase P).qnorm z := zero_le_qnorm (rankOneBase P)
  have hbound : ∀ k : ℕ, (rankOneBase P).snorm x ≤ C ^ (1 / ((k : ℝ) + 1)) * Gx := by
    intro k
    have h1 := qnorm_le_k P hp3 hpK n (x ^ (k + 1)) (pow_mem hx _)
    rw [map_pow, oneVarGaussNorm_pow hr hkx (k + 1)] at h1
    have h2 : (rankOneBase P).snorm x ≤ (rankOneBase P).qnorm (x ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) := by
      unfold W4Base.snorm
      refine ciInf_le ⟨0, ?_⟩ k
      rintro _ ⟨j, rfl⟩
      exact Real.rpow_nonneg (hq0 _) _
    refine h2.trans ?_
    have he : (1 : ℝ) / ((k : ℝ) + 1) = (((k + 1 : ℕ) : ℝ))⁻¹ := by push_cast; rw [one_div]
    calc (rankOneBase P).qnorm (x ^ (k + 1)) ^ (1 / ((k : ℝ) + 1))
        ≤ (C * Gx ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) :=
          Real.rpow_le_rpow (hq0 _) h1 (by positivity)
      _ = C ^ (1 / ((k : ℝ) + 1)) * Gx := by
          rw [Real.mul_rpow hC0.le (pow_nonneg hG0 _), he,
            Real.pow_rpow_inv_natCast hG0 (Nat.succ_ne_zero k)]
  have hlim : Tendsto (fun k : ℕ => C ^ (1 / ((k : ℝ) + 1)) * Gx) atTop (𝓝 Gx) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (tendsto_const_nhds (x := C)).rpow h1 (Or.inl hC0.ne')
    rw [Real.rpow_zero] at h2
    simpa using h2.mul_const Gx
  exact ge_of_tendsto' hlim hbound

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
