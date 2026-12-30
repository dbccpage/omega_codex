import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.FromNakayamaTaylor
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.UnitsNearOneStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.TaylorCoefficients

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem taylorDerivStableIdealContainsOne_of_unit (S : W4Base p Cp G) (hU : unitOfSmallWeights S) : taylorDerivStableIdealContainsOne S := by
  classical
  intro J0 hJ hadd hmul hD hex
  obtain ⟨h, hh, hf0⟩ := hex
  set f0 : S.PS := 1 + MvPowerSeries.X 0 * h with hyp400
  have hDk : ∀ k, (MvPowerSeries.pderiv (R := Cp) (0 : Fin S.g))^[k] f0 ∈ J0 := by
    intro k
    induction k with
    | zero => exact hf0
    | succ k ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  have hT : ∀ k, signedTaylorTerm (0 : Fin S.g) f0 k ∈ J0 := by
    intro k
    rw [signedTaylorTerm, ← mul_assoc]
    exact hmul _ ((S.PolydiscTateAlgebra ⊤).mul_mem (C_mem_OP_top₂ _) ((S.PolydiscTateAlgebra ⊤).pow_mem X_OP _)) _ (hDk k)
  have hS : ∀ N, (∑ k ∈ Finset.range (N + 1), signedTaylorTerm (0 : Fin S.g) f0 k) ∈ J0 := by
    intro N
    induction N with
    | zero => rw [Finset.sum_range_one]; exact hT 0
    | succ N ih => rw [Finset.sum_range_succ]; exact hadd _ ih _ (hT _)
  have hR : MvPowerSeries.IsRestricted S.rad f0 := (Subring.mem_inf.1 (hJ hf0)).1
  have hev : ∀ᶠ t in cofinite, ‖coeff t f0‖ * t.prod (S.rad · ^ ·) < 1 / 2 :=
    hR.eventually (gt_mem_nhds (by norm_num))
  set Fs := (Filter.eventually_cofinite.1 hev).toFinset with hFs
  set K := Fs.sup (fun t => t 0) with hK
  have norms_le_uniformBound : ∀ t : Fin S.g →₀ ℕ, K < t 0 → ‖coeff t f0‖ * t.prod (S.rad · ^ ·) < 1 / 2 := by
    intro t ht
    by_contra hc
    have hmem : t ∈ Fs := by rw [hFs, Set.Finite.mem_toFinset]; exact hc
    exact absurd (Finset.le_sup (f := fun t : Fin S.g →₀ ℕ => t 0) hmem) (not_le.2 ht)
  have hcoef0 : ∀ t : Fin S.g →₀ ℕ, t 0 = 0 → coeff t f0 = if t = 0 then 1 else 0 := by
    intro t ht
    have hX : coeff t (MvPowerSeries.X 0 * h) = 0 := by
      have := coeff_X_pow_mul_eq_ite (K := Cp) (0 : Fin S.g) 1 h t
      rw [pow_one] at this
      rw [this, if_neg]
      intro hle
      have := (Finsupp.single_le_iff.1 hle)
      simp only [ht] at this
      omega
    rw [hyp400, map_add, hX, add_zero, coeff_one]
  have hw : ∀ t : Fin S.g →₀ ℕ, 0 ≤ t.prod (S.rad · ^ ·) := by
    intro t
    simp only [Finsupp.prod]
    exact Finset.prod_nonneg fun i _ => pow_nonneg (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S i).le _
  set a := ∑ k ∈ Finset.range (K + 1), signedTaylorTerm (0 : Fin S.g) f0 k with ha
  have hconst : MvPowerSeries.constantCoeff a = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ha, coeff_taySum,
      hcoef0 0 rfl, if_pos rfl]
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    rw [altSum_zero]
    simp
  have hbound : ∀ I : Fin S.g →₀ ℕ, I ≠ 0 →
      ‖coeff I a‖ * I.prod (S.rad · ^ ·) ≤ 1 / 2 := by
    intro I hI
    rw [ha, coeff_taySum]
    rcases Nat.eq_zero_or_pos (I 0) with h0 | h0
    · rw [hcoef0 I h0, if_neg hI, mul_zero, norm_zero, zero_mul]
      norm_num
    · by_cases hle : I 0 ≤ K
      · rw [altSum_mid h0 hle]
        simp
      · rw [norm_mul]
        have h1 := IsUltrametricDist.norm_intCast_le_one Cp
          (∑ k ∈ Finset.range (K + 1), ((-1) ^ k * ((I 0).choose k : ℤ)))
        have h2 := norms_le_uniformBound I (not_le.1 hle)
        calc ‖((∑ k ∈ Finset.range (K + 1), ((-1) ^ k * ((I 0).choose k : ℤ)) : ℤ) : Cp)‖ *
              ‖coeff I f0‖ * I.prod (S.rad · ^ ·)
            ≤ 1 * ‖coeff I f0‖ * I.prod (S.rad · ^ ·) := by
              gcongr
              exact hw I
          _ ≤ 1 / 2 := by rw [one_mul]; exact h2.le
  obtain ⟨u, hu, hua⟩ := hU a (hJ (hS K)) hconst hbound
  rw [← hua]
  exact hmul u hu a (hS K)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
