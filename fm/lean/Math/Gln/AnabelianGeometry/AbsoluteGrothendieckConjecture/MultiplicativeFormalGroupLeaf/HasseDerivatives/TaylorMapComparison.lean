import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.HasseDerivatives.CauchyBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.Defs

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy

open MvPowerSeries Finset

noncomputable section

variable {R : Type*} [CommRing R]

lemma coeff_oneVarExponent_zero_X_mul {S : Type*} [CommRing S] (Q : MvPowerSeries (Fin 1) S) :
    coeff (oneVarExponent 0) (X 0 * Q) = 0 := by
  rw [show oneVarExponent 0 = 0 from Finsupp.single_zero _, coeff_zero_X_mul]

lemma coeff_oneVarExponent_succ_X_mul {S : Type*} [CommRing S] (Q : MvPowerSeries (Fin 1) S) (n : ℕ) :
    coeff (oneVarExponent (n + 1)) (X 0 * Q) = coeff (oneVarExponent n) Q := by
  rw [X_def, coeff_monomial_mul, oneVarExponent_add, if_pos le_add_self, add_tsub_cancel_right, one_mul]

def mulGroupLawNestedSeries : MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R) := C (X 0) + X 0 + C (X 0) * X 0

lemma mulGroupLawNestedSeries_pow_vanish (N : ℕ) (H : MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R)) :
    ∀ n k, k + n < N → coeff (oneVarExponent k) (coeff (oneVarExponent n) (mulGroupLawNestedSeries ^ N * H)) = 0 := by
  induction N with
  | zero => intro n k h; omega
  | succ N ih =>
    intro n k h
    rw [pow_succ', mul_assoc]
    have expand : ∀ Q : MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R), ∀ n,
        coeff (oneVarExponent n) (mulGroupLawNestedSeries * Q) = X 0 * coeff (oneVarExponent n) Q + coeff (oneVarExponent n) (X 0 * Q) +
          X 0 * coeff (oneVarExponent n) (X 0 * Q) := by
      intro Q n
      simp only [mulGroupLawNestedSeries, add_mul, map_add, mul_assoc, coeff_C_mul]
    rw [expand]
    rcases n with _ | n
    · rw [coeff_oneVarExponent_zero_X_mul, mul_zero, add_zero, add_zero]
      rcases k with _ | k
      · exact coeff_oneVarExponent_zero_X_mul _
      · rw [coeff_oneVarExponent_succ_X_mul]
        exact ih 0 k (by omega)
    · rw [coeff_oneVarExponent_succ_X_mul, map_add, map_add]
      rcases k with _ | k
      · rw [coeff_oneVarExponent_zero_X_mul, coeff_oneVarExponent_zero_X_mul, ih n 0 (by omega)]
        simp
      · rw [coeff_oneVarExponent_succ_X_mul, coeff_oneVarExponent_succ_X_mul, ih (n + 1) k (by omega),
          ih n (k + 1) (by omega), ih n k (by omega)]
        simp

theorem ringHom_ext_iteratedMulGroupLaw (Φ Ψ : MvPowerSeries (Fin 1) R →+* MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R))
    (hC : ∀ a, Φ (C a) = Ψ (C a)) (hΦ : Φ (X 0) = mulGroupLawNestedSeries) (hΨ : Ψ (X 0) = mulGroupLawNestedSeries) : Φ = Ψ := by
  refine RingHom.ext fun f => MvPowerSeries.ext fun t => MvPowerSeries.ext fun s => ?_
  obtain ⟨n, rfl⟩ : ∃ n, t = oneVarExponent n := ⟨t 0, (oneVarExponent_apply t).symm⟩
  obtain ⟨k, rfl⟩ : ∃ k, s = oneVarExponent k := ⟨s 0, (oneVarExponent_apply s).symm⟩
  set N := k + n + 1 with hN
  set P : MvPowerSeries (Fin 1) R := ∑ j ∈ range N, C (coeff (oneVarExponent j) f) * X 0 ^ j with hP
  have hdvd : X 0 ^ N ∣ f - P := by
    rw [X_pow_dvd_iff]
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = oneVarExponent j := ⟨m 0, (oneVarExponent_apply m).symm⟩
    simp only [oneVarExponent_zero_apply] at hm
    rw [map_sub, hP, map_sum, Finset.sum_eq_single j]
    · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, sub_self]
    · intro b _ hb
      rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
      exact fun h => hb ((oneVarExponent_inj _ _).mp h).symm
    · intro hj
      exact absurd (Finset.mem_range.mpr hm) hj
  obtain ⟨g, hg⟩ := hdvd
  have hf : f = P + X 0 ^ N * g := by rw [← hg]; ring
  have hPP : Φ P = Ψ P := by
    simp only [hP, map_sum, map_mul, map_pow, hC, hΦ, hΨ]
  have e1 : Φ f = Φ P + mulGroupLawNestedSeries ^ N * Φ g := by
    calc Φ f = Φ (P + X 0 ^ N * g) := congrArg Φ hf
      _ = _ := by rw [map_add, map_mul, map_pow, hΦ]
  have e2 : Ψ f = Ψ P + mulGroupLawNestedSeries ^ N * Ψ g := by
    calc Ψ f = Ψ (P + X 0 ^ N * g) := congrArg Ψ hf
      _ = _ := by rw [map_add, map_mul, map_pow, hΨ]
  rw [e1, e2, hPP, map_add, map_add, map_add, map_add,
    mulGroupLawNestedSeries_pow_vanish N (Φ g) n k (by omega), mulGroupLawNestedSeries_pow_vanish N (Ψ g) n k (by omega)]

lemma De'_C (a : R) : hasseMulTaylor (C a : MvPowerSeries (Fin 1) R) = C (C a) := by
  refine MvPowerSeries.ext fun t => ?_
  obtain ⟨n, rfl⟩ : ∃ n, t = oneVarExponent n := ⟨t 0, (oneVarExponent_apply t).symm⟩
  have hCa : (C a : MvPowerSeries (Fin 1) R) = monomial (oneVarExponent 0) a := by
    rw [show oneVarExponent 0 = 0 from Finsupp.single_zero _, monomial_zero_eq_C_apply]
  rw [De'_coeff, oneVarExponent_zero_apply, coeff_C, hCa, seriesHasseDeriv_monomial]
  rcases n with _ | n
  · simp
  · rw [Nat.choose_eq_zero_of_lt (show 0 < n + 1 by omega)]
    simp

lemma De'_X_eq_T : hasseMulTaylor (X 0 : MvPowerSeries (Fin 1) R) = mulGroupLawNestedSeries := by
  rw [De'_X, mulGroupLawNestedSeries, oneAddXSeries, map_add, map_one, add_mul, one_mul, add_assoc]

lemma taylor_X_eq_T : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De.mulTaylorMap R (X 0) = mulGroupLawNestedSeries := by
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De.mulTaylorMap_apply, subst_X (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De.hasSubst_mulGroupLawSeries R)]
  simp only [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De.mulGroupLawSeries, map_add, map_mul, optionEquivLeft_X_some,
    optionEquivLeft_X_none]
  rw [mulGroupLawNestedSeries]
  congr 1
  · congr 1
    · exact AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De.renameUnitToFinOne_C _ _
    · exact rename_X _ _
  · congr 1
    · exact AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De.renameUnitToFinOne_C _ _
    · exact rename_X _ _

theorem De'_eq_taylor :
    (hasseMulTaylor : MvPowerSeries (Fin 1) R →+* _) = AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De.mulTaylorMap R :=
  ringHom_ext_iteratedMulGroupLaw _ _ (fun a => by rw [De'_C, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De.mulTaylorMap_C])
    De'_X_eq_T taylor_X_eq_T

theorem coeff_mulTaylorMap_eq_seriesHasseDeriv (f : MvPowerSeries (Fin 1) R) (m : ℕ) :
    coeff (Finsupp.single 0 m) (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De.mulTaylorMap R f) = oneAddXSeries ^ m * seriesHasseDeriv m f := by
  rw [← De'_eq_taylor, De'_coeff_single]

theorem taylor_coeff_bound {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (m : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {f : MvPowerSeries (Fin 1) K}
    (hf : f ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.tateAlgebraEqualRadius K 1 r) :
    coeff (Finsupp.single 0 m) (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De.mulTaylorMap K f) ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.tateAlgebraEqualRadius K 1 r ∧
      AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.polyradiusGaussNorm (fun _ : Fin 1 => r)
          (coeff (Finsupp.single 0 m) (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De.mulTaylorMap K f)) ≤
        (r ^ m)⁻¹ * AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  rw [← De'_eq_taylor]
  exact De'_coeff_bound m hr hr1 hf

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy
