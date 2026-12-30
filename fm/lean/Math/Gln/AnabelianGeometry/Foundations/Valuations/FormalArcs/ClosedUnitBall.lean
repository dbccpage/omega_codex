import Mathlib

noncomputable section
open Classical
open scoped WithZero

namespace PadicSections.G.FunctionFieldLanglands.RankOneNormInvariance

variable (F : Type) [Field F]

instance nontriv : (Valued.v : Valuation (LaurentSeries F) ℤᵐ⁰).IsNontrivial :=
  ⟨⟨HahnSeries.single 1 1, by
    rw [LaurentSeries.valuation_single_zpow]
    refine ⟨by simp, ?_⟩
    simp [WithZero.exp]
    decide⟩⟩

instance rk : (Valued.v : Valuation (LaurentSeries F) ℤᵐ⁰).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two

instance nontriviallyNormedFieldStructure : NontriviallyNormedField (LaurentSeries F) := Valued.toNontriviallyNormedField (LaurentSeries F) ℤᵐ⁰

example : CompleteSpace (LaurentSeries F) := inferInstance

instance um : IsUltrametricDist (LaurentSeries F) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (Valued.isNonarchimedean_norm (LaurentSeries F) ℤᵐ⁰)

abbrev LaurentSeriesAlgClosure := AlgebraicClosure (LaurentSeries F)

instance nfO : NormedField (LaurentSeriesAlgClosure F) := spectralNorm.normedField (LaurentSeries F) (LaurentSeriesAlgClosure F)

variable {F}

theorem norm_coe_le (f : PowerSeries F) : ‖(f : LaurentSeries F)‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff]
  exact (LaurentSeries.val_le_one_iff_eq_coe F _).2 ⟨f, rfl⟩

theorem norm_coe_lt (f : PowerSeries F) :
    ‖(f : LaurentSeries F)‖ < 1 ↔ PowerSeries.constantCoeff f = 0 := by
  rw [Valued.toNormedField.norm_lt_one_iff, ← LaurentSeries.coe_algebraMap,
    LaurentSeries.valuation_def, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  show f ∈ Ideal.span {PowerSeries.X} ↔ _
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

theorem exists_coe (x : LaurentSeries F) (hx : ‖x‖ ≤ 1) : ∃ f : PowerSeries F, (f : LaurentSeries F) = x := by
  rw [Valued.toNormedField.norm_le_one_iff] at hx
  exact (LaurentSeries.val_le_one_iff_eq_coe F _).1 hx

instance umO : IsUltrametricDist (LaurentSeriesAlgClosure F) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := LaurentSeries F) (L := LaurentSeriesAlgClosure F))

def ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F) where
  carrier := {w | ‖w‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' w := by
    by_cases h : ‖w‖ ≤ 1
    · exact Or.inl h
    · right
      show ‖w⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

theorem mem_closedUnitBallSubring_iff (w : LaurentSeriesAlgClosure F) : w ∈ (ClosedUnitBallSubring₁₅ : ValuationSubring (LaurentSeriesAlgClosure F)) ↔ ‖w‖ ≤ 1 := Iff.rfl

theorem norm_alg (x : LaurentSeries F) : ‖algebraMap (LaurentSeries F) (LaurentSeriesAlgClosure F) x‖ = ‖x‖ :=
  spectralNorm_extends x

theorem norm_aut (σ : LaurentSeriesAlgClosure F ≃ₐ[LaurentSeries F] LaurentSeriesAlgClosure F) (w : LaurentSeriesAlgClosure F) : ‖σ w‖ = ‖w‖ :=
  (spectralNorm_eq_of_equiv σ w).symm

end PadicSections.G.FunctionFieldLanglands.RankOneNormInvariance
