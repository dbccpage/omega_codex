import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.PeriodConstant
set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical

theorem ArtinAllFieldsLemmas.KatzPeriodConstant.conj_notMem (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ)
    (h : IsTotallyComplex E) (K : Type) [Field K] [NumberField K] [Algebra E K] (σ : K →+* ℂ)
    (hσ : σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K) : ComplexEmbedding.conjugate σ ∉ ArtinAllFieldsProofs.Z.Φ E ιE K := by
  intro hc
  simp only [ArtinAllFieldsProofs.Z.Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hc
  have hreal : ComplexEmbedding.IsReal ιE := by
    rw [ComplexEmbedding.isReal_iff]
    conv_rhs => rw [← hc]
    rw [← hσ]
    ext x
    simp [ComplexEmbedding.conjugate_coe_eq]
  have := h
  exact InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex (InfinitePlace.mk ιE))
    ⟨ιE, hreal, rfl⟩

theorem ArtinAllFieldsProofs.Z.X.headPerConst_holds : ArtinAllFieldsProofs.Z.X.HeadPerConst := by
  unfold ArtinAllFieldsProofs.Z.X.HeadPerConst
  intro p _ ι E _ _ ιE hStd K _ _ _ k hk
  unfold ArtinSoluble.X.Katz.per ArtinAllFieldsProofs.Z.Per
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ hσ => ?_
  have hc := ArtinAllFieldsLemmas.KatzPeriodConstant.conj_notMem E ιE hStd.imag K σ hσ
  have h1 := (hk σ).1 hσ
  have h2 := (hk (ComplexEmbedding.conjugate σ)).2 hc
  unfold ArtinAllFieldsProofs.Z.X.degOf
  rw [if_pos hσ, if_neg hc]
  have e1 : (((k σ - 1).toNat + 1 * 1 : ℕ) : ℤ) = k σ := by omega
  have e2 : (((-k (ComplexEmbedding.conjugate σ)).toNat : ℕ) : ℤ) = -k (ComplexEmbedding.conjugate σ) := by omega
  rw [← zpow_natCast, e1, ← zpow_natCast _ (-k (ComplexEmbedding.conjugate σ)).toNat, e2, inv_zpow, ← zpow_neg]
  ring
