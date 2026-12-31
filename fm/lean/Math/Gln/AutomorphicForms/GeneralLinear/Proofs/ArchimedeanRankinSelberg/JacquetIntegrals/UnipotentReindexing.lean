import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.JacquetIntegrals.MeasurePreservingShear
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.JacquetIntegrals.UnipotentBlockDecomposition

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetUnipotentFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {n₁ n₂ : ℕ}

def ε (n₁ n₂ : ℕ) : Fin n₂ ⊕ Fin n₁ ≃ Fin (n₁ + n₂) := finSumFinEquiv.trans (finCongr (Nat.add_comm n₂ n₁))
theorem ε_l (a : Fin n₂) : (ε n₁ n₂ (Sum.inl a)).val = a.val := by simp [ε]
theorem ε_r (b : Fin n₁) : (ε n₁ n₂ (Sum.inr b)).val = n₂ + b.val := by simp [ε, Nat.add_comm]
theorem reindex_inl_lt_inl_iff {a b : Fin n₂} : ε n₁ n₂ (Sum.inl a) < ε n₁ n₂ (Sum.inl b) ↔ a < b := by rw [Fin.lt_def, Fin.lt_def, ε_l, ε_l]
theorem reindex_inr_lt_inr_iff {a b : Fin n₁} : ε n₁ n₂ (Sum.inr a) < ε n₁ n₂ (Sum.inr b) ↔ a < b := by rw [Fin.lt_def, Fin.lt_def, ε_r, ε_r]; omega
theorem lt_lr (a : Fin n₂) (b : Fin n₁) : ε n₁ n₂ (Sum.inl a) < ε n₁ n₂ (Sum.inr b) := by rw [Fin.lt_def, ε_l, ε_r]; omega

def κf : J n₁ n₂ → T (n₁ + n₂)
  | Sum.inl (Sum.inl p) => ⟨(ε n₁ n₂ (Sum.inr p.1.1), ε n₁ n₂ (Sum.inr p.1.2)), reindex_inr_lt_inr_iff.2 p.2⟩
  | Sum.inl (Sum.inr p) => ⟨(ε n₁ n₂ (Sum.inl p.1.1), ε n₁ n₂ (Sum.inl p.1.2)), reindex_inl_lt_inl_iff.2 p.2⟩
  | Sum.inr q => ⟨(ε n₁ n₂ (Sum.inl q.1), ε n₁ n₂ (Sum.inr q.2)), lt_lr _ _⟩

theorem κ_bij : Function.Bijective (κf : J n₁ n₂ → T (n₁ + n₂)) := by
  constructor
  · rintro ((⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩) | ⟨a, b⟩) ((⟨⟨c, d⟩, h'⟩ | ⟨⟨c, d⟩, h'⟩) | ⟨c, d⟩) hh <;>
      simp only [κf, Subtype.mk.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
        and_false, false_and] at hh <;> obtain ⟨rfl, rfl⟩ := hh <;> rfl
  · rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨s, rfl⟩ := (ε n₁ n₂).surjective x
    obtain ⟨t, rfl⟩ := (ε n₁ n₂).surjective y
    rcases s with a | a <;> rcases t with b | b
    · exact ⟨Sum.inl (Sum.inr ⟨(a, b), reindex_inl_lt_inl_iff.1 h⟩), rfl⟩
    · exact ⟨Sum.inr (a, b), rfl⟩
    · exact absurd h (not_lt.2 (lt_lr b a).le)
    · exact ⟨Sum.inl (Sum.inl ⟨(a, b), reindex_inr_lt_inr_iff.1 h⟩), rfl⟩

def κ (n₁ n₂ : ℕ) : J n₁ n₂ ≃ T (n₁ + n₂) := Equiv.ofBijective κf κ_bij

def P (n₁ n₂ : ℕ) : (J n₁ n₂ → ℝ) ≃ᵐ (T (n₁ + n₂) → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (κ n₁ n₂)
theorem mp_P (μ : Measure ℝ) [SigmaFinite μ] : MeasurePreserving (P n₁ n₂) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
  measurePreserving_piCongrLeft (fun _ => μ) (κ n₁ n₂)
theorem P_κ (u : J n₁ n₂ → ℝ) (i) : P n₁ n₂ u (κf i) = u i :=
  Equiv.piCongrLeft_apply_apply (fun _ => ℝ) (κ n₁ n₂) u i

def UnipotentBlockMatrix (z : Z n₁ n₂) : Matrix (Fin n₂ ⊕ Fin n₁) (Fin n₂ ⊕ Fin n₁) ℝ :=
  fromBlocks (nN z.1.2 : GL (Fin n₂) ℝ).val ((nN z.1.2 : GL (Fin n₂) ℝ).val * of z.2) 0 (nN z.1.1 : GL (Fin n₁) ℝ).val
def F (z : Z n₁ n₂) : T (n₁ + n₂) → ℝ := P n₁ n₂ (ShE n₁ n₂ ((Q n₁ n₂).symm z))

theorem nN_lt {n : ℕ} (x : T n → ℝ) {a b : Fin n} (h : a < b) : (nN x : GL (Fin n) ℝ).val a b = x ⟨(a, b), h⟩ := by
  rw [GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_val]; unfold GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.UpperUnitriangularMatrix₂; rw [if_neg (ne_of_lt h), dif_pos h]

theorem F_val (z : Z n₁ n₂) (s t) (h : ε n₁ n₂ s < ε n₁ n₂ t) : F z ⟨(ε n₁ n₂ s, ε n₁ n₂ t), h⟩ = UnipotentBlockMatrix z s t := by
  rcases s with a | a <;> rcases t with b | b
  · exact (P_κ _ (Sum.inl (Sum.inr ⟨(a, b), reindex_inl_lt_inl_iff.1 h⟩))).trans (nN_lt _ _).symm
  · exact P_κ _ (Sum.inr (a, b))
  · exact absurd h (not_lt.2 (lt_lr b a).le)
  · exact (P_κ _ (Sum.inl (Sum.inl ⟨(a, b), reindex_inr_lt_inr_iff.1 h⟩))).trans (nN_lt _ _).symm

theorem Ny_eq_ite_of_le (z : Z n₁ n₂) (s t) (h : ε n₁ n₂ t ≤ ε n₁ n₂ s) : UnipotentBlockMatrix z s t = if s = t then 1 else 0 := by
  rcases s with a | a <;> rcases t with b | b
  · have := GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_uni z.1.2 a b (not_lt.1 fun h' => not_lt.2 h (reindex_inl_lt_inl_iff.2 h'))
    simpa [UnipotentBlockMatrix] using this
  · exact absurd (lt_lr a b) (not_lt.2 h)
  · simp [UnipotentBlockMatrix]
  · have := GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_uni z.1.1 a b (not_lt.1 fun h' => not_lt.2 h (reindex_inr_lt_inr_iff.2 h'))
    simpa [UnipotentBlockMatrix] using this

theorem nN_F (z : Z n₁ n₂) : (nN (F z) : GL (Fin (n₁ + n₂)) ℝ).val = reindex (ε n₁ n₂) (ε n₁ n₂) (UnipotentBlockMatrix z) := by
  ext x y
  obtain ⟨s, rfl⟩ := (ε n₁ n₂).surjective x
  obtain ⟨t, rfl⟩ := (ε n₁ n₂).surjective y
  rw [GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_val]; unfold GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.UpperUnitriangularMatrix₂
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  by_cases h : ε n₁ n₂ s < ε n₁ n₂ t
  · rw [if_neg (ne_of_lt h), dif_pos h, F_val]
  · rw [dif_neg h, Ny_eq_ite_of_le z s t (not_lt.1 h)]
    simp only [EmbeddingLike.apply_eq_iff_eq]

end GeneralLinearForms.Proofs₂.JacquetUnipotentFactorization
