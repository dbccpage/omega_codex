import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.FourierSupportCommutation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.MixedSpaceEmbeddingCoordinate
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.WhittakerRays GeneralLinearForms.DeterminantOperators

variable {k : Type} [Field k] [NumberField k]

theorem sS_apply_eq_ite_conj (σ : k →+* ℂ) (w : InfinitePlace k) (hw : InfinitePlace.mk σ = w) (x : EE k) :
    sS σ x = if h : w.IsReal then (x.1 ⟨w, h⟩ : ℂ)
      else if w.embedding = σ then x.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
      else conj (x.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩) := by
  subst hw; rfl

theorem one (σ : k →+* ℂ) : sS σ 1 = 1 := by
  unfold sS; split_ifs <;> simp

theorem mul (σ : k →+* ℂ) (x y : EE k) : sS σ (x * y) = sS σ x * sS σ y := by
  unfold sS; split_ifs <;> simp

theorem add (σ : k →+* ℂ) (x y : EE k) : sS σ (x + y) = sS σ x + sS σ y := by
  unfold sS; split_ifs <;> simp

theorem cont (σ : k →+* ℂ) : Continuous (sS σ) := by
  unfold sS; split_ifs
  · exact Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_fst)
  · exact (continuous_apply _).comp continuous_snd
  · exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_snd)

theorem smul (σ : k →+* ℂ) (r : ℝ) (x : EE k) : sS σ (r • x) = r * sS σ x := by
  unfold sS; split_ifs <;> simp

theorem sec (σ : k →+* ℂ) (c : ℂ) :
    sS σ (uS σ c) = if (InfinitePlace.mk σ).IsReal then (c.re : ℂ) else c := by
  unfold sS uS; split_ifs <;> simp

theorem placeSection_add (σ : k →+* ℂ) (c c' : ℂ) : uS σ (c + c') = uS σ c + uS σ c' := by
  unfold uS; split_ifs <;> simp [Pi.single_add]

theorem placeVector_real_mul (σ : k →+* ℂ) (r : ℝ) (c : ℂ) : uS σ (r * c) = r • uS σ c := by
  unfold uS; split_ifs <;> simp [Prod.smul_mk, ← Pi.single_smul]

theorem other (σ σ' : k →+* ℂ) (c : ℂ) (h : InfinitePlace.mk σ' ≠ InfinitePlace.mk σ) :
    sS σ' (uS σ c) = 0 := by
  unfold sS uS; split_ifs <;> simp [Pi.single_apply, h]

theorem cj (σ : k →+* ℂ) (x : EE k) : sS (ComplexEmbedding.conjugate σ) x = conj (sS σ x) := by
  rw [sS_apply_eq_ite_conj _ _ (InfinitePlace.mk_conjugate_eq σ), sS_apply_eq_ite_conj σ _ rfl]
  by_cases h : (InfinitePlace.mk σ).IsReal
  · simp [h]
  · have hne : ComplexEmbedding.conjugate σ ≠ σ := fun e =>
      h (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 e))
    rcases InfinitePlace.embedding_mk_eq σ with e | e
    · have : ¬ σ = ComplexEmbedding.conjugate σ := fun e' => hne e'.symm
      simp [h, e, this]
    · simp [h, e, hne]

theorem embeddingCoordinate_mixedEmbedding (σ : k →+* ℂ) (x : k) : sS σ (mixedEmbedding k x) = σ x := by
  unfold sS
  split_ifs with h h2
  · rw [mixedEmbedding.mixedEmbedding_apply_isReal, InfinitePlace.embedding_of_isReal_apply,
      InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 h)]
  · rw [mixedEmbedding.mixedEmbedding_apply_isComplex]; simp only [h2]
  · rw [mixedEmbedding.mixedEmbedding_apply_isComplex]
    rcases InfinitePlace.embedding_mk_eq σ with e | e
    · exact absurd e h2
    · simp only [e]; simp [ComplexEmbedding.conjugate_coe_eq]

theorem main : EmbeddingRingMapSection := fun k _ _ σ =>
  ⟨one σ, mul σ, add σ, cont σ, smul σ, sec σ, placeSection_add σ, placeVector_real_mul σ,
    fun σ' c h => other σ σ' c h, cj σ, embeddingCoordinate_mixedEmbedding σ⟩

end GeneralLinearForms.Proofs₂.MixedSpaceEmbeddingCoordinate
