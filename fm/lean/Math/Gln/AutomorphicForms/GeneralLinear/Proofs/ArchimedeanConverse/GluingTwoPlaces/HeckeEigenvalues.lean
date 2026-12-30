import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Components
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.KernelIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

variable [IsTotallyReal k] {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ} {a₁ b₁ : G k m → ℂ} {x₀ : G k m}
  {w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ}

theorem smT (D : Dat S u u' a sh shT ω a₁ b₁ x₀ w) (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k (m + 1)) (m₀ : G k m →₀ ℂ) (g : G k (m + 1)) :
    ∑' γ : RationalUnipotentCosets k m, (⨆ o ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1))), ‖ArchimedeanConverse.WhittakerProduct₂ w shT (uh (rat γ.out) * (g * o)) * aT a₁ ω m₀ x₀ (rat γ.out)‖ₑ) ≠ ⊤ := by
  have hle : ∀ γ : RationalUnipotentCosets k m, (⨆ o ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1))), ‖ArchimedeanConverse.WhittakerProduct₂ w shT (uh (rat γ.out) * (g * o)) * aT a₁ ω m₀ x₀ (rat γ.out)‖ₑ) ≤
      ∑ y ∈ m₀.support, ‖m₀ y‖ₑ * ⨆ o ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1))), ‖ArchimedeanConverse.WhittakerProduct₂ w sh (uh (rat γ.out) * tt C u u' g (x₀ * y) * o) * a₁ (rat γ.out * x₀)‖ₑ := by
    intro γ
    refine iSup₂_le fun o ho => ?_
    rw [termA D.spl w a₁ m₀ x₀ (g * o) (fun y => tt C u u' g (x₀ * y) * tt C u u' o 1)
      (fun y => tt_mul (tt_spec C u u' g (x₀ * y)) (tt_spec C u u' o 1)) _, Finsupp.sum]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [enorm_mul, ← mul_assoc (uh (rat γ.out))]
    gcongr
    exact le_iSup₂ (f := fun o (_ : o ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1)))) =>
      ‖ArchimedeanConverse.WhittakerProduct₂ w sh (uh (rat γ.out) * tt C u u' g (x₀ * y) * o) * a₁ (rat γ.out * x₀)‖ₑ) _ (mem_Om_two_of_tt hb ho (tt_spec C u u' o 1))
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.sum_ne_top.2 fun y _ => ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top enorm_ne_top (D.smA _)

theorem summable_whittaker_series (D : Dat S u u' a sh shT ω a₁ b₁ x₀ w) (hb : AdeleComponentProperties k) (O : OmApi k (m + 1)) (C : AdelicGLComponentProperties k (m + 1)) (m₀ : G k m →₀ ℂ) (g : G k (m + 1)) :
    Summable fun γ : RationalUnipotentCosets k m => ArchimedeanConverse.WhittakerProduct₂ w shT (uh (rat γ.out) * g) * aT a₁ ω m₀ x₀ (rat γ.out) :=
  summable_of_tsum_iSup_ne_top (fun (γ : RationalUnipotentCosets k m) g => ArchimedeanConverse.WhittakerProduct₂ w shT (uh (rat γ.out) * g) * aT a₁ ω m₀ x₀ (rat γ.out)) (BoundedEntriesSet₂ 2) (mem_of_mem_nhds O.nhd) g (smT D hb C m₀ g)

theorem continuous_uw₂ (D : Dat S u u' a sh shT ω a₁ b₁ x₀ w) (hb : AdeleComponentProperties k) (O : OmApi k (m + 1)) (C : AdelicGLComponentProperties k (m + 1)) (m₀ : G k m →₀ ℂ)
    (cW : Continuous (ArchimedeanConverse.WhittakerProduct₂ w shT)) : Continuous (uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT)) := by
  have e : uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT) = fun g => ∑' γ : RationalUnipotentCosets k m, ArchimedeanConverse.WhittakerProduct₂ w shT (uh (rat γ.out) * g) * aT a₁ ω m₀ x₀ (rat γ.out) :=
    funext fun g => uw_eq_tsum _ _ g
  rw [e]
  exact GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing.cont_of (fun (γ : RationalUnipotentCosets k m) g => ArchimedeanConverse.WhittakerProduct₂ w shT (uh (rat γ.out) * g) * aT a₁ ω m₀ x₀ (rat γ.out))
    (fun γ => (cW.comp (continuous_const_mul _)).mul continuous_const) (BoundedEntriesSet₂ 2) O.nhd Set.univ dense_univ fun g _ => smT D hb C m₀ g

theorem hkW (C : AdelicGLComponentProperties k n) {v : Pl k} {t : GL (Fin n) (v.adicCompletion k)} (hf : (MulAction.orbit (KO v n) (t : _ ⧸ KO v n)).Finite)
    {shT : G k n → ℂ} (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) {l : ℂ} (hl : ∀ X, hecke v t shT X = l * shT X) (X : G k n) :
    hecke v t (ArchimedeanConverse.WhittakerProduct₂ w shT) X = l * ArchimedeanConverse.WhittakerProduct₂ w shT X := by
  have := hl X
  unfold hecke at this ⊢
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at this ⊢
  unfold ArchimedeanConverse.WhittakerProduct₂
  have e : ∀ (h : GL (Fin n) (v.adicCompletion k)) τ, gr τ (X * finitePlaceEmbedding v h) = gr τ X := fun h τ =>
    GeneralLinearForms.GodementJacquet.WhittakerCharacterFactorisation.gr_eq τ (by rw [map_mul, (C.jF v h).1, mul_one])
  simp only [e]
  rw [← Finset.mul_sum, this]
  ring

theorem hkA (D : Dat S u u' a sh shT ω a₁ b₁ x₀ w) (hb : AdeleComponentProperties k) (O : OmApi k (m + 1)) (C : AdelicGLComponentProperties k (m + 1)) (m₀ : G k m →₀ ℂ)
    {v : Pl k} {t : GL (Fin (m + 1)) (v.adicCompletion k)} (hf : (MulAction.orbit (KO v (m + 1)) (t : _ ⧸ KO v (m + 1))).Finite)
    {l : ℂ} (hl : ∀ X, hecke v t shT X = l * shT X) (g : G k (m + 1)) :
    hecke v t (uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT)) g = l * uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT) g := by
  unfold hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  simp only [uw_eq_tsum]
  rw [← Summable.tsum_finsetSum (fun h _ => summable_whittaker_series D hb O C m₀ _), ← tsum_mul_left]
  refine tsum_congr fun γ => ?_
  have := hkW C hf w hl (uh (rat γ.out) * g)
  unfold hecke at this
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at this
  simp only [mul_assoc] at this
  rw [← Finset.sum_mul, this, mul_assoc]

end GeneralLinearForms.Proofs₂.WhittakerSeriesGluing
