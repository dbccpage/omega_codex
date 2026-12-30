import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ComplexPlaceCoordinate
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

def fb (P : Prop) : ℂ →L[ℝ] ℂ := if P then ContinuousLinearMap.id ℝ ℂ else conjCLE.toContinuousLinearMap

theorem fb_eq_ite_conj (P : Prop) (z : ℂ) : fb P z = if P then z else conj z := by
  unfold fb; split_ifs <;> simp

section
variable {k : Type} [Field k] [NumberField k]

theorem ext_eq (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℂ) (he : Continuous e)
    (hτ : ∀ x : k, e (algebraMap k _ x) = τ x) (z : (InfinitePlace.mk τ).Completion) :
    extensionEmbedding (InfinitePlace.mk τ) z = fb ((InfinitePlace.mk τ).embedding = τ) (e z) := by
  have hc : Continuous (extensionEmbedding (InfinitePlace.mk τ)) :=
    (isometry_extensionEmbedding _).continuous
  rw [fb_eq_ite_conj]
  split_ifs with h
  · induction z using induction_on with
    | hp => exact isClosed_eq hc he
    | ih a =>
      rw [extensionEmbedding_coe, h]
      exact (hτ (WithAbs.equiv _ a)).symm
  · have h2 : ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding = τ := by
      rcases (InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk τ))) with h1 | h1
      · exact absurd h1 h
      · exact h1
    induction z using induction_on with
    | hp => exact isClosed_eq hc (Complex.continuous_conj.comp he)
    | ih a =>
      have key : ∀ y : k, (InfinitePlace.mk τ).embedding y = conj (τ y) := fun y => by
        have := RingHom.congr_fun h2 y
        rw [ComplexEmbedding.conjugate_coe_eq] at this
        rw [← this, Complex.conj_conj]
      rw [extensionEmbedding_coe, show e a = τ (WithAbs.equiv _ a) from hτ _]
      exact key _

theorem cz_pinf_eq_extensionEmbedding (w : InfinitePlace k) (y : Ad k) : cz w (pinf y) = extensionEmbedding w (y.1 w) := by
  unfold cz
  split_ifs with h
  · exact extensionEmbeddingOfIsReal_apply h (y.1 w)
  · rfl

def Psi (w : InfinitePlace k) : Ad k →+* ℂ :=
  (extensionEmbedding w).comp ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))

theorem cz_pinf_eq_Psi (w : InfinitePlace k) (y : Ad k) : cz w (pinf y) = Psi w y := cz_pinf_eq_extensionEmbedding w y

theorem no_real (w : InfinitePlace k) (hw : w.IsComplex) (e : w.Completion ≃+* ℝ) : False := by
  let ι := ringEquivComplexOfIsComplex hw
  have h : e (ι.symm I) * e (ι.symm I) = -1 := by
    rw [← map_mul, ← map_mul, I_mul_I, map_neg, map_one, map_neg, map_one]
  nlinarith [mul_self_nonneg (e (ι.symm I))]

end

end GeneralLinearForms.Proofs₂.ComplexPlaceCoordinate
