import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.FormOperations.ContinuousOrbitVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Translation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelCuspidalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.ContinuousOrbitVectors

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem deeper (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : IsModulus₂ S M) :
    ∃ M' : (Ad k)ˣ, IsModulus₂ S M' ∧ (∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) ∧ ∀ v ∈ S, ‖pv v M'.val‖ < 1 := by
  obtain ⟨N, hN, hN1⟩ := GeneralLinearForms.Proofs₂.WhittakerSeriesGluing.exM hb S 1 one_pos
  have e : ∀ v, ‖pv v (M * N).val‖ = ‖pv v M.val‖ * ‖pv v N.val‖ := fun v => by
    rw [Units.val_mul, map_mul, norm_mul]
  refine ⟨M * N, ⟨by rw [Units.val_mul, map_mul, hM.1, hN.1, one_mul], fun v => ?_, fun v hv => ?_⟩, fun v => ?_, fun v hv => ?_⟩
  · rw [e]; exact mul_le_one₀ (hM.2.1 v) (norm_nonneg _) (hN.2.1 v)
  · rw [e, hM.2.2 v hv, hN.2.2 v hv, one_mul]
  · rw [e]; exact mul_le_of_le_one_right (norm_nonneg _) (hN.2.1 v)
  · rw [e]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hM.2.1 v)) (hN1 v hv).1

theorem lev_deeper (M M' : (Ad k)ˣ) (h : ∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) (φ : G k n → ℂ) (hL : Lev Set.univ M φ) :
    Lev Set.univ M' φ := fun y g hy =>
  hL y g ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (h v)⟩⟩

theorem lev_empty (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) (φ : G k n → ℂ) : Lev ∅ M φ := by
  intro y g hy
  have h1 : glInfiniteComponent y = 1 := by
    apply Units.ext
    have := norm_le_zero_iff.1 hy.1
    rw [sub_eq_zero] at this
    rw [this]; rfl
  have : y = 1 := C.ext y 1 (by rw [h1, map_one]) fun v => by rw [hy.2.1 v (Set.notMem_empty v), map_one]
  rw [this, mul_one]

theorem archimedeanEmbedding_comm_of_supported (C : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (y : G k n) (hy : IsTrivialOffPlaces S y) (x : GL (Fin n) (EE k)) :
    jE x * y = y * jE x := by
  refine C.ext _ _ ?_ fun v => ?_
  · rw [map_mul, map_mul, hy.1, mul_one, one_mul]
  · rw [map_mul, map_mul, (C.jE x).2 v, mul_one, one_mul]

theorem co_tr (C : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (y : G k n) (hy : IsTrivialOffPlaces S y) (φ : AdelicBoundedContinuous k n)
    (h : Continuous fun x : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE x) φ) : Continuous fun x : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE x) (RightTranslationOperator₂ y φ) := by
  have h1 : Continuous fun x : GL (Fin n) (EE k) => RightTranslationOperator₂ y (RightTranslationOperator₂ (jE x) φ) := (RightTranslationOperator₂ y).continuous.comp h
  refine h1.congr fun x => ?_
  rw [right_translate_right_translate, right_translate_right_translate, archimedeanEmbedding_comm_of_supported C S y hy x]

theorem lift (C : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (V₀ : Submodule ℂ (AdelicBoundedContinuous k n)) (φ₀ : AdelicBoundedContinuous k n) (h0 : φ₀ ∈ V₀)
    (hst : ∀ y w, IsTrivialOffPlaces S y → w ∈ V₀ → RightTranslationOperator₂ y w ∈ V₀) (hc : Continuous fun x : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE x) φ₀)
    (ψ : G k n → ℂ) (hψ : ψ ∈ spn S (φ₀ : G k n → ℂ)) :
    ∃ w : AdelicBoundedContinuous k n, w ∈ V₀ ∧ (Continuous fun x : GL (Fin n) (EE k) => RightTranslationOperator₂ (jE x) w) ∧ (w : G k n → ℂ) = ψ := by
  unfold spn at hψ
  induction hψ using Submodule.span_induction with
  | mem ψ h =>
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨RightTranslationOperator₂ y φ₀, hst y _ hy h0, co_tr C S y hy φ₀ hc, rfl⟩
  | zero => exact ⟨0, V₀.zero_mem, by simpa only [map_zero] using continuous_const, rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨u, hu, hu', rfl⟩ := ha
    obtain ⟨v, hv, hv', rfl⟩ := hb
    exact ⟨u + v, V₀.add_mem hu hv, by simp only [map_add]; exact hu'.add hv', rfl⟩
  | smul c a _ ha =>
    obtain ⟨u, hu, hu', rfl⟩ := ha
    exact ⟨c • u, V₀.smul_mem c hu, by simp only [map_smul]; exact hu'.const_smul c, rfl⟩

end GeneralLinearForms.Proofs₂.LevelCuspidalVectors
