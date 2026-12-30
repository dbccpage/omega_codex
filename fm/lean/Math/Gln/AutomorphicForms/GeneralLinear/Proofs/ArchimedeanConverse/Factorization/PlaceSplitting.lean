import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EmbeddingContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.UnipotentProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FactorizationKernelMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem E_s (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (i j : k →+* ℂ) (x : ℝ) : A.E (A.s j x) i = if i = j then x else 0 := by
  show A.E (A.E.symm (Pi.single j x)) i = _
  rw [RingEquiv.apply_symm_apply, Pi.single_apply]

theorem realComponent_val (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (i : k →+* ℂ) (x : GL (Fin n) (EE k)) (a b : Fin n) : (A.gI i x).val a b = A.E (x.val a b) i := rfl

theorem realEmbed_val (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (j : k →+* ℂ) (x : GL (Fin n) ℝ) (a b : Fin n) :
    (A.infinitePlaceEmbedding₃ j x).val a b = (1 : Matrix (Fin n) (Fin n) (EE k)) a b + A.s j ((x.val - 1) a b) := rfl

theorem realComponent_realEmbed (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (i j : k →+* ℂ) (x : GL (Fin n) ℝ) : A.gI i (A.infinitePlaceEmbedding₃ j x) = if i = j then x else 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [realComponent_val, realEmbed_val, map_add, Pi.add_apply, E_s]
  have h1 : A.E ((1 : Matrix (Fin n) (Fin n) (EE k)) a b) i = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  rw [h1]
  by_cases h : i = j
  · simp [h]
  · simp [h]

theorem ext_realComponent (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) {x y : GL (Fin n) (EE k)} (h : ∀ i, A.gI i x = A.gI i y) : x = y := by
  refine Units.ext (Matrix.ext fun a b => A.E.injective (funext fun i => ?_))
  rw [← realComponent_val, ← realComponent_val, h]

theorem placeComponent_placeEmbed (hc : St_cmp) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (i j : k →+* ℂ) (x : GL (Fin n) ℝ) : gA A i (jA A j x : G k n) = if i = j then x else 1 := by
  show A.gI i (glInfiniteComponent (jE (A.infinitePlaceEmbedding₃ j x))) = _
  rw [((hc k n).jE _).1, realComponent_realEmbed]

theorem localComponent_placeEmbed (hc : St_cmp) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (j : k →+* ℂ) (x : GL (Fin n) ℝ) (v : Pl k) : gv v (jA A j x : G k n) = 1 :=
  ((hc k n).jE _).2 v

theorem ginf_jA_eq_jI (hc : St_cmp) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (j : k →+* ℂ) (x : GL (Fin n) ℝ) : glInfiniteComponent (jA A j x : G k n) = A.infinitePlaceEmbedding₃ j x :=
  ((hc k n).jE _).1

theorem comm_at (hc : St_cmp) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) {τ : k →+* ℂ} {g : G k n} (hg : gA A τ g = 1) (x : GL (Fin n) ℝ) :
    g * jA A τ x = jA A τ x * g := by
  refine (hc k n).ext _ _ (ext_realComponent A fun i => ?_) fun v => ?_
  · rw [map_mul, map_mul, map_mul, map_mul, ginf_jA_eq_jI hc, realComponent_realEmbed]
    by_cases h : i = τ
    · subst h
      have : A.gI i (glInfiniteComponent g) = 1 := hg
      rw [this]; simp
    · simp [h]
  · rw [map_mul, map_mul, localComponent_placeEmbed hc, mul_one, one_mul]

theorem blockEmbed_realEmbed (hm : St_mat) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (h : GL (Fin m) ℝ) :
    up m.le_succ (A.infinitePlaceEmbedding₃ τ h) = A.infinitePlaceEmbedding₃ τ (up m.le_succ h) := by
  refine ext_realComponent A fun i => ?_
  have e : A.gI i (up m.le_succ (A.infinitePlaceEmbedding₃ τ h)) = up m.le_succ (A.gI i (A.infinitePlaceEmbedding₃ τ h)) := ((hm (EE k) (m + 1)).map _ _).2.1 m m.le_succ _
  rw [e, realComponent_realEmbed, realComponent_realEmbed]
  by_cases h' : i = τ
  · simp [h']
  · simp [h']

theorem uh_jA_eq_jA_up (hc : St_cmp) (hm : St_mat) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (h : GL (Fin m) ℝ) :
    uh (jA A τ h : G k m) = jA A τ (up m.le_succ h) := by
  show up m.le_succ (jE (A.infinitePlaceEmbedding₃ τ h) : G k m) = jE (A.infinitePlaceEmbedding₃ τ (up m.le_succ h))
  rw [GeneralLinearForms.Proofs₂.TestFunctionConstruction.upperBlock_archEmbedding hc hm, blockEmbed_realEmbed hm]

theorem peel (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (x : GL (Fin n) (EE k)) :
    ∃ x', x = A.infinitePlaceEmbedding₃ τ (A.gI τ x) * x' ∧ A.gI τ x' = 1 ∧ ∀ i, i ≠ τ → A.gI i x' = A.gI i x := by
  refine ⟨(A.infinitePlaceEmbedding₃ τ (A.gI τ x))⁻¹ * x, by group, ?_, fun i hi => ?_⟩
  · rw [map_mul, map_inv, realComponent_realEmbed]; simp
  · rw [map_mul, map_inv, realComponent_realEmbed]; simp [hi]

end GeneralLinearForms.Proofs₂.FactorizationKernelMean
