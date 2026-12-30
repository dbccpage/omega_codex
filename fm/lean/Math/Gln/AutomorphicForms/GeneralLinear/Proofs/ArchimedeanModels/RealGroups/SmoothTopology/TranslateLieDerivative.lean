import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.AdjointCoefficientBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.PlaceEmbedding

open Complex Matrix RamanujanSelberg MeasureTheory

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothModerateGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.RankinSelbergDefinitions

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def SmoothStableProperties (A : UniformInfinitePlaces k 𝕜 ι) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) : Prop := ∀ v ∈ 𝒱, (∀ y, RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) v ∈ 𝒱) ∧ IsSmoothAtInfinity₄ A v ∧ ∀ (i : ι) (p : Q n),
  vectorDerivative (RepresentationAtInfinitePlace A i) p v ∈ 𝒱 ∧ ⇑(vectorDerivative (RepresentationAtInfinitePlace A i) p v) = lie (jA A i) (RealBasisElement p) v ∧
  ∀ v' ∈ 𝒱, ∀ a : ℂ, vectorDerivative (RepresentationAtInfinitePlace A i) p (a • v + v') = a • vectorDerivative (RepresentationAtInfinitePlace A i) p v + vectorDerivative (RepresentationAtInfinitePlace A i) p v'

variable {A : UniformInfinitePlaces k 𝕜 ι} {𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)}

def evalAtPoint₂ (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) (x : G k n) : 𝒱 →ₗ[ℂ] ℂ where
  toFun u := (u : AdelicBoundedContinuous k n) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem exists_linearMap_lieDerivative (h : SmoothStableProperties A 𝒱) (j : ι) (p : Q n) : ∃ T : 𝒱 →ₗ[ℂ] 𝒱, ∀ v : 𝒱, ⇑(T v : AdelicBoundedContinuous k n) = lie (jA A j) (RealBasisElement p) v := by
  have h0 : vectorDerivative (RepresentationAtInfinitePlace A j) p (0 : AdelicBoundedContinuous k n) = 0 := by
    have := (h 0 𝒱.zero_mem).2.2 j p |>.2.2 0 𝒱.zero_mem 1
    simpa using this
  refine ⟨{ toFun := fun v => ⟨vectorDerivative (RepresentationAtInfinitePlace A j) p v, ((h v v.2).2.2 j p).1⟩, map_add' := fun v v' => Subtype.ext ?_, map_smul' := fun c v => Subtype.ext ?_ },
    fun v => ((h v v.2).2.2 j p).2.1⟩
  · have := ((h v v.2).2.2 j p).2.2 v' v'.2 1
    simpa using this
  · have := ((h v v.2).2.2 j p).2.2 0 𝒱.zero_mem c
    simpa [h0] using this

theorem exists_linearMap_word (h : SmoothStableProperties A 𝒱) (w : List (ι × Q n)) : ∃ T : 𝒱 →ₗ[ℂ] 𝒱, ∀ v : 𝒱, ⇑(T v : AdelicBoundedContinuous k n) = archVectorFieldWord A w v := by
  induction w with
  | nil => exact ⟨LinearMap.id, fun _ => rfl⟩
  | cons P w ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨D, hD⟩ := exists_linearMap_lieDerivative h P.1 P.2
    exact ⟨D ∘ₗ T, fun v => by
      change ⇑(D (T v) : AdelicBoundedContinuous k n) = lie (jA A P.1) (RealBasisElement P.2) (archVectorFieldWord A w v)
      rw [hD, hT]⟩

theorem archVectorFieldWord_append_singleton₂ (w : List (ι × Q n)) (P : ι × Q n) (u : G k n → ℂ) : archVectorFieldWord A (w ++ [P]) u = archVectorFieldWord A w (lie (jA A P.1) (RealBasisElement P.2) u) := by
  simp [archVectorFieldWord, List.foldr_append, RealBasisElement]

theorem step (h : SmoothStableProperties A 𝒱) (i j : ι) (p : Q n) {g : GL (Fin n) 𝕜} {C : ℝ} (hC : 1 ≤ C) (hg : HasEntriesBoundedBy C g) : ∃ κ : Q n → ℝ,
    ∑ q, |κ q| ≤ (2 * (n : ℝ) ^ 2 + 1) * C ^ 2 ∧ ∀ v ∈ 𝒱, ∀ x, lie (jA A j) (RealBasisElement p) (RepresentationAtInfinitePlace A i g v) x = ∑ q, (κ q : ℂ) * lie (jA A j) (RealBasisElement q) v (x * jA A i g) := by
  classical
  by_cases hj : j = i
  · subst hj
    refine ⟨_, sum_abs_adjoint_coeff_le hg hC p, fun v hv x => ?_⟩
    have hs : SmoothAt (jA A j) (v : G k n → ℂ) := ((h v hv).2.1 []).2.2 j
    rw [← lie_dec (jA A j) hs, ← lie_conj]
    rfl
  · refine ⟨fun q => if q = p then 1 else 0, ?_, fun v _ x => ?_⟩
    · have : ∑ q : Q n, |(if q = p then (1 : ℝ) else 0)| = 1 := by
        rw [Finset.sum_eq_single p] <;> simp +contextual
      rw [this]
      nlinarith [sq_nonneg (n : ℝ), sq_nonneg C]
    · rw [Finset.sum_eq_single p (by intro q _ hq; simp [hq]) (by simp)]
      simp only [if_true, Complex.ofReal_one, one_mul]
      have e : ∀ y : GL (Fin n) 𝕜, (RepresentationAtInfinitePlace A i g v : G k n → ℂ) (x * jA A j y) = v (x * jA A i g * jA A j y) := fun y => by
        change v (x * jA A j y * jA A i g) = _
        rw [mul_assoc, mul_assoc, GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.jA_mul_comm_of_ne A hj]
      unfold lie
      simp only [e]

end GeneralLinearForms.Proofs₂.SmoothModerateGrowth
