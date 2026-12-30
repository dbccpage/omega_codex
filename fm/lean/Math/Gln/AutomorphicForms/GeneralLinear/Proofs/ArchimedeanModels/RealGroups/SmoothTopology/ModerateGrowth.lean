import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.TranslateLieDerivative

open Complex Matrix RamanujanSelberg MeasureTheory

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothModerateGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.RankinSelbergDefinitions

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
variable {A : UniformInfinitePlaces k 𝕜 ι} {𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)}

theorem ind (h : SmoothStableProperties A 𝒱) (i : ι) {g : GL (Fin n) 𝕜} {C : ℝ} (hC : 1 ≤ C) (hg : HasEntriesBoundedBy C g) (m : ℕ) :
    ∀ w : List (ι × Q n), w.length = m → ∀ v ∈ 𝒱, ∀ B : ℝ, (∀ w' : List (ι × Q n), w'.length = m → ∀ x, ‖archVectorFieldWord A w' v x‖ ≤ B) →
    ∀ x, ‖archVectorFieldWord A w (RepresentationAtInfinitePlace A i g v) x‖ ≤ ((2 * (n : ℝ) ^ 2 + 1) * C ^ 2) ^ m * B := by
  induction m with
  | zero =>
    intro w hw v _ B hB x
    obtain rfl := List.length_eq_zero_iff.1 hw
    rw [pow_zero, one_mul]
    exact hB [] rfl (x * jA A i g)
  | succ m ih =>
    intro w hw v hv B hB x
    rcases List.eq_nil_or_concat w with rfl | ⟨w0, P, rfl⟩
    · simp at hw
    have hw0 : w0.length = m := by simpa using hw
    obtain ⟨κ, hκ, hst⟩ := step h i P.1 P.2 hC hg
    obtain ⟨T, hT⟩ := exists_linearMap_word h w0
    have hD := fun q => exists_linearMap_lieDerivative h P.1 q
    choose D hD using hD
    let vv : 𝒱 := ⟨v, hv⟩
    let e : Q n → 𝒱 := fun q => ⟨RepresentationAtInfinitePlace A i g (D q vv), (h _ (D q vv).2).1 _⟩
    have h1 : lie (jA A P.1) (RealBasisElement P.2) (RepresentationAtInfinitePlace A i g v) = ⇑((∑ q, (κ q : ℂ) • e q : 𝒱) : AdelicBoundedContinuous k n) := by
      funext y
      rw [hst v hv y]
      change _ = evalAtPoint₂ 𝒱 y (∑ q, (κ q : ℂ) • e q)
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, smul_eq_mul]
      change _ = _ * (D q vv : AdelicBoundedContinuous k n) (y * jA A i g)
      rw [hD]
    have h2 : archVectorFieldWord A (w0 ++ [P]) (RepresentationAtInfinitePlace A i g v) x = ∑ q, (κ q : ℂ) * archVectorFieldWord A w0 (RepresentationAtInfinitePlace A i g (D q vv)) x := by
      rw [archVectorFieldWord_append_singleton₂, h1, ← hT]
      change evalAtPoint₂ 𝒱 x (T (∑ q, (κ q : ℂ) • e q)) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      change _ * (T (e q) : AdelicBoundedContinuous k n) x = _
      rw [hT]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ hw x)
    have hc : 0 ≤ (2 * (n : ℝ) ^ 2 + 1) * C ^ 2 := by positivity
    have h3 : ∀ q, ‖archVectorFieldWord A w0 (RepresentationAtInfinitePlace A i g (D q vv)) x‖ ≤ ((2 * (n : ℝ) ^ 2 + 1) * C ^ 2) ^ m * B := fun q =>
      ih w0 hw0 _ (D q vv).2 B (fun w' hw' y => by
        rw [hD, ← archVectorFieldWord_append_singleton₂ (A := A) w' (P.1, q)]
        exact hB _ (by simp [hw']) y) x
    rw [List.concat_eq_append, h2]
    calc _ ≤ ∑ q, ‖(κ q : ℂ) * archVectorFieldWord A w0 (RepresentationAtInfinitePlace A i g (D q vv)) x‖ := norm_sum_le _ _
      _ ≤ ∑ q, |κ q| * (((2 * (n : ℝ) ^ 2 + 1) * C ^ 2) ^ m * B) := Finset.sum_le_sum fun q _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (h3 q) (abs_nonneg _)
      _ = (∑ q, |κ q|) * (((2 * (n : ℝ) ^ 2 + 1) * C ^ 2) ^ m * B) := by rw [Finset.sum_mul]
      _ ≤ ((2 * (n : ℝ) ^ 2 + 1) * C ^ 2) * (((2 * (n : ℝ) ^ 2 + 1) * C ^ 2) ^ m * B) :=
          mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = _ := by ring

theorem main : SmoothVectors₃.AllRightTranslationProperties → SmoothVectorsStableUnderDerivatives → SmoothVectorTranslationBound := by
  intro _ hA k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 hCS hV i N
  have h : SmoothStableProperties A 𝒱 := fun v hv => by
    obtain ⟨a, b, c⟩ := hA k 𝕜 μ ι A f M 𝒰 𝒱 hCS hV v hv
    exact ⟨a, b, fun i p => ⟨(c i p).1, (c i p).2.1, (c i p).2.2.2⟩⟩
  refine ⟨(2 * (f.n : ℝ) ^ 2 + 1) ^ N, 2 * N, fun v hv B g C hC hg hB w hw x => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (by simp) x)
  refine (ind h i hC hg w.length w rfl v hv B (fun w' hw' y => hB w' (hw' ▸ hw) y) x).trans ?_
  have h1 : 1 ≤ (2 * (f.n : ℝ) ^ 2 + 1) * C ^ 2 := by nlinarith [sq_nonneg (f.n : ℝ), sq_nonneg C]
  calc _ ≤ ((2 * (f.n : ℝ) ^ 2 + 1) * C ^ 2) ^ N * B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hw) hB0
    _ = _ := by rw [mul_pow, ← pow_mul]

end GeneralLinearForms.Proofs₂.SmoothModerateGrowth
