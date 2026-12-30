import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.DerivativesOfTranslates

open Complex Matrix RamanujanSelberg MeasureTheory
open scoped Classical ContDiff

namespace GeneralLinearForms.Proofs₂.SmoothTopology
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

theorem main : SmoothVectorsStableUnderDerivatives → SmoothVectorTranslationBound → ContinuousFunctionalOfDerivatives → TranslateDerivativesSmooth → GeneralLinearForms.ArchimedeanModels.St_top := by
  intro topA topB hb topD k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 hU hV i
  have tA := topA k 𝕜 μ ι A f M 𝒰 𝒱 hU hV
  have htr : ∀ (j : ι), ∀ v ∈ 𝒱, ∀ g, RepresentationAtInfinitePlace A j g v ∈ 𝒱 := fun j v hv g => (tA v hv).1 (A.infinitePlaceEmbedding₃ j g)
  have hW : ∀ (w : List (ι × Fin f.n × Fin f.n × Bool)), ∀ v ∈ 𝒱, archVectorDerivWord A w v ∈ 𝒱 ∧ (archVectorDerivWord A w v : G k f.n → ℂ) = archVectorFieldWord A w v := by
    intro w
    induction w with
    | nil => intro v hv; exact ⟨hv, rfl⟩
    | cons p w ih =>
      intro v hv
      obtain ⟨h1, h2⟩ := ih v hv
      obtain ⟨h3, h4, _⟩ := (tA _ h1).2.2 p.1 p.2
      refine ⟨h3, ?_⟩
      show ⇑(vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w v)) = lie (jA A p.1) _ (archVectorFieldWord A w v)
      rw [h4, h2]
  have hWl : ∀ (w : List (ι × Fin f.n × Fin f.n × Bool)), ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, ∀ a : ℂ, archVectorDerivWord A w (a • v + v') = a • archVectorDerivWord A w v + archVectorDerivWord A w v' := by
    intro w
    induction w with
    | nil => intro v _ v' _ a; rfl
    | cons p w ih =>
      intro v hv v' hv' a
      show vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w (a • v + v')) = a • vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w v) + vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w v')
      rw [ih v hv v' hv' a]
      exact ((tA _ (hW w v hv).1).2.2 p.1 p.2).2.2.2 _ (hW w v' hv').1 a
  refine
    { tr := htr i
      fl := fun v hv p => ((tA v hv).2.2 i p).1
      dl := fun v hv v' hv' a p => ((tA v hv).2.2 i p).2.2.2 v' hv' a
      nb := ?_, nm := ?_, nl := ?_, nd := ?_
      ng := topB k 𝕜 μ ι A f M 𝒰 𝒱 hU hV i
      smoothAtAndDerivativeEq := ?_ }
  · intro v hv N
    have hfin := List.finite_length_le (ι × Fin f.n × Fin f.n × Bool) N
    choose C hC using fun w => ((tA v hv).2.1 w).2.1
    refine ⟨∑ w ∈ hfin.toFinset, |C w|, fun w hw g => ?_⟩
    refine ((hC w g).trans (le_abs_self _)).trans ?_
    exact Finset.single_le_sum (f := fun w => |C w|) (fun _ _ => abs_nonneg _) (hfin.mem_toFinset.2 hw)
  · intro N v B B' h hB
    exact ⟨fun w hw g => (h w (by omega) g).trans hB, fun w hw g => (h w hw g).trans hB⟩
  · intro v hv v' hv' a N B B' h h' w hw g
    have e : archVectorFieldWord A w ((a • v + v' : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = ((a • archVectorDerivWord A w v + archVectorDerivWord A w v' : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) := by
      rw [← (hW w _ (𝒱.add_mem (𝒱.smul_mem a hv) hv')).2, hWl w v hv v' hv' a]
    rw [e]
    have e1 := congrFun (hW w v hv).2 g
    have e2 := congrFun (hW w v' hv').2 g
    show ‖a • (archVectorDerivWord A w v) g + (archVectorDerivWord A w v') g‖ ≤ _
    rw [e1, e2]
    calc ‖a • archVectorFieldWord A w v g + archVectorFieldWord A w v' g‖ ≤ ‖a • archVectorFieldWord A w v g‖ + ‖archVectorFieldWord A w v' g‖ := norm_add_le _ _
      _ ≤ ‖a‖ * B + B' := by
        rw [norm_smul]
        exact add_le_add (mul_le_mul_of_nonneg_left (h w hw g) (norm_nonneg _)) (h' w hw g)
  · intro v hv N B p h w hw g
    have e : archVectorFieldWord A w ⇑(vectorDerivative (RepresentationAtInfinitePlace A i) p v) = archVectorFieldWord A (w ++ [(i, p)]) v := by
      rw [((tA v hv).2.2 i p).2.1]
      unfold archVectorFieldWord
      rw [List.foldr_append]
      rfl
    rw [e]
    exact h _ (by simp; omega) g
  · intro ℓ hℓ v hv
    obtain ⟨S, Λ, hΛ⟩ := hb k 𝕜 μ ι A f M 𝒰 𝒱 ℓ hU hV hℓ
    have tD := fun w => topD k 𝕜 μ ι A f M 𝒰 𝒱 hU hV i w v hv
    constructor
    · intro g₀
      refine ⟨fun x => Λ fun w : S => (fun y : Mx f.n 𝕜 => if h : IsUnit (of y) then archVectorDerivWord A w.1 (RepresentationAtInfinitePlace A i h.unit v) else 0) (fun a b => (g₀.val * of x) a b), ?_, fun h => ?_⟩
      · refine (Λ.restrictScalars ℝ).contDiff.comp_contDiffOn (contDiffOn_pi.2 fun w => ?_)
        refine (tD w.1).1.comp (ContDiff.contDiffOn ?_) fun x hx => ?_
        · refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
          simp only [Matrix.mul_apply, Matrix.of_apply]
          exact ContDiff.sum fun c _ => contDiff_const.mul (contDiff_apply_apply ℝ 𝕜 c b)
        · show IsUnit (of fun a b => (g₀.val * of x) a b)
          have : (of fun a b => (g₀.val * of x) a b) = g₀.val * of x := rfl
          rw [this]
          exact g₀.isUnit.mul ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx))
      · show ℓ (RepresentationAtInfinitePlace A i (g₀ * h) v) = _
        rw [hΛ _ (htr i v hv _)]
        congr 1
        funext w
        have hu : IsUnit (of fun a b => (g₀.val * of (h.val : Mx f.n 𝕜)) a b) := (g₀ * h).isUnit
        show _ = if h' : IsUnit (of fun a b => (g₀.val * of (h.val : Mx f.n 𝕜)) a b) then archVectorDerivWord A w.1 (RepresentationAtInfinitePlace A i h'.unit v) else 0
        rw [dif_pos hu]
        have : hu.unit = g₀ * h := Units.ext rfl
        rw [this]
    · intro p g
      have h1 : HasDerivAt (fun t : ℝ => (fun w : S => archVectorDerivWord A w.1 (RepresentationAtInfinitePlace A i (g * (Matrix.isUnit_exp ((t : 𝕜) • single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1))).unit) v)))
          (fun w : S => archVectorDerivWord A w.1 (RepresentationAtInfinitePlace A i g (vectorDerivative (RepresentationAtInfinitePlace A i) p v))) 0 := hasDerivAt_pi.2 fun w => (tD w.1).2 p g
      have h2 := (Λ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
      have e : (fun t : ℝ => ℓ (RepresentationAtInfinitePlace A i (g * (Matrix.isUnit_exp ((t : 𝕜) • single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1))).unit) v)) =
          (⇑(Λ.restrictScalars ℝ) ∘ fun t : ℝ => (fun w : S => archVectorDerivWord A w.1 (RepresentationAtInfinitePlace A i (g * (Matrix.isUnit_exp ((t : 𝕜) • single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1))).unit) v))) := by
        funext t
        exact hΛ _ (htr i v hv _)
      show deriv (fun t : ℝ => ℓ (RepresentationAtInfinitePlace A i (g * (Matrix.isUnit_exp ((t : 𝕜) • single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1))).unit) v)) 0 = _
      rw [e, h2.deriv, hΛ _ (htr i _ (((tA v hv).2.2 i p).1) g)]
      rfl

end GeneralLinearForms.Proofs₂.SmoothTopology
