import Gln.Functoriality.TensorProducts.PairFamilies.GodementMajorant
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.P
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections SymplecticTransfer
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {C : CF 𝕜}
theorem ab_d {x : 𝕜} (hx : x ≠ 0) {u : ℂ → ℂ} (hu : Differentiable ℂ u) : Differentiable ℂ fun τ => ab x (u τ) := fun τ => by
  unfold ab
  exact ((differentiable_const _).mul hu τ).const_cpow (Or.inl (by exact_mod_cast (norm_pos_iff.2 hx).ne'))
theorem continuous_abs_det_cpow {X : Type} [TopologicalSpace X] {s : X → ℂ} (hs : Continuous s) {y : X → G 𝕜 n} (hy : Continuous y) :
    Continuous fun x => ab (dt (y x)) (s x) := by
  unfold ab
  refine (Complex.continuous_ofReal.comp (G4.continuous_det_val.comp hy).norm).cpow (continuous_const.mul hs) fun x => ?_
  exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 (G4.determinant_ne_zero (y x)))
theorem character_det_eq_mul_abs_pow (i : C.I) (u : ℂ) (y : G 𝕜 n) : C.ch i u (dt y) = C.ch i 0 (dt y) * ab (dt y) u := C.sh i u _ (G4.determinant_ne_zero y)
theorem continuous_character_det_family (p₀ : PP C) (d₀ : ℝ) {X : Type} [TopologicalSpace X] {t : X → ℂ} (ht : Continuous t) {y : X → G 𝕜 n}
    (hy : Continuous y) : Continuous fun x => C.ch p₀.1 (p₀.2 + t x * d₀) (dt (y x)) := by
  have e : (fun x => C.ch p₀.1 (p₀.2 + t x * d₀) (dt (y x))) =
      fun x => C.ch p₀.1 0 (dt (y x)) * ab (dt (y x)) (p₀.2 + t x * d₀) := funext fun x => character_det_eq_mul_abs_pow _ _ _
  rw [e]
  exact ((G4.continuous_character_comp_dt (C.qc p₀.1 0)).comp hy).mul (continuous_abs_det_cpow (continuous_const.add (ht.mul continuous_const)) hy)
theorem chi_d (p₀ : PP C) (d₀ : ℝ) (y : G 𝕜 n) : Differentiable ℂ fun τ : ℂ => C.ch p₀.1 (p₀.2 + τ * d₀) (dt y) := by
  have e : (fun τ : ℂ => C.ch p₀.1 (p₀.2 + τ * d₀) (dt y)) = fun τ => C.ch p₀.1 0 (dt y) * ab (dt y) (p₀.2 + τ * d₀) :=
    funext fun τ => character_det_eq_mul_abs_pow _ _ _
  rw [e]
  exact (differentiable_const _).mul (ab_d (G4.determinant_ne_zero y) (by fun_prop))
variable {p : Fin n → PP C} {d : Fin n → ℝ} {f : ℂ → Fn 𝕜 n} (hsec : ∀ τ, IsLowerBorelSection (inducingCharacterOnLine C p d τ) (f τ))
  (hfc : Continuous (Function.uncurry f)) (p₀ : PP C) (d₀ : ℝ) {Φ : SchwartzMatrixSpace 𝕜 n (n + 1)}
include hfc in
theorem continuous_Ig_param (h : G 𝕜 n) : Continuous fun q : ℂ × G 𝕜 (n + 1) => GodementIntegrand₂ (C.ch p₀.1 (p₀.2 + q.1 * d₀)) (f q.1) Φ q.2 h := by
  unfold GodementIntegrand₂
  exact ((Φ.continuous.comp ((ArchimedeanWhittakerTheory.GodementSections.GodementUnfolding.continuous_augmentedRows h 0).comp continuous_snd)).mul
    (hfc.comp (continuous_fst.prodMk continuous_const))).mul ((continuous_character_det_family p₀ d₀ continuous_fst continuous_const).mul continuous_const)
include hfc in
theorem continuous_Ig_right (τ : ℂ) (g : G 𝕜 (n + 1)) : Continuous fun h : G 𝕜 n => GodementIntegrand₂ (C.ch p₀.1 (p₀.2 + τ * d₀)) (f τ) Φ g h := by
  unfold GodementIntegrand₂
  exact ((Φ.continuous.comp (G4.continuous_blockRow_mul.comp (continuous_const.prodMk continuous_id))).mul
    ((hfc.comp (continuous_const.prodMk continuous_id)).comp continuous_inv)).mul
    ((G4.continuous_character_comp_dt (C.qc _ _)).mul (G4.continuous_absPow_det _))
include hsec hfc in
theorem continuous_uncurry_godementSection (hΦ : HasFullRankSupport Φ) : Continuous (Function.uncurry fun τ => GodementSection (C.ch p₀.1 (p₀.2 + τ * d₀)) (f τ) Φ) := by
  have pre : Continuous fun q : ℂ × G 𝕜 (n + 1) => C.ch p₀.1 (p₀.2 + q.1 * d₀) (dt q.2) * ab (dt q.2) (n / 2) :=
    (continuous_character_det_family p₀ d₀ continuous_fst continuous_snd).mul (continuous_abs_det_cpow continuous_const continuous_snd)
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  show ContinuousAt (fun q : ℂ × G 𝕜 (n + 1) => C.ch p₀.1 (p₀.2 + q.1 * d₀) (dt q.2) * ab (dt q.2) (n / 2) *
    ∫ h, GodementIntegrand₂ (C.ch p₀.1 (p₀.2 + q.1 * d₀)) (f q.1) Φ q.2 h ∂μG 𝕜 n) q₀
  refine pre.continuousAt.mul ?_
  obtain ⟨Kg, hKc, hKn⟩ := exists_compact_mem_nhds q₀.2
  obtain ⟨H, Hi, hH⟩ := dom hsec hfc p₀ d₀ hΦ (‖q₀.1‖ + 1) hKc
  refine continuousAt_of_dominated (bound := H) (.of_forall fun q => (continuous_Ig_right hfc p₀ d₀ q.1 q.2).aestronglyMeasurable) ?_ Hi
    (.of_forall fun h => (continuous_Ig_param hfc p₀ d₀ h).continuousAt)
  have e : ∀ᶠ q : ℂ × G 𝕜 (n + 1) in 𝓝 q₀, q ∈ Metric.closedBall q₀.1 1 ×ˢ Kg :=
    prod_mem_nhds (Metric.closedBall_mem_nhds _ one_pos) hKn
  filter_upwards [e] with q hq
  refine .of_forall fun h => hH q.1 ?_ q.2 hq.2 h
  have := mem_closedBall_iff_norm.1 hq.1
  linarith [norm_sub_norm_le q.1 q₀.1]
include hsec hfc in
theorem differentiable_godementSection_param (hfh : ∀ g, Differentiable ℂ (f · g)) (hΦ : HasFullRankSupport Φ) (g : G 𝕜 (n + 1)) :
    Differentiable ℂ fun τ => GodementSection (C.ch p₀.1 (p₀.2 + τ * d₀)) (f τ) Φ g := by
  have hs : ∀ h : G 𝕜 n, DifferentiableOn ℂ (fun τ => GodementIntegrand₂ (C.ch p₀.1 (p₀.2 + τ * d₀)) (f τ) Φ g h) univ := fun h => by
    unfold GodementIntegrand₂
    exact (((differentiable_const _).mul (hfh h⁻¹)).mul ((chi_d p₀ d₀ h).mul (differentiable_const _))).differentiableOn
  have I : DifferentiableOn ℂ (fun τ => ∫ h, GodementIntegrand₂ (C.ch p₀.1 (p₀.2 + τ * d₀)) (f τ) Φ g h ∂μG 𝕜 n) univ := by
    refine ArchimedeanWhittakerTheory.holInt isOpen_univ _ (.of_forall hs) (fun τ _ => (continuous_Ig_right hfc p₀ d₀ τ g).aestronglyMeasurable) fun τ₀ _ => ?_
    obtain ⟨H, Hi, hH⟩ := dom hsec hfc p₀ d₀ hΦ (‖τ₀‖ + 1) (isCompact_singleton (x := g))
    refine ⟨Metric.closedBall τ₀ 1, Metric.closedBall_mem_nhds _ one_pos, H, Hi, .of_forall fun h τ hτ => hH τ ?_ g rfl h⟩
    have := mem_closedBall_iff_norm.1 hτ
    linarith [norm_sub_norm_le τ τ₀]
  have pre : Differentiable ℂ fun τ : ℂ => C.ch p₀.1 (p₀.2 + τ * d₀) (dt g) * ab (dt g) (n / 2) :=
    (chi_d p₀ d₀ g).mul (differentiable_const _)
  exact fun τ => (pre τ).mul (I.differentiableAt (isOpen_univ.mem_nhds (mem_univ τ)))
end FontaineMazurTheory.Z.P
