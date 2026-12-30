import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitFlickerIntegrals.CosetIntegrals
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.IntegralsModuloCentre
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceFold
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem key {M M' : Type} [Zero M] (φ : x.G n → M) (hl : IsLocallyConstant φ) {K : Set (x.G n)} (hK : IsCompact K)
    (hs : ∀ g, φ g ≠ 0 → g ∈ K) (ψ : x.G n → M') (hψ : IsLocallyConstant ψ) :
    ∃ (t : Finset (x.G n)) (w : x.G n → ℂ), ∀ ξ : M' → ℂ, (∀ g, φ g = 0 → ξ (ψ g) = 0) →
      Integrable (fun g => ξ (ψ g)) (hG x n) ∧ ∫ g, ξ (ψ g) ∂hG x n = ∑ g ∈ t, w g * ξ (ψ g) := by
  classical
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  have hl' : IsLocallyConstant fun g => if φ g = 0 then (0 : ℂ) else 1 := hl.comp fun m => if m = 0 then (0 : ℂ) else 1
  have hH : HasCompactSupport fun g => if φ g = 0 then (0 : ℂ) else 1 :=
    HasCompactSupport.intro hK fun g hg => if_pos (by_contra fun h => hg (hs g h))
  obtain ⟨s, r, c, h⟩ := fsum hH ψ hl' hψ
  refine ⟨s.image r, fun g => ∑ i ∈ s with r i = g, c i, fun ξ hξ => ⟨?_, ?_⟩⟩
  · exact (hψ.comp ξ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun g hg => hξ g (by_contra fun h => hg (hs g h)))
  · refine Eq.trans (integral_congr_ae (.of_forall fun g => ?_)) ((h ξ).trans ?_)
    · show ξ (ψ g) = _ * ξ (ψ g)
      split_ifs with e
      · rw [hξ g e, zero_mul]
      · rw [one_mul]
    · rw [← Finset.sum_fiberwise_of_maps_to (t := s.image r) fun i hi => Finset.mem_image_of_mem r hi]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

abbrev nn (g : x.G n) : ℝ := ‖g.val.det‖

theorem nn_pos (g : x.G n) : 0 < nn g :=
  norm_pos_iff.2 (g.val.isUnit_iff_isUnit_det.1 (Units.isUnit g)).ne_zero
theorem nn_mul (a g : x.G n) : nn (a * g) = nn a * nn g := by rw [nn, Units.val_mul, det_mul, norm_mul]
theorem nn_one : nn (1 : x.G n) = 1 := by rw [nn, Units.val_one, det_one, norm_one]
theorem nn_K {g : x.G n} (h : g ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) : nn g = 1 := SymplecticTransfer.norm_det_integralGLSubgroup h
theorem nn_cont : Continuous (nn : x.G n → ℝ) := continuous_norm.comp Units.continuous_val.matrix_det

def ker {T : Type} (φ : x.G n → T → ℂ) (p : x.G n → T) (W₁ W₂ : x.G n → ℂ) (s : ℂ) (q : x.G n × x.G n) : ℂ :=
  φ (q.2⁻¹ * q.1) (p q.2) * W₁ q.1 * W₂ q.2 * ((nn q.1 * nn q.2 : ℝ) : ℂ) ^ s

def term {T : Type} (φ : x.G n → T → ℂ) (p : x.G n → T) (W₁ W₂ : x.G n → ℂ) (s : ℂ) (g a : x.G n) : ℂ :=
  φ g (p a) * W₁ (a * g) * W₂ a * ((nn a : ℝ) : ℂ) ^ (2 * s) * ((nn g : ℝ) : ℂ) ^ s

theorem ker_mul {T : Type} (φ : x.G n → T → ℂ) (p : x.G n → T) (W₁ W₂ : x.G n → ℂ) (s : ℂ) (g a : x.G n) :
    ker φ p W₁ W₂ s (a * g, a) = term φ p W₁ W₂ s g a := by
  simp only [ker, term, inv_mul_cancel_left]
  have h : ((nn (a * g) * nn a : ℝ) : ℂ) ^ s = ((nn a : ℝ) : ℂ) ^ (2 * s) * ((nn g : ℝ) : ℂ) ^ s := by
    rw [nn_mul, show nn a * nn g * nn a = (nn a * nn a) * nn g by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (mul_nonneg (nn_pos a).le (nn_pos a).le) (nn_pos g).le, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (nn_pos a).le (nn_pos a).le, two_mul,
      Complex.cpow_add _ _ (by exact_mod_cast (nn_pos a).ne')]
  rw [h, ← mul_assoc]

theorem ker_cont {T : Type} [TopologicalSpace T] {φ : x.G n → T → ℂ} (hl : IsLocallyConstant φ) (hc : ∀ g, Continuous (φ g))
    {p : x.G n → T} (hp : Continuous p) {W₁ W₂ : x.G n → ℂ} (h₁ : Continuous W₁) (h₂ : Continuous W₂) (s : ℂ) :
    Continuous (ker φ p W₁ W₂ s) := by
  refine ((Continuous.mul (Continuous.mul ?_ (h₁.comp continuous_fst)) (h₂.comp continuous_snd))).mul ?_
  · refine continuous_iff_continuousAt.2 fun q₀ => ?_
    have e : ∀ᶠ q : x.G n × x.G n in 𝓝 q₀, φ (q₀.2⁻¹ * q₀.1) (p q.2) = φ (q.2⁻¹ * q.1) (p q.2) := by
      have t : Continuous fun q : x.G n × x.G n => q.2⁻¹ * q.1 := by fun_prop
      filter_upwards [t.continuousAt.eventually (hl.eventually_eq (q₀.2⁻¹ * q₀.1))] with q hq
      rw [hq]
    exact ((hc _).comp (hp.comp continuous_snd)).continuousAt.congr e
  · refine Continuous.cpow (Complex.continuous_ofReal.comp ((nn_cont.comp continuous_fst).mul (nn_cont.comp continuous_snd)))
      continuous_const fun q => ?_
    exact Complex.ofReal_mem_slitPlane.2 (mul_pos (nn_pos q.1) (nn_pos q.2))

theorem fold_ker {T : Type} [TopologicalSpace T] (φ : x.G n → T → ℂ) (hl : IsLocallyConstant φ)
    (hc : ∀ g, Continuous (φ g)) {K : Set (x.G n)} (hK : IsCompact K) (hs : ∀ g, φ g ≠ 0 → g ∈ K)
    (W₁ : x.G n → ℂ) (h₁ : ∃ V ∈ 𝓝 (1 : x.G n), ∀ g, ∀ h ∈ V, W₁ (g * h) = W₁ g) :
    ∃ (t : Finset (x.G n)) (w : x.G n → ℂ), ∀ (φ' : x.G n → T → ℂ), (∀ g h, φ g = φ h → φ' g = φ' h) →
      (∀ g, φ g = 0 → φ' g = 0) → (∀ g, Continuous (φ' g)) → IsLocallyConstant φ' →
      ∀ (p : x.G n → T), Continuous p → ∀ W₂ : x.G n → ℂ, Continuous W₂ → ∀ s : ℂ,
      (∀ g ∈ t, Integrable (term φ' p W₁ W₂ s g) (μN x n)) →
      Continuous (ker φ' p W₁ W₂ s) ∧ Integrable (ker φ' p W₁ W₂ s) ((hG x n).prod (μN x n)) ∧
        ∫ a, ∫ c, ker φ' p W₁ W₂ s (c, a) ∂hG x n ∂μN x n = ∑ g ∈ t, w g * ∫ a, term φ' p W₁ W₂ s g a ∂μN x n := by
  classical
  have : SecondCountableTopology (GL (Fin n) (Fv x.F x.v)) := glSecondCountable
  obtain ⟨V, hV, hV'⟩ := h₁
  have hW : IsLocallyConstant fun g : x.G n => fun h => W₁ (h * g) :=
    lc_right hV fun g a ha => funext fun h => by rw [← mul_assoc, hV' _ a ha]
  have hW1 : IsLocallyConstant W₁ := by simpa [Function.comp_def] using hW.comp (fun f => f 1)
  have hN : IsLocallyConstant (nn : x.G n → ℝ) :=
    lc_right (SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _)) fun g a ha => by rw [nn_mul, nn_K ha, mul_one]
  obtain ⟨t, w, h⟩ := key φ hl hK hs (fun g => (φ g, fun h => W₁ (h * g), nn g)) (hl.prodMk (hW.prodMk hN))
  refine ⟨t, w, fun φ' hφ' h0 hc' hl' p hp W₂ h₂ s hi => ?_⟩
  have cG := ker_cont hl' hc' hp hW1.continuous h₂ s
  let P : (T → ℂ) → (T → ℂ) := fun m => if e : ∃ g, φ g = m then φ' e.choose else 0
  have hP : ∀ g, P (φ g) = φ' g := fun g => by
    have e : ∃ g', φ g' = φ g := ⟨g, rfl⟩
    rw [show P (φ g) = φ' e.choose from dif_pos e]
    exact hφ' _ _ e.choose_spec
  have hsec : ∀ a, Integrable (fun g => ker φ' p W₁ W₂ s (a * g, a)) (hG x n) ∧
      ∫ g, ker φ' p W₁ W₂ s (a * g, a) ∂hG x n = ∑ g ∈ t, w g * term φ' p W₁ W₂ s g a ∧
      ((∫ g, ‖ker φ' p W₁ W₂ s (a * g, a)‖ ∂hG x n : ℝ) : ℂ) = ∑ g ∈ t, w g * (‖term φ' p W₁ W₂ s g a‖ : ℂ) := by
    intro a
    let ξ : (T → ℂ) × (x.G n → ℂ) × ℝ → ℂ := fun m =>
      P m.1 (p a) * m.2.1 a * W₂ a * ((nn a : ℝ) : ℂ) ^ (2 * s) * ((m.2.2 : ℝ) : ℂ) ^ s
    have eξ : ∀ g, ξ (φ g, fun h => W₁ (h * g), nn g) = ker φ' p W₁ W₂ s (a * g, a) := fun g => by
      rw [ker_mul]; simp only [ξ, term, hP]
    obtain ⟨i1, e1⟩ := h ξ fun g hg => by simp [eξ, ker_mul, term, h0 g hg]
    obtain ⟨-, e2⟩ := h (fun m => (‖ξ m‖ : ℂ)) fun g hg => by simp [eξ, ker_mul, term, h0 g hg]
    simp only [eξ] at i1 e1 e2
    exact ⟨i1, e1.trans (by simp only [ker_mul]), by rw [← integral_complex_ofReal, e2]; simp only [ker_mul]⟩
  have hsh : ∀ a (f : x.G n → ℂ), ∫ g, f (a * g) ∂hG x n = ∫ g, f g ∂hG x n := fun a f => integral_mul_left_eq_self f a
  refine ⟨cG, (integrable_prod_iff' cG.aestronglyMeasurable).2 ⟨.of_forall fun a => ?_, ?_⟩, ?_⟩
  · have := ((hsec a).1).comp_mul_left a⁻¹
    simpa [mul_inv_cancel_left] using this
  · have i0 : Integrable (fun a => ∑ g ∈ t, w g * (‖term φ' p W₁ W₂ s g a‖ : ℂ)) (μN x n) :=
      integrable_finset_sum _ fun g hg => ((hi g hg).norm.ofReal).const_mul _
    refine i0.re.congr (.of_forall fun a => ?_)
    show (∑ g ∈ t, w g * (‖term φ' p W₁ W₂ s g a‖ : ℂ)).re = _
    rw [← (hsec a).2.2, Complex.ofReal_re]
    exact integral_mul_left_eq_self (fun g => ‖ker φ' p W₁ W₂ s (g, a)‖) a
  · rw [integral_congr_ae (.of_forall fun a => show ∫ c, ker φ' p W₁ W₂ s (c, a) ∂hG x n = _ from
      (hsh a fun c => ker φ' p W₁ W₂ s (c, a)).symm.trans (hsec a).2.1),
      integral_finset_sum _ fun g hg => (hi g hg).const_mul _]
    exact Finset.sum_congr rfl fun g _ => integral_const_mul _ _

end ArtinGaloisProofs.SplitPlaceFold
