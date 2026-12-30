import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.ExtensionByZero
set_option autoImplicit false
open Set Filter Topology Complex Matrix MeasureTheory
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem hm_add_smul_apply (x w : X.H) (σ : ℝ) (τ : X.Φ) : hm ((x + σ • w) τ) = hm (x τ) + (σ : ℂ) • hm (w τ) := by
  rw [Pi.add_apply, Pi.smul_apply, ArtinGaloisProofs.z6quo.hermitianMatrix_add₆, ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅]

theorem line_conv {x w : X.H} {a b σ : ℝ} (ha : x + a • w ∈ X.cone) (hb : x + b • w ∈ X.cone) (h1 : a ≤ σ)
    (h2 : σ ≤ b) : x + σ • w ∈ X.cone := by
  rcases eq_or_lt_of_le (h1.trans h2) with hab | hab
  · have : σ = a := le_antisymm (hab ▸ h2) h1
    rw [this]; exact ha
  intro τ
  rw [hm_add_smul_apply]
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun v hv => ?_⟩
  · rw [← hm_add_smul_apply]; exact ArtinGaloisProofs.StabilizerFiniteness.hm_isHermitian _
  have ka := (posDef_iff_dotProduct_mulVec.1 (ha τ)).2 hv
  have kb := (posDef_iff_dotProduct_mulVec.1 (hb τ)).2 hv
  rw [hm_add_smul_apply] at ka kb
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at ka kb ⊢
  set α := star v ⬝ᵥ hm (x τ) *ᵥ v
  set β := star v ⬝ᵥ hm (w τ) *ᵥ v
  obtain ⟨ra, ia⟩ := Complex.lt_def.1 ka
  obtain ⟨rb, ib⟩ := Complex.lt_def.1 kb
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at ra ia rb ib
  have hβ : β.im = 0 := by
    have : (b - a) * β.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (sub_ne_zero.2 hab.ne')
    · exact h
  have hα : α.im = 0 := by rw [hβ, mul_zero, add_zero] at ia; linarith
  have key : (b - a) * (α.re + σ * β.re) = (b - σ) * (α.re + a * β.re) + (σ - a) * (α.re + b * β.re) := by ring
  have hpos : 0 < (b - σ) * (α.re + a * β.re) + (σ - a) * (α.re + b * β.re) := by
    rcases lt_or_eq_of_le h2 with h | h
    · nlinarith [mul_pos (sub_pos.2 h) ra, mul_nonneg (sub_nonneg.2 h1) rb.le]
    · rw [h]; nlinarith [mul_pos (sub_pos.2 hab) rb]
  refine Complex.lt_def.2 ⟨?_, ?_⟩
  · simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    by_contra hc
    push_neg at hc
    have := mul_nonpos_iff.2 (Or.inl ⟨(sub_pos.2 hab).le, hc⟩)
    linarith
  · simp [hα, hβ]

theorem ex_countable (x w : X.H) :
    (closure {σ : ℝ | x + σ • w ∈ X.cone} \ {σ : ℝ | x + σ • w ∈ X.cone}).Countable := by
  set I := {σ : ℝ | x + σ • w ∈ X.cone}
  have hsub : closure I \ I ⊆ {sInf I, sSup I} := by
    rintro σ ⟨hc, hn⟩
    have hne : I.Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, closure_empty] at hc; exact hc
    by_cases hl : ∀ τ ∈ I, σ ≤ τ
    · left
      refine (IsGLB.csInf_eq ⟨hl, fun b hb => ?_⟩ hne).symm
      have : closure I ⊆ Ici b := (isClosed_Ici).closure_subset_iff.2 fun τ hτ => hb hτ
      exact this hc
    · right
      push_neg at hl
      obtain ⟨τ1, h1, h1'⟩ := hl
      have hu : ∀ τ ∈ I, τ ≤ σ := by
        intro τ hτ
        by_contra h
        push_neg at h
        exact hn (line_conv X h1 hτ h1'.le h.le)
      refine (IsLUB.csSup_eq ⟨hu, fun b hb => ?_⟩ hne).symm
      have : closure I ⊆ Iic b := (isClosed_Iic).closure_subset_iff.2 fun τ hτ => hb hτ
      exact this hc
  exact ((Set.finite_singleton _).insert _).countable.mono hsub

theorem integral_indicator_fderiv_line_eq_sub {G : X.H → X.δ → ℂ} (hG : ContDiffOn ℝ 1 G X.cone) (hGc : Continuous (X.cone.indicator G))
    (x w : X.H) (hi : IntervalIntegrable (fun σ : ℝ => X.cone.indicator (fun y => fderiv ℝ G y w) (x + σ • w))
      volume 0 1) :
    ∫ σ in (0 : ℝ)..1, X.cone.indicator (fun y => fderiv ℝ G y w) (x + σ • w) =
      X.cone.indicator G (x + w) - X.cone.indicator G x := by
  have hU := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  set I := {σ : ℝ | x + σ • w ∈ X.cone}
  have hline : Continuous fun σ : ℝ => x + σ • w := continuous_const.add (continuous_id.smul continuous_const)
  have hIo : IsOpen I := hU.preimage hline
  have key := integral_eq_of_hasDerivAt_off_countable_of_le (fun σ : ℝ => X.cone.indicator G (x + σ • w))
    (fun σ => X.cone.indicator (fun y => fderiv ℝ G y w) (x + σ • w)) zero_le_one (ex_countable X x w)
    (hGc.comp hline).continuousOn (fun σ hσ => ?_) hi
  · simpa using key
  obtain ⟨-, hE⟩ := hσ
  by_cases hσI : σ ∈ I
  · have hy : x + σ • w ∈ X.cone := hσI
    have hGd : DifferentiableAt ℝ G (x + σ • w) := (hG.differentiableOn one_ne_zero _ hy).differentiableAt (hU.mem_nhds hy)
    have hl : HasDerivAt (fun τ : ℝ => x + τ • w) w σ := by
      simpa using ((hasDerivAt_id σ).smul_const w).const_add x
    have hc := hGd.hasFDerivAt.comp_hasDerivAt σ hl
    rw [show X.cone.indicator (fun y => fderiv ℝ G y w) (x + σ • w) = fderiv ℝ G (x + σ • w) w from
      indicator_of_mem hy _]
    refine hc.congr_of_eventuallyEq (Filter.eventually_of_mem (hIo.mem_nhds hσI) fun τ hτ => ?_)
    simp only [Function.comp_apply]
    exact indicator_of_mem (show x + τ • w ∈ X.cone from hτ) G
  · have hσc : σ ∉ closure I := fun h => hE ⟨h, hσI⟩
    rw [show X.cone.indicator (fun y => fderiv ℝ G y w) (x + σ • w) = 0 from indicator_of_notMem (show x + σ • w ∉ X.cone from hσI) _]
    refine (hasDerivAt_const σ (0 : X.δ → ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hσc) fun τ hτ => ?_)
    exact indicator_of_notMem (show x + τ • w ∉ X.cone from fun h => hτ (subset_closure h)) G

end ArtinGaloisProofs.z6ker
