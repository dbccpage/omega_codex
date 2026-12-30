import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Kernels.DominatedFamilies

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.StripBound₂
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanConverse

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem gen (hch : ModulusCharacterKernelRules) (hcv : UnitsConvolutionRules) (hμ : μ.IsAddHaarMeasure) (R : ℝ) (i : ℤ) {k₀ : 𝕜ˣ → ℂ} (h0 : IsRapidDecayAtZeroAndInfinity k₀) {ka : ℤ → 𝕜ˣ → ℂ} (hka : ∀ j, IsRapidDecayAtZeroAndInfinity (ka j))
    (kl : List CharacterEntry → 𝕜ˣ → ℂ) (e0 : kl [] = k₀) (e1 : ∀ x L, kl (x :: L) = cvU μ (fun t => ka (i + x.1) t / ch x t) (kl L)) (L L' : List CharacterEntry) :
    IsDominatedOnStrip R fun z => kl (L ++ shiftExponents L' (-z)) := by
  induction L with
  | nil =>
    induction L' with
    | nil =>
      have e : (fun z : ℂ => kl ([] ++ shiftExponents [] (-z))) = fun _ => k₀ := funext fun _ => e0
      rw [e]; exact dm_const_of_kd R h0
    | cons x L' ih =>
      have e : (fun z : ℂ => kl ([] ++ shiftExponents (x :: L') (-z))) = fun z => cvU μ (fun t => ka (i + x.1) t / ch (x.1, x.2 + -z) t) (kl ([] ++ shiftExponents L' (-z))) :=
        funext fun z => e1 (x.1, x.2 + -z) _
      rw [e]; exact dm_cvU μ hch hcv hμ R (dominated_div_character hch R (hka _) x) ih
  | cons x L ih =>
    have e : (fun z : ℂ => kl (x :: L ++ shiftExponents L' (-z))) = fun z => cvU μ (fun t => ka (i + x.1) t / ch x t) (kl (L ++ shiftExponents L' (-z))) :=
      funext fun z => e1 x _
    rw [e]
    obtain ⟨-, -, -, -, -, -, -, hK⟩ := hch 𝕜
    exact dm_cvU μ hch hcv hμ R (dm_const_of_kd R ((hK _ (hka _)).2.1 x)) ih

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.FactorKernelDecayContourShift → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → ArchimedeanWhittakerIntegrals.St_kl → ShiftedKernelBoundInStrips := by
  intro hch hkd hcv _ 𝕜 _ _ _ μ hμ i k₀ L L' h0 R σ
  obtain ⟨P, -, Pk, Pb⟩ := gen μ hch hcv hμ R i h0 (fun j => (hkd 𝕜 j).1) (leftListKernel μ i k₀) rfl (fun _ _ => rfl) L L'
  obtain ⟨Q, -, Qk, Qb⟩ := gen μ hch hcv hμ R i h0 (fun j => (hkd 𝕜 j).2.1) (rightListKernel μ i k₀) rfl (fun _ _ => rfl) L L'
  obtain ⟨C1, h1⟩ := Pk.2 σ
  obtain ⟨C2, h2⟩ := Qk.2 σ
  refine ⟨max C1 C2, fun z hz t => ?_⟩
  have hp : 0 ≤ md t.val ^ σ := Real.rpow_nonneg ((hch 𝕜).2.1 _ t.ne_zero).le _
  have a1 := h1 t
  have a2 := h2 t
  rw [Complex.norm_real] at a1 a2
  exact ⟨((Pb z hz t).trans (le_abs_self _)).trans (a1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)),
    ((Qb z hz t).trans (le_abs_self _)).trans (a2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp))⟩

end GeneralLinearForms.Proofs₂.StripBound₂
