import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Unfolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelConvolutionFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem key (hcv : ArchimedeanWhittakerIntegrals.UnitsConvolutionRules) (hkl : ArchimedeanWhittakerIntegrals.St_kl) (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (β : List CharacterEntry)
    (P : List (CharacterEntry × (𝕜ˣ → ℂ))) : P ≠ [] → (∀ p ∈ P, IsRapidDecayAtZeroAndInfinity p.2) → IsRapidDecayAtZeroAndInfinity (cvF μ (P.map Prod.snd)) ∧
    cvF μ (P.map fun p => leftListKernel μ 0 p.2 (β.map (· + p.1))) = leftListKernel μ 0 (cvF μ (P.map Prod.snd)) (tl β (P.map Prod.fst)) ∧
    cvF μ (P.map fun p => rightListKernel μ 0 p.2 (β.map (· + p.1))) = rightListKernel μ 0 (cvF μ (P.map Prod.snd)) (tl β (P.map Prod.fst)) := by
  obtain ⟨c, -, K⟩ := hkl 𝕜 μ hμ
  induction P with
  | nil => intro h; exact absurd rfl h
  | cons p P ih =>
    intro _ hKD
    have hp : IsRapidDecayAtZeroAndInfinity p.2 := hKD p List.mem_cons_self
    cases P with
    | nil => simp [cvF, tl, hp]
    | cons q P' =>
      obtain ⟨k1, k2, k3⟩ := ih (by simp) fun r hr => hKD r (List.mem_cons_of_mem _ hr)
      set κ' := cvF μ ((q :: P').map Prod.snd) with hκ
      set T' := tl β ((q :: P').map Prod.fst) with hT
      have hs : cvF μ ((p :: q :: P').map Prod.snd) = cvU μ p.2 κ' := rfl
      have ht : tl β ((p :: q :: P').map Prod.fst) = β.map (· + p.1) ++ T' := by simp [tl, hT]
      have hkk : IsRapidDecayAtZeroAndInfinity (cvU μ p.2 κ') := (hcv 𝕜 μ hμ p.2 κ' hp k1).2.1
      have A2 := K 0 κ' k1 T'
      have A1 := K 0 p.2 hp (β.map (· + p.1))
      have e2 := (K 0 _ hkk (β.map (· + p.1))).2.2.2.2.1 T'
      have e3 := A2.2.2.2.2.2 p.2 hp
      refine ⟨by rw [hs]; exact hkk, ?_, ?_⟩
      · have hl : cvF μ ((p :: q :: P').map fun p => leftListKernel μ 0 p.2 (β.map (· + p.1))) = cvU μ (leftListKernel μ 0 p.2 (β.map (· + p.1))) (cvF μ ((q :: P').map fun p => leftListKernel μ 0 p.2 (β.map (· + p.1)))) := rfl
        rw [hl, k2, hs, ht, e2.1, e3.1, (hcv 𝕜 μ hμ p.2 _ hp A2.1).2.2.1, (A1.2.2.2.2.2 _ A2.1).1, (hcv 𝕜 μ hμ _ _ A2.1 A1.1).2.2.1]
      · have hl : cvF μ ((p :: q :: P').map fun p => rightListKernel μ 0 p.2 (β.map (· + p.1))) = cvU μ (rightListKernel μ 0 p.2 (β.map (· + p.1))) (cvF μ ((q :: P').map fun p => rightListKernel μ 0 p.2 (β.map (· + p.1)))) := rfl
        rw [hl, k3, hs, ht, e2.2, e3.2, (hcv 𝕜 μ hμ p.2 _ hp A2.2.1).2.2.1, (A1.2.2.2.2.2 _ A2.2.1).2, (hcv 𝕜 μ hμ _ _ A2.2.1 A1.2.1).2.2.1]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → ArchimedeanWhittakerIntegrals.St_kl → KernelsOfShiftedList → TwistedKernelConvolution := by
  intro _ hcv hkl hksh 𝕜 _ _ _ μ hμ r β x k hk
  have H := key hcv hkl 𝕜 μ hμ β (List.ofFn fun i => (x i, k i)) (by simp) (by
    intro p hp
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hp
    exact hk i)
  simp only [List.map_ofFn, Function.comp_def] at H
  refine ⟨H.1, ?_, ?_⟩
  · rw [← H.2.1]
    congr 2; funext i
    have := (hksh 𝕜 μ hμ 0 (k i) (x i) β (hk i)).1
    rw [zero_add] at this
    exact this.symm
  · rw [← H.2.2]
    congr 2; funext i
    have := (hksh 𝕜 μ hμ 0 (k i) (x i) β (hk i)).2
    rw [zero_add] at this
    exact this.symm

end GeneralLinearForms.Proofs₂.KernelConvolutionFormula
