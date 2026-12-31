import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootConstantBol

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetSwapChain
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem sub_trans [MeasurableSpace 𝕜] {μ : Measure 𝕜} {m : ℕ} {c : 𝕜} {L₁ L₂ L₃ : List CharacterEntry} (h1 : Sub μ m c L₁ L₂) (h2 : Sub μ m c L₂ L₃) : Sub μ m c L₁ L₃ := by
  intro f hf
  obtain ⟨f2, hf2, e2⟩ := h1 f hf
  obtain ⟨f3, hf3, e3⟩ := h2 f2 hf2
  exact ⟨f3, hf3, e2.trans e3⟩

theorem chain (hsw : ArchimedeanWhittaker.St_swap) (μ : Measure ℂ) (c : ℂ) (hSD : IsSelfDualMeasure μ) (hc : c ≠ 0) {L' L : List CharacterEntry} (h : L'.Perm L) :
    ∀ P : List CharacterEntry, (∀ x ∈ P ++ L, ∀ y ∈ P ++ L, ¬ IsLinkedBelow ℂ x y) → Sub μ (P ++ L).length c (P ++ L') (P ++ L) := by
  induction h with
  | nil => intro P _ f hf; exact ⟨f, hf, rfl⟩
  | cons x _ ih =>
    intro P hP
    have := ih (P ++ [x]) (by simpa [List.append_assoc] using hP)
    simpa [List.append_assoc] using this
  | swap x y l =>
    intro P hP
    have := hsw ℂ μ c hSD hc P l x y (hP x (by simp) y (by simp))
    have e : (P ++ x :: y :: l).length = P.length + l.length + 2 := by simp; omega
    rw [e]; exact this
  | trans h1 h2 ih1 ih2 =>
    intro P hP
    rename_i L₁ L₂ L₃
    have hmem : ∀ x, x ∈ P ++ L₂ → x ∈ P ++ L₃ := fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (h2.subset h)
    have a1 := ih1 P (fun x hx y hy => hP x (hmem x hx) y (hmem y hy))
    have e : (P ++ L₂).length = (P ++ L₃).length := by simp [h2.length_eq]
    rw [e] at a1
    exact sub_trans a1 (ih2 P hP)

theorem main : ArchimedeanWhittaker.St_swap → WhittakerPermutationUnlinked := by
  intro hsw μ c hSD hc L L' h hL
  have := chain hsw μ c hSD hc h [] (by simpa using hL)
  simpa using this

end GeneralLinearForms.Proofs₂.JacquetSwapChain
