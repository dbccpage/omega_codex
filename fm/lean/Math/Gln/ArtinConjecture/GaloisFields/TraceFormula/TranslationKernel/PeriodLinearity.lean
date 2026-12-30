import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.FiniteProductFactorization
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TranslationKernelConjugation
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
  {m : ℕ}

theorem ev_unit (W : Q.x.G (m + 1) → ℂ) (X : Q.x.G (m + 1)) : LocalCorrespondence.ev W X.val = W X := by
  unfold LocalCorrespondence.ev
  have h : (X.val).det ≠ 0 := by
    have := X.isUnit.map (Matrix.detMonoidHom)
    exact this.ne_zero
  rw [dif_pos h]
  congr 1
  exact Units.ext rfl

theorem per_lin_list (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (hLin : ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.PerLin Q σ₁ σ₂)
    (W₁ : Q.x.G (m + 1) → ℂ) (hW₁ : W₁ ∈ σ₁.Wh Q.D.ψ) (W₂ : Q.x.G (m + 1) → ℂ) (hW₂ : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹)
    (T₂ : Q.x.G (m + 1)) :
    ∃ b₀ : σ₂.V, ∀ (A : Q.x.G (m + 1)) (l : List (ℂ × Q.x.G (m + 1))),
      (l.map fun p => p.1 • σ₂.π p.2 b₀).sum = 0 →
      (l.map fun p => p.1 * Q.SplitTestFunctionOfWhittaker W₁ W₂ (A * p.2 * T₂).val).sum = 0 := by
  obtain ⟨Λ, a₂, hΛ, rfl⟩ := hW₂
  refine ⟨σ₂.π T₂ a₂, fun A l hl => ?_⟩
  let Wv : σ₂.V → Q.x.G (m + 1) → ℂ := fun v a => Λ (σ₂.π a v)
  have hWv : ∀ v, Wv v ∈ σ₂.Wh Q.D.ψ⁻¹ := fun v => ⟨Λ, v, hΛ, rfl⟩
  have hPhi : ∀ h : Q.x.G (m + 1), Q.SplitTestFunctionOfWhittaker W₁ (fun g => Λ (σ₂.π g a₂)) (A * h * T₂).val =
      Q.per W₁ (Wv (σ₂.π A (σ₂.π h (σ₂.π T₂ a₂)))) := by
    intro h
    unfold QS.SplitTestFunctionOfWhittaker
    congr 1
    funext a
    rw [← Units.val_mul, ev_unit]
    show Λ (σ₂.π (a * (A * h * T₂)) a₂) = Λ (σ₂.π a (σ₂.π A (σ₂.π h (σ₂.π T₂ a₂))))
    simp only [map_mul, Module.End.mul_apply]
  have h0 : Q.per W₁ (Wv 0) = 0 := by
    have e := (hLin W₁ hW₁ W₁ hW₁ (Wv 0) (hWv 0) (Wv 0) (hWv 0) 1).2
    have hz : Wv 0 + (1 : ℂ) • Wv 0 = Wv 0 := by
      funext a; simp [Wv]
    rw [hz, one_mul] at e
    linear_combination -e
  have key : ∀ l : List (ℂ × Q.x.G (m + 1)),
      (l.map fun p => p.1 * Q.SplitTestFunctionOfWhittaker W₁ (fun g => Λ (σ₂.π g a₂)) (A * p.2 * T₂).val).sum =
        Q.per W₁ (Wv (σ₂.π A ((l.map fun p => p.1 • σ₂.π p.2 (σ₂.π T₂ a₂)).sum))) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil]; rw [map_zero]; exact h0.symm
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, hPhi]
      have e := (hLin W₁ hW₁ W₁ hW₁ (Wv (σ₂.π A ((l.map fun p => p.1 • σ₂.π p.2 (σ₂.π T₂ a₂)).sum)))
        (hWv _) (Wv (σ₂.π A (σ₂.π p.2 (σ₂.π T₂ a₂)))) (hWv _) p.1).2
      have hs : Wv (σ₂.π A (p.1 • σ₂.π p.2 (σ₂.π T₂ a₂) + (l.map fun p => p.1 • σ₂.π p.2 (σ₂.π T₂ a₂)).sum)) =
          Wv (σ₂.π A ((l.map fun p => p.1 • σ₂.π p.2 (σ₂.π T₂ a₂)).sum)) +
            p.1 • Wv (σ₂.π A (σ₂.π p.2 (σ₂.π T₂ a₂))) := by
        funext a
        simp only [Wv, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hs, e]
      ring
  rw [key, hl, map_zero, h0]

end ArtinGaloisProofs.TranslationKernelConjugation
