import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.WeightedStokes
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z ArtinGaloisProofs.WedgeExtDeriv

section gen
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem alt_smul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (G : (ι → E) → ℂ) (w : ι → E) :
    Alt (fun u => c • G u) w = c • Alt G w := by
  simp only [Alt, Finset.smul_sum, smul_comm c]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem alt_mul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℂ) (G : (ι → E) → ℂ) (w : ι → E) :
    Alt (fun u => c * G u) w = c * Alt G w := by
  simp only [Alt, Finset.mul_sum, Complex.real_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem alt_absorb {p r : ℕ} (Φ : (Fin p → E) → (Fin r → E) → ℂ) (w : Fin (p + r) → E) :
    Alt (fun u : Fin (p + r) → E => Alt (fun u' => Φ (fun i => u (Fin.castAdd r i)) u') (fun j => u (Fin.natAdd p j))) w =
      (r.factorial : ℝ) • Alt (fun u => Φ (fun i => u (Fin.castAdd r i)) (fun j => u (Fin.natAdd p j))) w := by
  let κ : Equiv.Perm (Fin r) → Equiv.Perm (Fin (p + r)) := fun π =>
    (finSumFinEquiv (m := p) (n := r)).permCongr (Equiv.sumCongr (Equiv.refl _) π)
  have hl : ∀ π i, κ π (Fin.castAdd r i) = Fin.castAdd r i := fun π i => by simp [κ]
  have hr : ∀ π j, κ π (Fin.natAdd p j) = Fin.natAdd p (π j) := fun π j => by simp [κ]
  have hs : ∀ π, ((Equiv.Perm.sign (κ π) : ℤ) : ℝ) = ((Equiv.Perm.sign π : ℤ) : ℝ) := fun π => by
    simp [κ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  obtain ⟨G, hG⟩ : ∃ G : (Fin (p + r) → E) → ℂ,
      G = fun v => Φ (fun i => v (Fin.castAdd r i)) (fun j => v (Fin.natAdd p j)) := ⟨_, rfl⟩
  have e : (fun u : Fin (p + r) → E => Alt (fun u' => Φ (fun i => u (Fin.castAdd r i)) u') (fun j => u (Fin.natAdd p j))) =
      fun u => ∑ π : Equiv.Perm (Fin r), ((Equiv.Perm.sign π : ℤ) : ℝ) • G (fun i => u (κ π i)) := by
    funext u
    simp only [Alt, hl, hr, hG]
  rw [e, alt_sum, ← hG]
  simp only [alt_perm, hs, smul_smul]
  have h1 : ∀ π : Equiv.Perm (Fin r), ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := fun π => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  simp only [h1, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]

end gen

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def Bd : (X.δ → ℂ) →L[ℝ] (X.δ → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun u v : X.δ → ℂ => u ⬝ᵥ v) (fun _ _ _ => add_dotProduct _ _ _)
      (fun c u v => by simp only [smul_dotProduct]) (fun _ _ _ => dotProduct_add _ _ _)
      (fun c u v => by simp only [dotProduct_smul]))

theorem Bd_apply (u v : X.δ → ℂ) : Bd X u v = u ⬝ᵥ v := rfl

theorem top_alt (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (γ : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    X.top x α γ = ((X.q'.factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
      Alt (fun u : Unit ⊕ Fin X.q' ⊕ Fin X.q → X.H => X.dlog x (u (.inl ())) *
        (α (fun i => u (.inr (.inl i))) ⬝ᵥ γ (fun i => u (.inr (.inr i))))) (fun j => X.e (X.b₀ j)) := by
  simp only [Setup.top, Alt, Complex.real_smul]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  push_cast
  ring

end
end ArtinGaloisProofs.SlabStokes
