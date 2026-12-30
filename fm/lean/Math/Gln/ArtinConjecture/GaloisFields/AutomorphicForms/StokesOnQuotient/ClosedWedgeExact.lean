import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.SignedReindexing
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z ArtinGaloisProofs.WedgeExtDeriv

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def closedWedgeExactSlotEquiv {m : ℕ} (h : m + 1 = X.q) : Fin (1 + (X.q' + m + 1)) ≃ Unit ⊕ Fin X.q' ⊕ Fin X.q :=
  (finSumFinEquiv (m := 1) (n := X.q' + m + 1)).symm.trans
    (Equiv.sumCongr finOneEquiv ((finSumFinEquiv (m := X.q') (n := m + 1)).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (finCongr h))))

theorem closedWedgeExactSlotEquiv_zero {m : ℕ} (h : m + 1 = X.q) : closedWedgeExactSlotEquiv X h (Fin.castAdd _ 0) = .inl () := by
  simp [closedWedgeExactSlotEquiv]

theorem closedWedgeExactSlotEquiv_left {m : ℕ} (h : m + 1 = X.q) (i : Fin X.q') :
    closedWedgeExactSlotEquiv X h (Fin.natAdd 1 (Fin.castAdd (m + 1) i)) = .inr (.inl i) := by
  simp [closedWedgeExactSlotEquiv]

theorem closedWedgeExactSlotEquiv_right {m : ℕ} (h : m + 1 = X.q) (j : Fin (m + 1)) :
    closedWedgeExactSlotEquiv X h (Fin.natAdd 1 (Fin.natAdd X.q' j)) = .inr (.inr (j.cast h)) := by
  simp [closedWedgeExactSlotEquiv]

theorem wedge_eq_neg_one_pow_mul_top (x : X.H) {m : ℕ} (h : m + 1 = X.q) (c : ℂ)
    (om : X.H [⋀^Fin 1]→L[ℝ] ℂ) (hω : ∀ u, om u = c * X.dlog x (u 0))
    (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (γ : X.H [⋀^Fin (m + 1)]→L[ℝ] (X.δ → ℂ))
    (T : X.H [⋀^Fin (X.q' + m + 1)]→L[ℝ] ℂ)
    (hT : ∀ v, T v = ((-1 : ℝ) ^ X.q') • ArtinGalois.StokesWedgeAlexanderWhitney.gw (Bd X) α γ (v ∘ Fin.cast (Nat.add_assoc X.q' m 1).symm))
    (A : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) (hA : ∀ v, A v = γ (fun i => v (i.cast h))) :
    ArtinGalois.StokesWedgeAlexanderWhitney.gw ComplexMulPairing om T (fun i => X.e (X.b₀ (closedWedgeExactSlotEquiv X h i))) = (-1) ^ X.q' * c * X.top x α A := by
  have e1 : (fun u : Fin (1 + (X.q' + m + 1)) → X.H => ComplexMulPairing (om fun i => u (Fin.castAdd _ i)) (T fun i => u (Fin.natAdd 1 i))) =
      fun u => ((-1 : ℝ) ^ X.q' * ((X.q'.factorial * (m + 1).factorial : ℕ) : ℝ)⁻¹) •
        Alt (fun u' : Fin (X.q' + (m + 1)) → X.H => c * X.dlog x (u (Fin.castAdd _ 0)) *
          (α (fun i => u' (Fin.castAdd (m + 1) i)) ⬝ᵥ γ (fun j => u' (Fin.natAdd X.q' j)))) (fun j => u (Fin.natAdd 1 j)) := by
    funext u
    rw [Bm_apply_eq_mul, hω, hT, ArtinGaloisProofs.WedgeExtDeriv.wedge_eq_smul_alternatization, alt_mul]
    simp only [Bd_apply, Complex.real_smul]
    push_cast
    have : ((fun i => u (Fin.natAdd 1 i)) ∘ Fin.cast (Nat.add_assoc X.q' m 1).symm) = fun j => u (Fin.natAdd 1 j) := rfl
    rw [this]
    ring_nf
    rfl
  rw [ArtinGaloisProofs.WedgeExtDeriv.wedge_eq_smul_alternatization, e1, alt_smul]
  have hab : Alt (fun u : Fin (1 + (X.q' + m + 1)) → X.H => Alt (fun u' : Fin (X.q' + (m + 1)) → X.H =>
        c * X.dlog x (u (Fin.castAdd (X.q' + m + 1) 0)) *
          (α (fun i => u' (Fin.castAdd (m + 1) i)) ⬝ᵥ γ (fun j => u' (Fin.natAdd X.q' j)))) (fun j => u (Fin.natAdd 1 j)))
        (fun i => X.e (X.b₀ (closedWedgeExactSlotEquiv X h i))) =
      ((X.q' + (m + 1)).factorial : ℝ) • Alt (fun u : Fin (1 + (X.q' + m + 1)) → X.H =>
        c * X.dlog x (u (Fin.castAdd (X.q' + m + 1) 0)) *
          (α (fun i => u (Fin.natAdd 1 (Fin.castAdd (m + 1) i))) ⬝ᵥ γ (fun j => u (Fin.natAdd 1 (Fin.natAdd X.q' j)))))
        (fun i => X.e (X.b₀ (closedWedgeExactSlotEquiv X h i))) :=
    alt_absorb (p := 1) (r := X.q' + (m + 1))
      (fun v0 u' => c * X.dlog x (v0 0) * (α (fun i => u' (Fin.castAdd (m + 1) i)) ⬝ᵥ γ (fun j => u' (Fin.natAdd X.q' j)))) _
  rw [hab]
  rw [alt_equiv (closedWedgeExactSlotEquiv X h) _ (fun j => X.e (X.b₀ j))]
  rw [top_alt]
  have e2 : (fun u : Unit ⊕ Fin X.q' ⊕ Fin X.q → X.H =>
      c * X.dlog x (u (closedWedgeExactSlotEquiv X h (Fin.castAdd (X.q' + m + 1) 0))) *
        (α (fun i => u (closedWedgeExactSlotEquiv X h (Fin.natAdd 1 (Fin.castAdd (m + 1) i)))) ⬝ᵥ
          γ (fun j => u (closedWedgeExactSlotEquiv X h (Fin.natAdd 1 (Fin.natAdd X.q' j)))))) =
      fun u => c * (X.dlog x (u (.inl ())) * (α (fun i => u (.inr (.inl i))) ⬝ᵥ A (fun i => u (.inr (.inr i))))) := by
    funext u
    simp only [closedWedgeExactSlotEquiv_zero, closedWedgeExactSlotEquiv_left, closedWedgeExactSlotEquiv_right, hA]
    ring
  simp only [e2, alt_mul]
  rw [show X.q.factorial = (m + 1).factorial by rw [h]]
  simp only [Complex.real_smul, Nat.factorial_one]
  push_cast
  have hf : ((X.q' + (m + 1)).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hf' : ((X.q' + m + 1).factorial : ℂ) = ((X.q' + (m + 1)).factorial : ℂ) := rfl
  rw [hf']
  field_simp

end
end ArtinGaloisProofs.SlabStokes
