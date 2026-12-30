import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.ClosedWedgeExact
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z ArtinGaloisProofs.WedgeExtDeriv

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def exactWedgeClosedSlotEquiv {m : ℕ} (h : m + 1 = X.q') : Fin (1 + (m + X.q + 1)) ≃ Unit ⊕ Fin X.q' ⊕ Fin X.q :=
  (finSumFinEquiv (m := 1) (n := m + X.q + 1)).symm.trans
    (Equiv.sumCongr finOneEquiv ((finCongr (Nat.add_right_comm m 1 X.q)).symm.trans
      ((finSumFinEquiv (m := m + 1) (n := X.q)).symm.trans (Equiv.sumCongr (finCongr h) (Equiv.refl _)))))

theorem exactWedgeClosedSlotEquiv_zero {m : ℕ} (h : m + 1 = X.q') : exactWedgeClosedSlotEquiv X h (Fin.castAdd _ 0) = .inl () := by
  simp [exactWedgeClosedSlotEquiv]

theorem exactWedgeClosedSlotEquiv_left {m : ℕ} (h : m + 1 = X.q') (i : Fin (m + 1)) :
    exactWedgeClosedSlotEquiv X h (Fin.natAdd 1 (Fin.cast (Nat.add_right_comm m 1 X.q) (Fin.castAdd X.q i))) = .inr (.inl (i.cast h)) := by
  simp [exactWedgeClosedSlotEquiv]

theorem exactWedgeClosedSlotEquiv_right {m : ℕ} (h : m + 1 = X.q') (j : Fin X.q) :
    exactWedgeClosedSlotEquiv X h (Fin.natAdd 1 (Fin.cast (Nat.add_right_comm m 1 X.q) (Fin.natAdd (m + 1) j))) = .inr (.inr j) := by
  simp [exactWedgeClosedSlotEquiv]

theorem wedge_eq_mul_top (x : X.H) {m : ℕ} (h : m + 1 = X.q') (c : ℂ)
    (om : X.H [⋀^Fin 1]→L[ℝ] ℂ) (hω : ∀ u, om u = c * X.dlog x (u 0))
    (β : X.H [⋀^Fin (m + 1)]→L[ℝ] (X.δ → ℂ)) (γ : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ))
    (T : X.H [⋀^Fin (m + X.q + 1)]→L[ℝ] ℂ)
    (hT : ∀ v, T v = ArtinGalois.StokesWedgeAlexanderWhitney.gw (Bd X) β γ (v ∘ Fin.cast (Nat.add_right_comm m 1 X.q)))
    (A : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (hA : ∀ v, A v = β (fun i => v (i.cast h))) :
    ArtinGalois.StokesWedgeAlexanderWhitney.gw ComplexMulPairing om T (fun i => X.e (X.b₀ (exactWedgeClosedSlotEquiv X h i))) = c * X.top x A γ := by
  have e1 : (fun u : Fin (1 + (m + X.q + 1)) → X.H => ComplexMulPairing (om fun i => u (Fin.castAdd _ i)) (T fun i => u (Fin.natAdd 1 i))) =
      fun u => (((m + 1).factorial * X.q.factorial : ℕ) : ℝ)⁻¹ •
        Alt (fun u' : Fin (m + X.q + 1) → X.H => c * X.dlog x (u (Fin.castAdd _ 0)) *
          (β (fun i => u' (Fin.cast (Nat.add_right_comm m 1 X.q) (Fin.castAdd X.q i))) ⬝ᵥ
            γ (fun j => u' (Fin.cast (Nat.add_right_comm m 1 X.q) (Fin.natAdd (m + 1) j))))) (fun j => u (Fin.natAdd 1 j)) := by
    funext u
    rw [Bm_apply_eq_mul, hω, hT, ArtinGaloisProofs.WedgeExtDeriv.wedge_eq_smul_alternatization, alt_mul]
    have ee := alt_equiv (finCongr (Nat.add_right_comm m 1 X.q))
      (fun u' : Fin (m + 1 + X.q) → X.H => Bd X (β fun i => u' (Fin.castAdd X.q i)) (γ fun j => u' (Fin.natAdd (m + 1) j)))
      (fun i => u (Fin.natAdd 1 i))
    simp only [finCongr_apply] at ee
    have : ((fun i => u (Fin.natAdd 1 i)) ∘ Fin.cast (Nat.add_right_comm m 1 X.q)) =
        fun j => u (Fin.natAdd 1 (Fin.cast (Nat.add_right_comm m 1 X.q) j)) := rfl
    rw [this, ee]
    simp only [Bd_apply, Complex.real_smul]
    push_cast
    ring_nf
  rw [ArtinGaloisProofs.WedgeExtDeriv.wedge_eq_smul_alternatization, e1, alt_smul]
  rw [alt_absorb (p := 1) (r := m + X.q + 1)
    (fun v0 u' => c * X.dlog x (v0 0) * (β (fun i => u' (Fin.cast (Nat.add_right_comm m 1 X.q) (Fin.castAdd X.q i))) ⬝ᵥ
      γ (fun j => u' (Fin.cast (Nat.add_right_comm m 1 X.q) (Fin.natAdd (m + 1) j)))))]
  rw [alt_equiv (exactWedgeClosedSlotEquiv X h) _ (fun j => X.e (X.b₀ j))]
  rw [top_alt]
  have e2 : (fun u : Unit ⊕ Fin X.q' ⊕ Fin X.q → X.H =>
      c * X.dlog x (u (exactWedgeClosedSlotEquiv X h (Fin.castAdd (m + X.q + 1) 0))) *
        (β (fun i => u (exactWedgeClosedSlotEquiv X h (Fin.natAdd 1 (Fin.cast (Nat.add_right_comm m 1 X.q) (Fin.castAdd X.q i))))) ⬝ᵥ
          γ (fun j => u (exactWedgeClosedSlotEquiv X h (Fin.natAdd 1 (Fin.cast (Nat.add_right_comm m 1 X.q) (Fin.natAdd (m + 1) j))))))) =
      fun u => c * (X.dlog x (u (.inl ())) * (A (fun i => u (.inr (.inl i))) ⬝ᵥ γ (fun i => u (.inr (.inr i))))) := by
    funext u
    simp only [exactWedgeClosedSlotEquiv_zero, exactWedgeClosedSlotEquiv_left, exactWedgeClosedSlotEquiv_right, hA]
    ring
  simp only [e2, alt_mul]
  rw [show X.q'.factorial = (m + 1).factorial by rw [h]]
  simp only [Complex.real_smul, Nat.factorial_one]
  push_cast
  have hf : ((m + X.q + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

end
end ArtinGaloisProofs.SlabStokes
