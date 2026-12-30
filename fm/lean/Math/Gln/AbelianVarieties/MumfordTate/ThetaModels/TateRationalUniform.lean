import Gln.AbelianVarieties.MumfordTate.ThetaModels.Main
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateForms.RationalUniform

open Abc.ThetaFunction Abc.ComplexTorus Abc.Galois Abc.AbelianVariety Abc.AbelianVariety.Torus
open Matrix Complex AlgebraicGeometry

namespace MumfordTateTateForms

open Bridge

def TateRationalUniform : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (e : AlgebraicClosure ℚ →+* ℂ) (A : Variety K) (g : ℕ), varietyDimension A = g →
    (∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : (Fin g → ℂ) →+ ComplexPoints A e),
      IsExponential t u) ∧
    ∀ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : (Fin g → ℂ) →+ ComplexPoints A e),
      IsExponential t u →
      Nonempty (Module.Basis (Fin (g + g)) ℤ u.ker) ∧
      ∀ b : Module.Basis (Fin (g + g)) ℤ u.ker,
        (∀ (l : ℕ) [Fact l.Prime] (σ : ℂ ≃+* ℂ) (h : ∀ z ∈ K, σ (e z) = e z),
          ∃! R, IsTateMatrix u (fun i => (b i : Fin g → ℂ)) l (conjugation A h) R) ∧
        ∀ k : ℕ, ∃ (W : Submodule ℚ ((Fin (2 * k) → Fin (g + g)) → ℚ)) (F₀ : IntermediateField ℚ ℂ),
          FiniteDimensional ℚ F₀ ∧ ∀ (l : ℕ) [Fact l.Prime],
          (padicSpan W l : Set _) = TateForms u (fun i => (b i : Fin g → ℂ))
            (G := fun σ => ∀ z ∈ K, σ (e z) = e z) (fun _ h => conjugation A h) l k ∧
          (padicSpan W l : Set ((Fin (2 * k) → Fin (g + g)) → ℚ_[l])) =
            {w | ∀ (σ : ℂ ≃+* ℂ) (h : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ F₀, σ z = z) →
              ∀ R, IsTateMatrix u (fun i => (b i : Fin g → ℂ)) l (conjugation A h) R →
                FormFixed (R.map (↑))
                  (((cyclotomicCharacter ℂ l σ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) w}

theorem tateRationalUniform (core : CoreStatement) : TateRationalUniform := by
  intro K _ e A g hg
  subst hg
  obtain ⟨Ω, j, t⟩ := exists_isUniformization A e rfl
  obtain ⟨U₀, t₀, u₀, N, hu₀, N0, hj⟩ := t.exp
  refine ⟨⟨U₀, t₀, u₀, hu₀⟩, fun U s u hu => ?_⟩
  obtain ⟨k₁, d, d0, k₂⟩ := t.ker
  have H := holomorphic_of_isExp hu₀
  have mem := hu.mem
  rw [map_zero, ← map_zero u₀] at mem
  obtain ⟨M, hM⟩ : DifferentiableAt ℂ (fun z i => sectionValue (u₀ z).toSchemeHom U (s i)) 0 :=
    differentiableAt_pi.2 fun i => (H.hol U (s i) mem).2
  have fac := (isExp_lattice_conjugate_factor hu).2.2 _ u₀ M H hM
  obtain ⟨P, hP⟩ := t.sg.exists_continuousLinearEquiv_periodMap
  let L₀ := (M.toLinearMap.restrictScalars ℝ) ∘ₗ (N.mulVecLin.restrictScalars ℝ) ∘ₗ
    P.toLinearEquiv.toLinearMap ∘ₗ (spL _).toLinearMap
  have hL : ∀ x, u (L₀ x) = j (sp x) := fun x => by
    rw [hj, fac, ← hP]; rfl
  have h₁ : ∀ x, u (L₀ x) = 0 → ∀ a, ∃ m : ℤ, x a = m := fun x hx =>
    split_mem_realLattice_iff.1 (k₁ ((hL x).symm.trans hx))
  have inj : Function.Injective L₀ := (injective_iff_map_eq_zero _).2 fun x hx => by
    ext a
    by_contra n
    obtain ⟨m, hm⟩ := h₁ ((1 / (2 * x a)) • x) (by rw [map_smul, hx, smul_zero, map_zero]) a
    have n' : x a ≠ 0 := n
    have : (2 * m : ℤ) = 1 := by
      rw [Pi.smul_apply, smul_eq_mul] at hm
      field_simp at hm
      exact_mod_cast hm.symm
    omega
  let L := L₀.linearEquivOfInjective inj (by
    rw [← P.toLinearEquiv.finrank_eq, (spL _).finrank_eq])
  refine ⟨ker_basis u L h₁ d0 fun m => (hL _).trans ?_, fun b => ⟨fun l _ σ h =>
    existsUnique_tateMatrix u hu.surj b l _, fun k => ?_⟩⟩
  · convert k₂ _ (split_mem_realLattice_iff.2 fun a => ⟨m a, rfl⟩) using 2
    ext <;> simp [sp]
  · obtain ⟨F, nf, ⟨Θ⟩⟩ := exists_klein t
    simp only [← hL] at Θ
    exact tateForms_rational_uniform core u hu.surj b L h₁ _ Θ k

end MumfordTateTateForms
