import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.InertiaAction

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
  [TopologicalSpace F] (ρ : H0 →* MulAut F) (V : Subgroup F)

def galoisTransportFun (τ : H0) (s : padicInertiaSubgroup p) (hmem : ∀ v : V, ρ τ (v : F) ∈ V) (f : V → ℂ_[p]) :
    V → ℂ_[p] :=
  fun v => s • f ⟨ρ τ (v : F), hmem v⟩

variable {ρ V}

theorem galoisTransportFun_Z (ψ₁ ψ₂ : V →* ℂ_[p]ˣ) (τ : H0) (s : padicInertiaSubgroup p)
    (hmem : ∀ v : V, ρ τ (v : F) ∈ V)
    (hrel : ∀ v : V, (ψ₂ v : ℂ_[p]) = s • (ψ₁ ⟨ρ τ (v : F), hmem v⟩ : ℂ_[p]))
    (hcont : Continuous fun u : F => ρ τ u) {f : V → ℂ_[p]} (hf : f ∈ crossedHomSubmodule p V ψ₁) :
    galoisTransportFun ρ V τ s hmem f ∈ crossedHomSubmodule p V ψ₂ := by
  refine ⟨?_, fun v w => ?_⟩
  · have h1 : Continuous fun v : V => (⟨ρ τ (v : F), hmem v⟩ : V) :=
      (hcont.comp continuous_subtype_val).subtype_mk _
    exact (continuous_const_smul (s : padicAbsGaloisGroup p)).comp (hf.1.comp h1)
  · have hm : (⟨ρ τ ((v * w : V) : F), hmem (v * w)⟩ : V) =
        ⟨ρ τ (v : F), hmem v⟩ * ⟨ρ τ (w : F), hmem w⟩ := Subtype.ext (by simp [map_mul])
    simp only [galoisTransportFun, hm, hf.2, inertia_smul_add, padicInertia_smul_mul, hrel]

theorem galoisTransportFun_psi (ψ₁ ψ₂ : V →* ℂ_[p]ˣ) (τ : H0) (s : padicInertiaSubgroup p)
    (hmem : ∀ v : V, ρ τ (v : F) ∈ V)
    (hrel : ∀ v : V, (ψ₂ v : ℂ_[p]) = s • (ψ₁ ⟨ρ τ (v : F), hmem v⟩ : ℂ_[p])) :
    galoisTransportFun ρ V τ s hmem (fun u => (ψ₁ u : ℂ_[p]) - 1) = fun v => (ψ₂ v : ℂ_[p]) - 1 := by
  funext v
  simp only [galoisTransportFun, padicInertia_smul_sub, inertia_smul_one, hrel]

theorem galoisTransportFun_smul (τ : H0) (s : padicInertiaSubgroup p) (hmem : ∀ v : V, ρ τ (v : F) ∈ V) (b : ℂ_[p])
    (g : V → ℂ_[p]) : galoisTransportFun ρ V τ s hmem (b • g) = (s • b) • galoisTransportFun ρ V τ s hmem g := by
  funext v
  simp only [galoisTransportFun, Pi.smul_apply, smul_eq_mul, padicInertia_smul_mul]

theorem galoisTransportFun_sum {d : ℕ} (τ : H0) (s : padicInertiaSubgroup p) (hmem : ∀ v : V, ρ τ (v : F) ∈ V)
    (c : Fin d → ℂ_[p]) (g : Fin d → V → ℂ_[p]) :
    galoisTransportFun ρ V τ s hmem (∑ i, c i • g i) = ∑ i, (s • c i) • galoisTransportFun ρ V τ s hmem (g i) := by
  funext v
  simp only [galoisTransportFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, padicInertia_smul_sum, padicInertia_smul_mul]

theorem galoisTransportFun_sub (τ : H0) (s : padicInertiaSubgroup p) (hmem : ∀ v : V, ρ τ (v : F) ∈ V)
    (f g : V → ℂ_[p]) :
    galoisTransportFun ρ V τ s hmem (f - g) = galoisTransportFun ρ V τ s hmem f - galoisTransportFun ρ V τ s hmem g := by
  funext v
  simp only [galoisTransportFun, Pi.sub_apply, padicInertia_smul_sub]

theorem galoisTransportFun_inverse (τ τ' : H0) (s : padicInertiaSubgroup p) (hmem : ∀ v : V, ρ τ (v : F) ∈ V)
    (hmem' : ∀ v : V, ρ τ' (v : F) ∈ V) (hinv : ∀ u : F, ρ τ (ρ τ' u) = u) (f : V → ℂ_[p]) :
    galoisTransportFun ρ V τ' s⁻¹ hmem' (galoisTransportFun ρ V τ s hmem f) = f := by
  funext v
  simp only [galoisTransportFun, inertia_inv_smul_smul]
  congr 1
  exact Subtype.ext (hinv v)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
