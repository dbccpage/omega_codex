import Mathlib

namespace PadicSections
namespace G
namespace ConjugationTraceFormula

variable {A k : Type} [CommRing A] [CommRing k] [Algebra A k] {G : Type} [Group G]
  {P M : Type} [AddCommGroup P] [Module A P] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower A k M]

def homSub (Γ : Subgroup G) (ρP : Representation A G P) (ρM : Representation k G M) :
    Submodule k (P →ₗ[A] M) where
  carrier := {φ | ∀ γ : Γ, φ ∘ₗ ρP γ = (ρM γ).restrictScalars A ∘ₗ φ}
  add_mem' := by
    intro a b ha hb γ
    rw [LinearMap.add_comp, LinearMap.comp_add, ha γ, hb γ]
  zero_mem' := by intro γ; simp
  smul_mem' := by
    intro c a ha γ
    apply LinearMap.ext; intro x
    have hx := congrArg (fun f => f x) (ha γ)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hx
    simp [hx]

def conjHom {Γ : Subgroup G} (hΓ : Γ.Normal) (ρP : Representation A G P)
    (ρM : Representation k G M) (σ : G) : homSub Γ ρP ρM →ₗ[k] homSub Γ ρP ρM where
  toFun φ := ⟨(ρM σ).restrictScalars A ∘ₗ φ.1 ∘ₗ ρP σ⁻¹, by
    intro γ
    have hm : σ⁻¹ * (γ : G) * σ⁻¹⁻¹ ∈ Γ := hΓ.conj_mem _ γ.2 _
    have h := φ.2 ⟨_, hm⟩
    apply LinearMap.ext; intro x
    have hx := congrArg (fun f => f (ρP σ⁻¹ x)) h
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hx ⊢
    have e1 : ρP σ⁻¹ (ρP γ x) = ρP (σ⁻¹ * (γ : G) * σ⁻¹⁻¹) (ρP σ⁻¹ x) := by
      simp [← Module.End.mul_apply, ← map_mul]
    rw [e1, hx]
    simp only [← Module.End.mul_apply, ← map_mul]
    congr 2; group⟩
  map_add' a b := by ext x; simp
  map_smul' c a := by ext x; simp

def FreeOver (Γ : Subgroup G) (ρP : Representation A G P) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis (Γ × ι) A P),
    ∀ (γ δ : Γ) (i : ι), ρP γ (b (δ, i)) = b (γ * δ, i)

def centralizerIn₂ (Γ : Subgroup G) (ψ : G) : Subgroup G := Γ ⊓ Subgroup.centralizer {ψ}

def Reps (Γ : Subgroup G) (σ : G) (S : Finset Γ) : Prop :=
  ∀ γ : Γ, ∃! s, s ∈ S ∧ ∃ δ : Γ, (δ : G) * (σ * γ) * (δ : G)⁻¹ = σ * s

def Stmt : Prop :=
  ∀ (A k : Type) [CommRing A] [IsDomain A] [CharZero A] [CommRing k] [Algebra A k]
    (G : Type) [Group G]
    (P M : Type) [AddCommGroup P] [Module A P] [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower A k M] [Module.Free k M] [Module.Finite k M]
    (Γ : Subgroup G) [Fintype Γ] (hΓ : Γ.Normal)
    (ρP : Representation A G P) (ρM : Representation k G M), FreeOver Γ ρP → ∀ σ : G,
    (∃ q : Γ → A, ∀ γ : Γ,
      (Nat.card (centralizerIn₂ Γ (σ * γ)) : A) * q γ = LinearMap.trace A P (ρP (σ * γ)⁻¹)) ∧
    ∀ (q : Γ → A), (∀ γ : Γ,
      (Nat.card (centralizerIn₂ Γ (σ * γ)) : A) * q γ = LinearMap.trace A P (ρP (σ * γ)⁻¹)) →
    ∀ S : Finset Γ, Reps Γ σ S →
      LinearMap.trace k _ (conjHom hΓ ρP ρM σ) =
        ∑ s ∈ S, algebraMap A k (q s) * LinearMap.trace k M (ρM (σ * s))

end ConjugationTraceFormula
end G
end PadicSections
