import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FermatCovers.MarkedLineGroup

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

section
variable (l : ℕ) [Fact l.Prime] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l])
def IsContinuousCharacterOn₂ {M : Type} [AddCommGroup M] [TopologicalSpace M] (V : Subgroup H) (χ : H → M) : Prop :=
  ContinuousOn χ (V : Set H) ∧ ∀ g ∈ V, ∀ g' ∈ V, χ (g * g') = χ g + χ g'
def Tr (V V' : Subgroup H) (B : Finset H) : Prop := (∀ c ∈ B, c ∈ V) ∧ ∀ g ∈ V, ∃! c, c ∈ B ∧ c⁻¹ * g ∈ V'
def IsWeilPolynomial₂ (q : ℕ) (P : Polynomial ℤ) : Prop := P.Monic ∧ ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ ^ 2 = (q : ℝ)
def IntersectionForms : Prop := ∀ V : Subgroup H, IsOpen (V : Set H) → ∀ w ∈ V, IsContinuousCharacterOn₂ V (b V w) ∧ IsContinuousCharacterOn₂ V (b V · w) ∧ b V w w = 0 ∧
  ((∀ v ∈ V, b V w v = 0) → ∀ χ : H → ℤ_[l], IsContinuousCharacterOn₂ V χ → χ w = 0) ∧
  (∀ v ∈ V, b (V.map (ψ : H →* H)) (ψ w) (ψ v) = (Q : ℤ_[l]) * b V w v ∧
    ∀ g : H, b (V.map (MulAut.conj g).toMonoidHom) (g * w * g⁻¹) (g * v * g⁻¹) = b V w v) ∧
  ∀ (V₁ : Subgroup H) (B : Finset H) (v : H), V ≤ V₁ → Tr V₁ V B → (∀ c ∈ B, c⁻¹ * v * c ∈ V) → b V₁ w v = ∑ c ∈ B, b V w (c⁻¹ * v * c)
variable (H) in
def CentralLiftsOnNonOpenSubgroups : Prop := ∀ Γ : Subgroup H, IsClosed (Γ : Set H) → ¬ IsOpen (Γ : Set H) → ∀ (P P' : Type) [Group P] [Group P'] [Finite P'] (e : P' →* P) (f : Γ →* P),
  IsPGroup l P' → Function.Surjective e → e.ker ≤ Subgroup.center P' → Nat.card e.ker = l →
  IsOpen (f.ker : Set Γ) → ∃ f' : Γ →* P', IsOpen (f'.ker : Set Γ) ∧ e.comp f' = f
def Ax0 : Prop := 2 ≤ Q ∧ ¬ l ∣ Q ∧ (∃ T : Finset H, (Subgroup.closure (T : Set H)).topologicalClosure = ⊤) ∧
  (∀ N : Subgroup H, N.Normal → IsOpen (N : Set H) → ∃ k : ℕ, ∀ g : H, g⁻¹ * (⇑ψ)^[l ^ k] g ∈ N) ∧
  (∀ d : ℕ, ∃ i : ℕ, ∀ T : Finset H, IsOpen ((Subgroup.closure (T : Set H)).topologicalClosure : Set H) →
    i ≤ (Subgroup.closure (T : Set H)).topologicalClosure.index → d ≤ T.card) ∧
  ∀ (V : Subgroup H) (m : ℕ), IsOpen (V : Set H) → 1 ≤ m → (∀ g : H, g ∈ V ↔ (⇑ψ)^[m] g ∈ V) → ∃ P : Polynomial ℤ, IsWeilPolynomial₂ (Q ^ m) P ∧
    ∀ χ : H → ℤ_[l], IsContinuousCharacterOn₂ V χ → ∀ v ∈ V, P.sum (fun i a => (a : ℤ_[l]) * χ ((⇑ψ)^[m * i] v)) = 0
def Ax : Prop := Ax0 l ψ Q ∧ IntersectionForms l ψ Q b ∧ CentralLiftsOnNonOpenSubgroups l H ∧ ∀ (V : Subgroup H) (χ : H → ZMod l), IsOpen (V : Set H) → IsContinuousCharacterOn₂ V χ →
  ∃ χ' : H → ℤ_[l], IsContinuousCharacterOn₂ V χ' ∧ ∀ g ∈ V, PadicInt.toZMod (χ' g) = χ g
def IsGoodProLLevel (Φ U : Subgroup H) {r : ℕ} (x : Fin r → Φ) : Prop := IsClosed (Φ : Set H) ∧ ¬ IsOpen (Φ : Set H) ∧ IsOpen (U : Set H) ∧ Φ ≤ U ∧
  (∀ g : H, g ∈ Φ ↔ (⇑ψ)^[1] g ∈ Φ) ∧ (∀ g : H, g ∈ U ↔ (⇑ψ)^[1] g ∈ U) ∧ CgFreeOn l x ∧
  (∃ χ : Fin r → H → ℤ_[l], ∀ i : Fin r, IsContinuousCharacterOn₂ U (χ i) ∧ ∀ j : Fin r, χ i (x j : H) = if i = j then 1 else 0) ∧
  ∀ g ∈ U, g ∉ Φ → (∀ a ∈ Φ, g⁻¹ * a * g ∈ Φ → a = 1) ∧ ∀ m : ℕ, m ≥ 1 → ∀ a ∈ Φ, ∀ a' ∈ Φ, (⇑ψ)^[m] g ≠ a * g * a'
end
def ProLGoodLevelStatement : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l]), Ax l ψ Q b →
  ∀ T : Finset H, (∀ g : H, g ∈ (Subgroup.closure (T : Set H)).topologicalClosure ↔ (⇑ψ)^[1] g ∈ (Subgroup.closure (T : Set H)).topologicalClosure) →
    (Subgroup.closure (T : Set H)).topologicalClosure = ⊥ ∨ IsOpen ((Subgroup.closure (T : Set H)).topologicalClosure : Set H)
def FreeClosedSubgroupCriterion : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => CentralLiftsOnNonOpenSubgroups l H → ∀ (r : ℕ) (Γ : Subgroup H) (x : Fin r → Γ) (χ : Fin r → H → ZMod l),
  Γ = (Subgroup.closure (Set.range fun i : Fin r => (x i : H))).topologicalClosure → ¬ IsOpen (Γ : Set H) →
  (∀ i : Fin r, IsContinuousCharacterOn₂ Γ (χ i) ∧ ∀ j : Fin r, χ i (x j : H) = if i = j then 1 else 0) → CgFreeOn l x
def GoodLevelExists₂ : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (ψ : H ≃ₜ* H) (Q : ℕ) (b : Subgroup H → H → H → ℤ_[l]), Ax l ψ Q b →
  ∀ (T : Finset H) (U₀ : Subgroup H), (∀ g : H, g ∈ (Subgroup.closure (T : Set H)).topologicalClosure ↔ (⇑ψ)^[1] g ∈ (Subgroup.closure (T : Set H)).topologicalClosure) →
    ¬ IsOpen ((Subgroup.closure (T : Set H)).topologicalClosure : Set H) → IsOpen (U₀ : Set H) → (Subgroup.closure (T : Set H)).topologicalClosure ≤ U₀ →
    ∃ U : Subgroup H, U ≤ U₀ ∧ ∃ (r : ℕ) (x : Fin r → (Subgroup.closure (T : Set H)).topologicalClosure), IsGoodProLLevel l ψ (Subgroup.closure (T : Set H)).topologicalClosure U x
def GoodLevelOfFreeCriterion : Prop := FreeClosedSubgroupCriterion → GoodLevelExists₂

end ProLTower
end G
end PadicSections
