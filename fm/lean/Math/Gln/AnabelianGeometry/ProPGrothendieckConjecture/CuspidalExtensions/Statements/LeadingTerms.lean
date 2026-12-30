import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Shuffles

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Classical
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Group F] [TopologicalSpace F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A)
def KernelMeasureFiltration.J0 : Prop := ∀ j, ∀ f ∈ Λ.H (j + 1), KillsShuffles (Λ.pr (j + 1) f)
def KernelMeasureFiltration.J1 : Prop := ∀ j (m : TestFunctionFunctional p (Fin (j + 1) → F)), IsPadicMeasure₂ m → (KillsShuffles m ↔ ∃ f ∈ Λ.H (j + 1), Λ.pr (j + 1) f = m)
def KernelMeasureFiltration.J2 : Prop := ∀ j, ∀ f ∈ Λ.H (j + 1), ∀ (u : ℤ_[p]) k (φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k))) (ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))), (∀ t, ψ t = φ (Fin.snoc t 1) - φ (Fin.cons 1 t)) →
    Λ.pr (j + 2) (f * A.c u * f⁻¹ * (A.c u)⁻¹) k φ = PadicInt.toZModPow k u * Λ.pr (j + 1) f k ψ
def KernelMeasureFiltration.J3 : Prop := ∀ j, ∀ f ∈ Λ.H (j + 2), ∃ γ ∈ Λ.H (j + 1), ∀ k (φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k))), (∀ (x : F) t, φ (x • t) = φ t) →
    Λ.pr (j + 2) f k φ = Λ.pr (j + 2) (γ * A.c 1 * γ⁻¹ * (A.c 1)⁻¹) k φ
def KernelMeasureFiltration.J4 : Prop := ∀ (S : ProPSurfaceGroup p g n F) (x y : Fin g → P) (z : Fin (n + 1) → P) (u : ℤ_[p]ˣ) (j : ℕ), (∀ i, A.φ (x i) = S.a i) → (∀ i, A.φ (y i) = S.b i) →
    (∀ i, A.φ (z i.castSucc) = S.c i (ofAdd 1)) → (∃ q ∈ A.N, z (Fin.last n) = q * A.c u * q⁻¹) → rel x y z ∈ Λ.H (j + 1) →
    (∀ k (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))), (∀ (s : F) t, φ (s • t) = φ t) → Λ.pr (j + 1) (rel x y z) k φ = 0) →
    ∃ (a b : Fin g → P) (c : Fin (n + 1) → P), (∀ i, a i ∈ Λ.H (j + 1) ∧ b i ∈ Λ.H (j + 1)) ∧ (∀ i, c i ∈ Λ.H (j + 1)) ∧
      rel (fun i => a i * x i) (fun i => b i * y i) (fun i => c i * z i * (c i)⁻¹) = 1
def IsParabolicFunctionCocycle (S : ProPSurfaceGroup p g n F) {j : ℕ} {R : Type} [AddCommGroup R] (z : F × (Fin j → F) → R) : Prop := IsLocallyConstant z ∧
  (∀ x y t, z (x * y, t) = z (x, MulAut.conj y ∘ t) + z (y, t)) ∧
  ∀ i, ∃ ξ : (Fin j → F) → R, IsLocallyConstant ξ ∧ ∀ t, z (S.c i (ofAdd 1), t) = ξ (MulAut.conj (S.c i (ofAdd 1)) ∘ t) - ξ t
def IsParabolicMeasureCocycle (S : ProPSurfaceGroup p g n F) {j : ℕ} (o : F → TestFunctionFunctional p (Fin j → F)) : Prop := IsTwistedMeasureCocycle (fun _ => 1) (fun x => (MulAut.conj x ∘ ·)) o ∧ IsCoboundaryOnCusps S o
end
def FJa : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F), ∃ Λ : KernelMeasureFiltration A, Λ.J0 ∧ Λ.J2
def FJb : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F) (Λ : KernelMeasureFiltration A), Λ.J0 → Λ.J2 → Λ.J1 ∧ Λ.J3
def FJc : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F) (Λ : KernelMeasureFiltration A), Λ.J1 → Λ.J2 → Λ.J3 → Λ.J4
theorem leadingTerms_FJ_of_parts : FJa → FJb → FJc → FiltrationBracketsExactImage := fun a b c p _ g n P F _ _ _ _ _ _ A => by
  obtain ⟨Λ, h0, h2⟩ := a p g n P F A
  obtain ⟨h1, h3⟩ := b p g n P F A Λ h0 h2
  exact ⟨Λ, h1, h2, h3, c p g n P F A Λ h1 h2 h3⟩
def CocyclePairingFunctionsMeasures : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (j : ℕ), 2 < 2 * g + n →
  ∃ ν : ∀ k, (F × (Fin (j + 1) → F) → ZMod (p ^ k)) → (F → TestFunctionFunctional p (Fin (j + 1) → F)) → ZMod (p ^ k), (∀ k z, IsParabolicFunctionCocycle S z →
    (∃ (l : ℕ) (x : Fin l → F) (ψ : Fin l → LocallyConstant _ (ZMod (p ^ k))), (∀ t, ∑ i, (ψ i (MulAut.conj (x i) ∘ t) - ψ i t) = 0) ∧
      ∀ o, ν k z o = ∑ i, o (x i) k (ψ i)) ∧ ∀ o, IsParabolicMeasureCocycle S o →
    (∀ z', IsParabolicFunctionCocycle S z' → ν k (z + z') o = ν k z o + ν k z' o) ∧ (∀ k' (θ : ZMod (p ^ k) →+ ZMod (p ^ k')), ν k' (θ ∘ z) o = θ (ν k z o)) ∧
    (∀ ξ : (Fin (j + 1) → F) → ZMod (p ^ k), IsLocallyConstant ξ → (∀ x t, z (x, t) = ξ (MulAut.conj x ∘ t) - ξ t) → ν k z o = 0) ∧
    ((∀ x t, z (x, t) = z (x, 1)) → (∀ x, M0 (o x)) → ν k z o = 0) ∧
    (∀ (e : (Fin (j + 1) → F) → ZMod (p ^ k)) (o' : F → TestFunctionFunctional p (Fin (j + 1) → F)), IsLocallyConstant e → (∀ (x : F) t, e (MulAut.conj x ∘ t) = e t) →
      (∀ x (φ ψ : LocallyConstant _ (ZMod (p ^ k))), (∀ t, ψ t = e t * φ t) → o' x k φ = o x k ψ) → ν k z o' = ν k (fun y => e y.2 * z y) o) ∧
    ∀ (σ : MulAut F) (u : ℤ_[p]ˣ) o', Continuous σ → S.HasCuspExponent σ u → IsScaledTransportOf σ u o o' →
      ν k z o' = PadicInt.toZModPow k ((u : ℤ_[p]) ^ j) * ν k (fun y => z (σ y.1, σ ∘ y.2)) o) ∧
    ∀ o, IsParabolicMeasureCocycle S o → (∀ k z, IsParabolicFunctionCocycle S z → ν k z o = 0) → ∃ m, IsPadicMeasure₂ m ∧ ∀ x, Bd 1 (MulAut.conj x ∘ ·) (o x) m
end ProPGrothendieck.CuspidalExtension
