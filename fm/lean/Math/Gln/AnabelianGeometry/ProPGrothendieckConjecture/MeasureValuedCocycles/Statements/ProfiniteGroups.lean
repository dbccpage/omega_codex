import Mathlib

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
class Pf (P : Type) [Group P] [TopologicalSpace P] : Prop extends IsTopologicalGroup P, CompactSpace P, TotallyDisconnectedSpace P
section
variable (p : ℕ) [Fact p.Prime] {G P E P' E' : Type} [Group G] [TopologicalSpace G] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E]
  [Group P'] [TopologicalSpace P'] [Group E'] [TopologicalSpace E'] {n : ℕ}
def Fr (a b : P) : Prop := (∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e) ∧
  ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ u v : D, ∃! t : P →* D, IsLocallyConstant t ∧ t a = u ∧ t b = v
variable {p}
structure MarkedFreeProPExtension (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2))) (P E : Type) [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] where
  j : P →ₜ* E
  π : E →ₜ* G
  c : Fin (n + 2) → Multiplicative ℤ_[p] →ₜ* P
  inj : Function.Injective j
  surj : Function.Surjective π
  ex : ∀ e, π e = 1 ↔ ∃ q, j q = e
  free : Fr p (c 0 (ofAdd 1)) (c 1 (ofAdd 1))
  mark : ∀ e i, ∃ q, e * j (c i (ofAdd 1)) * e⁻¹ = j (q * c (s (π e) i) (ofAdd (χ (π e) : ℤ_[p])) * q⁻¹)
variable {χ : G →* ℤ_[p]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))} (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P' E') (l : Fin (n + 2) → ℤ_[p])
def Loc (J : Subgroup G) : Prop := ∃ θ : J.comap M.π.toMonoidHom ≃ₜ* J.comap M'.π.toMonoidHom, (∀ e, M'.π (θ e).1 = M.π e.1) ∧
  ∀ i e, e.1 = M.j (M.c i (ofAdd 1)) → ∃ q, (θ e).1 = M'.j (q * M'.c i (ofAdd (l i)) * q⁻¹)
def IsCuspScalingIso (Θ : E ≃ₜ* E') : Prop := (∀ e, M'.π (Θ e) = M.π e) ∧ ∀ i, ∃ q, Θ (M.j (M.c i (ofAdd 1))) = M'.j (q * M'.c i (ofAdd (l i)) * q⁻¹)
def One : Prop := ∃ Θ, IsCuspScalingIso M M' l Θ ∧ ∀ Θ', IsCuspScalingIso M M' l Θ' → ∃ q, ∀ e, Θ' e = M'.j q * Θ e * (M'.j q)⁻¹
end
def cy (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ :=
  (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω)
def A0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω P E P' E' : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E']
  (n : ℕ) (s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (n + 2))) (M : MarkedFreeProPExtension (cy p K Ω) s P E) (M' : MarkedFreeProPExtension (cy p K Ω) s P' E') (l : Fin (n + 2) → ℤ_[p]),
  (∀ g i, l (s g i) = l i) →
  (∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)), w.IsMaximal ∧ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v ∧
    J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ Loc M M' l J) → One M M' l
def C1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω P E P' E' : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E']
  (s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (1 + 2))) (M : MarkedFreeProPExtension (cy p K Ω) s P E) (M' : MarkedFreeProPExtension (cy p K Ω) s P' E') (l : Fin (1 + 2) → ℤ_[p])
  (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)),
  (∀ v v' : Ideal (𝓞 K), v.IsMaximal → v'.IsMaximal → (p : 𝓞 K) ∈ v → (p : 𝓞 K) ∈ v' → v = v') →
  M.c 0 (ofAdd 1) * M.c 1 (ofAdd 1) * M.c 2 (ofAdd 1) = 1 → M'.c 0 (ofAdd 1) * M'.c 1 (ofAdd 1) * M'.c 2 (ofAdd 1) = 1 →
  w.IsMaximal → (p : 𝓞 Ω) ∈ w → J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 → Loc M M' l J → One M M' l
def ExistsExtensionTwoClasses : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω],
  ∃ (P E : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
    (M : MarkedFreeProPExtension (n := 0) (cy p K Ω) 1 P E), ∀ J, Loc M M (fun _ => 1) J
end ProPGrothendieck.MeasureValuedCocycles
