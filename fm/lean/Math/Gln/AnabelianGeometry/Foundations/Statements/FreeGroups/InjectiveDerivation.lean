import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G
namespace PuncturedLineSections

def InjectivityProperty : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (J : Set ι) [DecidablePred (· ∈ J)] (b : ι → ι → k) (la : ι → k) (D : FreeAlgebra k ι →ₗ[k] FreeAlgebra k ι),
  (∀ j ∈ J, la j = 0 ∧ ∑ i, b j i * la i ≠ 0) → (∀ u v : FreeAlgebra k ι, D (u * v) = D u * v + u * D v) →
  (∀ i : ι, D (FreeAlgebra.ι k i) = (∑ j, b i j • FreeAlgebra.ι k j) * FreeAlgebra.ι k i - FreeAlgebra.ι k i * ∑ j, b i j • FreeAlgebra.ι k j) →
  ∀ u : FreeAlgebra k ι, FreeAlgebra.lift k (fun i : ι => if i ∈ J then (0 : FreeAlgebra k ι) else FreeAlgebra.ι k i) u = 0 → D u = 0 → u = 0
def Ncl {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (T : Set H) : Subgroup H := (Subgroup.normalClosure T).topologicalClosure
def TruncatedMagnusAlgebra : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (m : ℕ) (x : Fin m → H), CgProL l H → CgFreeOn l x → ∀ (N : Subgroup H) [N.Normal], IsOpen (N : Set H) →
  ∃ (R : ℕ) (A : Type) (_ : Ring A) (_ : Algebra ℤ_[l] A) (q : FreeAlgebra ℤ_[l] (Fin m) →ₐ[ℤ_[l]] A) (μ : H →* Aˣ) (ψ : A →+* MonoidAlgebra (ZMod l) (H ⧸ N)), 1 ≤ R ∧ Function.Surjective q ∧
    (∀ u : FreeAlgebra ℤ_[l] (Fin m), q u = 0 ↔ u ∈ Submodule.span ℤ_[l] {w : FreeAlgebra ℤ_[l] (Fin m) | ∃ L : List (Fin m), R < L.length ∧ w = (L.map (FreeAlgebra.ι ℤ_[l])).prod}) ∧
    (∀ i, (μ (x i) : A) = 1 + q (FreeAlgebra.ι ℤ_[l] i)) ∧ (∀ e : ℕ, IsOpen {h : H | ∃ v : A, (μ h : A) = 1 + l ^ e • v}) ∧
    (∀ h : H, ψ (μ h : A) = MonoidAlgebra.of (ZMod l) (H ⧸ N) (QuotientGroup.mk h)) ∧ (∀ L : List (Fin m), R ≤ L.length → ψ (q (L.map (FreeAlgebra.ι ℤ_[l])).prod) = 0) ∧
    ∀ α : H →* H, Continuous α → ∃ φ : A →ₐ[ℤ_[l]] A, ∀ h : H, φ (μ h : A) = μ (α h)
def ProfiniteGroupProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (m : ℕ) (x : Fin m → H), CgProL l H → CgFreeOn l x → ∀ (m' : ℕ) (σ : Fin m' → Fin m) (N : Subgroup H) [N.Normal], Function.Injective σ → N = Ncl (x '' (Set.range σ)ᶜ) →
  CgProL l (H ⧸ N) ∧ CgFreeOn l fun r : Fin m' => (QuotientGroup.mk (x (σ r)) : H ⧸ N)
def AuxiliaryPrimeStatement₃ : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (m : ℕ) (x : Fin m → H), CgProL l H → CgFreeOn l x → ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (Kb : Subgroup Γ) (F γ₀ : Γ) (Q : ℕ) (α : Γ →* MulAut H) (c : Γ → H)
    (J : Set (Fin m)) (la : H →* Multiplicative (ZMod l)), (Continuous fun z : Γ × H => α z.1 z.2) → Continuous c → (∀ g h : Γ, c (g * h) = c g * α g (c h)) →
  (∀ g : Γ, c g ∈ Ncl (x '' J) ∧ ∀ i ∈ J, α g (x i) ∈ Ncl (x '' J)) → (∀ γ ∈ Kb, F * γ * F⁻¹ ∈ Kb ∧ c γ ∈ (commutator H).topologicalClosure ∧ ∀ i, ∃ f : H, α γ (x i) = f * x i * f⁻¹) →
  2 ≤ Q → l ∣ Q - 1 → (∀ i, α F (x i) * (x i ^ Q)⁻¹ ∈ (commutator H).topologicalClosure) →
  (∀ (r : ℕ) (e : Γ → ℤ_[l]), 2 ≤ r → ContinuousOn e (Kb : Set Γ) → (∀ γ ∈ Kb, (∀ δ ∈ Kb, e (γ * δ) = e γ + e δ) ∧ e (F * γ * F⁻¹) = (Q : ℤ_[l]) ^ r * e γ) → ∀ γ ∈ Kb, e γ = 0) →
  IsOpen (la.ker : Set H) → γ₀ ∈ Kb → (∀ i ∈ J, la (x i) = 1 ∧ ∃ f : H, α γ₀ (x i) = f * x i * f⁻¹ ∧ la f ≠ 1) → ∃ y : H, c F = y⁻¹ * α F y

end PuncturedLineSections
end G
end PadicSections
