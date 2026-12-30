import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace StableImageTrace

def stab {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (T : M →ₗ[R] M) :
    Submodule R M :=
  ⨅ m : ℕ, LinearMap.range (T ^ m)

def Fit : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (T : M →ₗ[R] M),
    (∃ C : Submodule R M, IsCompl (stab T) C) ∧ Module.Free R (stab T)

def Swap : Prop :=
  ∀ (R : Type) [CommRing R] (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [IsArtinian R M] [IsNoetherian R M] [IsArtinian R N] [IsNoetherian R N]
    (f : M →ₗ[R] N) (g : N →ₗ[R] M),
    Set.BijOn f (stab (g ∘ₗ f) : Set M) (stab (f ∘ₗ g) : Set N)

def GmTr : Prop :=
  ∀ (Q : ℕ) (N i : ℤ), 2 ≤ Q → |i| ≤ ((Q : ℤ) - 1) * N →
    (((Finset.Icc (-N) N).filter (fun j => (Q : ℤ) * j = i + j)).card =
        if ((Q : ℤ) - 1) ∣ i then 1 else 0) ∧
    (∀ j ∈ Finset.Icc (-N) N, (Q : ℤ) ∣ i + j → (i + j) / Q ∈ Finset.Icc (-N) N) ∧
    ∀ (F : Type) [Field F] (z : Fˣ), IsPrimitiveRoot z (Q - 1) →
      ∑ k ∈ Finset.range (Q - 1), (((z ^ k) ^ i : Fˣ) : F) =
        if ((Q : ℤ) - 1) ∣ i then ((Q - 1 : ℕ) : F) else 0

def PowIdem : Prop :=
  ∀ (S : Type) [Monoid S] [TopologicalSpace S] [ContinuousMul S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S] (g : S),
    ∃ e : S, e * e = e ∧ Filter.Tendsto (fun n : ℕ => g ^ n.factorial) Filter.atTop (nhds e)

def IdRk : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (E E' : Module.End R M), E * E = E → E' * E' = E' → E' = E * E' * E →
    Module.finrank R (LinearMap.range E') = Module.finrank R (LinearMap.range E) → E' = E

def MinRk : Prop :=
  ∀ (S : Type) [Monoid S] [TopologicalSpace S] [ContinuousMul S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S]
    (R : Type) [CommRing R] [IsLocalRing R] [Finite R]
    (ι : Type) [Fintype ι] (L : ι → Type) [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    [∀ i, Module.Free R (L i)] [∀ i, Module.Finite R (L i)]
    (ρ : ∀ i, S →* Module.End R (L i)), (∀ i, IsLocallyConstant (ρ i)) →
    ∀ S' : Set S, IsClosed S' → S'.Nonempty → (∀ a ∈ S', ∀ b ∈ S', a * b ∈ S') →
    ∃ e ∈ S', e * e = e ∧
      (∀ g ∈ S', ∀ i, Set.BijOn (ρ i (e * g * e)) (LinearMap.range (ρ i e) : Set (L i))
        (LinearMap.range (ρ i e) : Set (L i))) ∧
      ∀ e₂ ∈ S', e₂ * e₂ = e₂ → ∀ i,
        Module.finrank R (LinearMap.range (ρ i e)) ≤ Module.finrank R (LinearMap.range (ρ i e₂))

def GrpCl : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (S : Set G), IsClosed S → S.Nonempty →
    (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → (1 : G) ∈ S ∧ ∀ g ∈ S, g⁻¹ ∈ S

def TrCyc : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (E B₁ B₂ : Module.End R M), E * E = E →
    LinearMap.trace R M (B₁ * E * B₂) =
      LinearMap.trace R (LinearMap.range E)
        (((E * B₂ * B₁).codRestrict (LinearMap.range E)
          (fun x => LinearMap.mem_range_self E (B₂ (B₁ x)))) ∘ₗ (LinearMap.range E).subtype)

def PowIdemF : Prop :=
  ∀ (S : Type) [Monoid S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (ι : Type) (M : ι → Type) [∀ i, Monoid (M i)] [∀ i, Finite (M i)] (f : ∀ i, S →* M i),
    (∀ i, IsLocallyConstant (f i)) → (∀ a b : S, (∀ i, f i a = f i b) → a = b) → ∀ g : S,
    ∃ e : S, e * e = e ∧ Filter.Tendsto (fun n : ℕ => g ^ n.factorial) Filter.atTop (nhds e)

end StableImageTrace
end G
end PadicSections
