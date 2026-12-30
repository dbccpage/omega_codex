import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGalois.BlockPermutationLemmas

section F52
variable {B : Type} [CommRing B] {N : ℕ}
def Phi (m : ℕ) : MvPolynomial (Fin N ⊕ Fin N) B :=
  ∏ a : Fin N, ∏ a' : Fin N, if ((a : ℕ) < m) ≠ ((a' : ℕ) < m) then
    (MvPolynomial.X (Sum.inl a) - MvPolynomial.X (Sum.inr a')) else 1
def BlockPermutationGroup (N m : ℕ) : Subgroup (Equiv.Perm (Fin N)) where
  carrier := {σ | ∀ a, ((σ a : ℕ) < m) ↔ ((a : ℕ) < m)}
  one_mem' a := Iff.rfl
  mul_mem' {σ τ} hσ hτ a := (hσ (τ a)).trans (hτ a)
  inv_mem' {σ} hσ a := by
    have h := hσ (σ⁻¹ a)
    simp only [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
    exact h.symm
structure ExtendedAffineWeylModule (B : Type) [CommRing B] (N : ℕ) where
  M : Type
  [addCommGroup₂ : AddCommGroup M]
  [modA : Module (MvPolynomial (Fin N) B) M]
  s : Equiv.Perm (Fin N) →* AddMonoid.End M
  comm : ∀ σ (P : MvPolynomial (Fin N) B) x, s σ (P • x) = MvPolynomial.rename σ P • s σ x
attribute [instance] ExtendedAffineWeylModule.addCommGroup₂ ExtendedAffineWeylModule.modA
def Ups (V : ExtendedAffineWeylModule B N) (m : ℕ) (x : V.M) : V.M :=
  ∑ q : Equiv.Perm (Fin N) ⧸ BlockPermutationGroup N m, V.s q.out x
def InvariantDecompositionIdentity : Prop := ∀ (B : Type) [CommRing B] (N m : ℕ) (V : ExtendedAffineWeylModule B N) (ι : Type) [Fintype ι]
  (f g : ι → MvPolynomial (Fin N) B),
  (∀ j, ∀ σ ∈ BlockPermutationGroup N m, MvPolynomial.rename σ (f j) = f j ∧ MvPolynomial.rename σ (g j) = g j) →
  (∑ j, MvPolynomial.rename Sum.inl (f j) * MvPolynomial.rename Sum.inr (g j)) = Phi (B := B) (N := N) m →
  ∀ x : V.M, (∀ σ ∈ BlockPermutationGroup N m, V.s σ x = x) →
    ∑ j, f j • Ups V m (g j • x) = MvPolynomial.rename (Sum.elim id id) (Phi (B := B) (N := N) m) • x
def ExistsInvariantDecomposition : Prop := ∀ (B : Type) [CommRing B] (N m : ℕ), ∃ (k : ℕ) (f g : Fin k → MvPolynomial (Fin N) B),
  (∀ j, ∀ σ ∈ BlockPermutationGroup N m, MvPolynomial.rename σ (f j) = f j ∧ MvPolynomial.rename σ (g j) = g j) ∧
  (∑ j, MvPolynomial.rename Sum.inl (f j) * MvPolynomial.rename Sum.inr (g j)) = Phi (B := B) (N := N) m
end F52

def LocalRingIntertwinerVanishing : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (r s : ℕ) (d : Matrix (Fin s) (Fin r) R)
  (a : Matrix (Fin r) (Fin r) R) (a' : Matrix (Fin s) (Fin s) R),
  d * a = a' * d → IsUnit ((a.map (IsLocalRing.residue R)).det) → IsNilpotent (a'.map (IsLocalRing.residue R)) → d = 0

def FiniteGroupActionCharZeroCriterion : Prop := ∀ (L : Type) [Field L] [CharZero L] (Γ : Type) [Group Γ] [Fintype Γ]
  (V A : Type) [AddCommGroup V] [Module L V] [FiniteDimensional L V] [AddCommGroup A] [Module L A] [FiniteDimensional L A]
  (ρV : Representation L Γ V) (ρA : Representation L Γ A) (H : Subalgebra L (Module.End L V))
  (W : Submodule L (TensorProduct L A V)),
  (∀ a : A, (∀ γ, ρA γ a = a) → a = 0) → (∀ γ, ρV γ ∈ H) →
  (∀ γ, ∀ w ∈ W, TensorProduct.map (ρA γ) (ρV γ) w ∈ W) →
  (∀ h ∈ H, ∀ w ∈ W, TensorProduct.map LinearMap.id h w ∈ W) →
  ∃ (k : ℕ) (c : Fin k → L) (γ : Fin k → Γ) (h : Fin k → Module.End L V), (∀ i, h i ∈ H) ∧
    (∑ i, c i • (h i * ρV (γ i)) = 1) ∧
    ∀ w ∈ W, ∑ i, c i • TensorProduct.map (ρA (γ i)) (h i * ρV (γ i)) w = 0
end ArtinGalois.BlockPermutationLemmas
