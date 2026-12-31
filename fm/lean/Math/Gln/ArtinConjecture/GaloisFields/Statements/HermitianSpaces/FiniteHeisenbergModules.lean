import Gln.ArtinConjecture.GaloisFields.Statements.HermitianSpaces.TateCohomologyCyclic
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.CyclicTateCohomology
open Finset TensorProduct Module ArtinSoluble.T.Weil
open scoped Classical

structure HeisenbergCentralCharacter (F O : Type) [Field F] [StarRing F] [CommRing O] where
  χ : AddChar F O
  real : ∀ a, star a = a → χ a = 1
  unit : ∃ a, IsUnit (χ a - 1)

section Defs
variable {F O : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing O]
structure FiniteHeisenbergModule (V Ω : Type) [AddCommGroup V] [Module F V] [Herm F V] [AddCommGroup Ω] [Module O Ω] (ψ : HeisenbergCentralCharacter F O) where
  ρ : V → End O Ω
  zero : ρ 0 = 1
  mul : ∀ x y, ρ x * ρ y = ψ.χ (Herm.form x y) • ρ (x + y)
variable (F) in
def qq : ℕ := Nat.card (unitary F) - 1
variable {V V' Ω Ω' : Type} [AddCommGroup V] [Module F V] [Herm F V] [Fintype V] [AddCommGroup V'] [Module F V'] [Herm F V'] [Fintype V']
  [AddCommGroup Ω] [Module O Ω] [AddCommGroup Ω'] [Module O Ω'] {ψ : HeisenbergCentralCharacter F O}
namespace FiniteHeisenbergModule
variable (H : FiniteHeisenbergModule V Ω ψ)
def Std (_H : FiniteHeisenbergModule V Ω ψ) : Prop := Module.Free O Ω ∧ Module.Finite O Ω ∧ finrank O Ω = qq F ^ finrank F V
def Inter (g : Uni F V) (a : End O Ω) : Prop := ∀ x, a * H.ρ x = H.ρ (g.1 x) * a
def lift (g : Uni F V) : End O Ω :=
  Ring.inverse ((-(qq F : O)) ^ (finrank F V + finrank F (LinearMap.ker (g.1.toLinearMap - LinearMap.id)))) • ∑ x, H.ρ (g.1 x) * H.ρ (-x)
def mean (L : Submodule F V) : End O Ω := Ring.inverse (Nat.card L : O) • ∑ x : L, H.ρ x
def fixed (L : Submodule F V) : Submodule O Ω := ⨅ x : L, LinearMap.ker (H.ρ x - 1)
def comap (i : V' →ₗ[F] V) (hi : ∀ x y, Herm.form (i x) (i y) = Herm.form (F := F) x y) : FiniteHeisenbergModule V' Ω ψ :=
  ⟨fun x => H.ρ (i x), by simp [H.zero], fun x y => by rw [H.mul, hi, map_add]⟩
def tensor (H' : FiniteHeisenbergModule V' Ω' ψ) : FiniteHeisenbergModule (V × V') (Ω ⊗[O] Ω') ψ :=
  ⟨fun x => map (H.ρ x.1) (H'.ρ x.2), by simp [H.zero, H'.zero, TensorProduct.map_one], fun x y => by
    rw [← TensorProduct.map_mul, H.mul, H'.mul, form_prod, AddChar.map_add_eq_mul, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, smul_smul]; rfl⟩
end FiniteHeisenbergModule
end Defs

def ForallHeisenbergModules (P : ∀ {F O V Ω : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing O] [AddCommGroup V] [Module F V] [Herm F V]
    [Fintype V] [AddCommGroup Ω] [Module O Ω] {ψ : HeisenbergCentralCharacter F O}, FiniteHeisenbergModule V Ω ψ → Prop) : Prop :=
  ∀ (F O V Ω : Type) [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing O] [IsDomain O] [AddCommGroup V] [Module F V] [Herm F V]
    [Fintype V] [AddCommGroup Ω] [Module O Ω] (ψ : HeisenbergCentralCharacter F O) (H : FiniteHeisenbergModule V Ω ψ), IsUnit (qq F : O) → P H
def AllStd (P : ∀ {F O V Ω : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing O] [AddCommGroup V] [Module F V] [Herm F V]
    [Fintype V] [AddCommGroup Ω] [Module O Ω] {ψ : HeisenbergCentralCharacter F O}, FiniteHeisenbergModule V Ω ψ → Prop) : Prop :=
  ∀ (F O V Ω : Type) [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing O] [IsDomain O] [IsLocalRing O]
    [AddCommGroup V] [Module F V] [Herm F V] [Fintype V] [AddCommGroup Ω] [Module O Ω] (ψ : HeisenbergCentralCharacter F O) (H : FiniteHeisenbergModule V Ω ψ),
    IsUnit (qq F : O) → H.Std → P H

def LiftMul : Prop := ForallHeisenbergModules fun H => H.lift 1 = 1 ∧ (∀ g g', H.lift (g * g') = H.lift g * H.lift g') ∧ ∀ g, H.Inter g (H.lift g)

def LiftRed : Prop := ForallHeisenbergModules fun {F O V Ω} _ _ _ _ _ _ _ _ _ _ _ {ψ} H => ∀ (R : Type) [CommRing R] [Algebra O R],
  (Nat.card (unitary F) : R) = 0 → ∃ (ψ' : Psi F R) (H' : Heis V (R ⊗[O] Ω) ψ'), (∀ a, ψ'.χ a = algebraMap O R (ψ.χ a)) ∧
    (∀ x, H'.ρ x = (H.ρ x).baseChange R) ∧ ∀ g, H'.weil g = (H.lift g).baseChange R

def StdExists : Prop := ∀ (F O V : Type) [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing O] [IsDomain O]
  [AddCommGroup V] [Module F V] [Herm F V] [Fintype V] (ψ : HeisenbergCentralCharacter F O), IsUnit (qq F : O) →
  ∃ (Ω : Type) (_ : AddCommGroup Ω) (_ : Module O Ω) (H : FiniteHeisenbergModule V Ω ψ), H.Std

def StdEnd : Prop := AllStd fun {_ O V Ω} _ _ _ _ _ _ _ _ _ _ _ {ψ} H =>
  LinearIndependent O H.ρ ∧ Submodule.span O (Set.range H.ρ) = ⊤ ∧ (∀ a, H.Inter 1 a → ∃ c : O, a = c • 1) ∧
  ∀ (Ω' : Type) [AddCommGroup Ω'] [Module O Ω'] (H' : FiniteHeisenbergModule V Ω' ψ),
    (∃ (A : Type) (_ : AddCommGroup A) (_ : Module O A) (e : Ω ⊗[O] A ≃ₗ[O] Ω'), ∀ x φ, e ((H.ρ x).rTensor A φ) = H'.ρ x (e φ)) ∧
    (H'.Std → ∃ e : Ω ≃ₗ[O] Ω', ∀ x φ, e (H.ρ x φ) = H'.ρ x (e φ))

def LiftUnique : Prop := AllStd fun {F O V Ω} _ _ _ _ _ _ _ _ _ _ _ {_} H =>
  (∀ p : ℕ, p.Prime → p ≠ 2 → (p : O) ≠ 0 → ¬ IsUnit (p : O) → ∀ w : Representation O (Uni F V) Ω,
    (∀ g, H.Inter g (w g) ∧ ∃ b : End O Ω, w g - H.lift g = (p : O) • b) → ∀ g, w g = H.lift g) ∧
  ∀ (n : ℕ) (ζ : unitary F) (σ : End O Ω), 0 < n → ζ ^ n = 1 → σ ^ n = 1 → H.Inter (scal V ζ) σ →
    (∃ c : O, c ^ n = 1 ∧ σ = c • H.lift (scal V ζ)) ∧ ∀ g a, H.Inter g a → a * σ = σ * a

def RankOneHeisenbergModel : Prop := AllStd fun {F O V Ω} _ _ _ _ _ _ _ _ _ _ _ {_} H => finrank F V = 1 →
  ∃ e : Ω ≃ₗ[O] FunctionsModConstants₂ O (unitary F), ∀ t φ, e (H.lift (scal V t) φ) = LeftTranslationModConstants O (unitary F) t (e φ)

def HeisenbergMeanProjector : Prop := ForallHeisenbergModules fun {F O V Ω} _ _ _ _ _ _ _ _ _ _ _ {_} H => ∀ L : Submodule F V, L ≤ perp L →
  H.mean L * H.mean L = H.mean L ∧ LinearMap.range (H.mean L) = H.fixed L ∧ ∀ ζ : unitary F, ∃ e : End O Ω, e * H.mean L = 0 ∧ H.mean L * e = 0 ∧
    ∑ i ∈ range (orderOf ζ), H.lift (scal V ζ) ^ i * e * H.lift (scal V ζ) ^ (orderOf ζ - i) = 1 - H.mean L

def HeisenbergCanonicalCocycle : Prop := AllStd fun {F O V Ω} _ _ _ _ _ _ _ _ _ _ _ {_} H => ∀ ζ : unitary F,
  (Even (finrank F V) → ∀ L : Submodule F V, MaxIso L → ∃ a, H.fixed L = Submodule.span O {a} ∧ EvenMark (orderOf ζ) (H.lift (scal V ζ)) a) ∧
  (Odd (finrank F V) → ∃ a : unitary F → Ω, (∀ s t, a (s * t) = a s + H.lift (scal V s) (a t)) ∧ OddMark (orderOf ζ) (H.lift (scal V ζ)) (a ζ))

def LiftTate : Prop := ForallHeisenbergModules fun {F _ V _} _ _ _ _ _ _ _ _ _ _ _ {_} H => ∀ (ζ : unitary F) (g : Uni F V),
  (∀ x ∈ Z0 (H.lift (scal V ζ)), H.lift g x - x ∈ B0 (orderOf ζ) (H.lift (scal V ζ))) ∧
  ∀ x ∈ NormKernel (orderOf ζ) (H.lift (scal V ζ)), H.lift g x - x ∈ AugmentationImage (H.lift (scal V ζ))

def M2O : Prop := ForallHeisenbergModules fun {F O V _} _ _ _ _ _ _ _ _ _ _ _ {ψ} H => ∀ (V' Ω' : Type) [AddCommGroup V'] [Module F V'] [Herm F V'] [Fintype V']
  [AddCommGroup Ω'] [Module O Ω'] (H' : FiniteHeisenbergModule V' Ω' ψ), (H.Std → H'.Std → (H.tensor H').Std) ∧
  ∀ (g : Uni F V) (g' : Uni F V'), (H.tensor H').lift (Uni.prod (g, g')) = map (H.lift g) (H'.lift g')

def M3O : Prop := ForallHeisenbergModules fun {F O V _} _ _ _ _ _ _ _ _ _ _ _ {_} H => ∀ (V' : Type) [AddCommGroup V'] [Module F V'] [Herm F V'] [Fintype V']
  (X : Submodule F V) (i : V' →ₗ[F] V) (hi : ∀ x y, Herm.form (i x) (i y) = Herm.form (F := F) x y), X ≤ perp X →
  LinearMap.range i ⊔ X = perp X → (∀ x, ∀ φ ∈ H.fixed X, H.ρ (i x) φ ∈ H.fixed X) ∧
  (IsLocalRing O → H.Std → Module.Free O (H.fixed X) ∧ finrank O (H.fixed X) = qq F ^ finrank F V') ∧
  ∀ (g : Uni F V) (g' : Uni F V'), (∀ x ∈ X, g.1 x ∈ X) → (∀ x, g.1 (i x) - i (g'.1 x) ∈ X) →
    ∀ φ ∈ H.fixed X, H.lift g φ = (H.comap i hi).lift g' φ

def IsotropicFixedVectorsIff : Prop := ForallHeisenbergModules fun {F _ V _} _ _ _ _ _ _ _ _ _ _ _ {_} H => ∀ X : Submodule F V, X ≤ perp X → ∀ φ,
  φ ∈ H.fixed X ↔ ∀ g : Uni F V, (∀ x ∈ X, g.1 x = x) → (∀ y ∈ perp X, g.1 y - y ∈ X) → H.lift g φ = φ

def NondegeneratePlaneFixedVectors : Prop := ForallHeisenbergModules fun {F _ V _} _ _ _ _ _ _ _ _ _ _ _ {_} H => ∀ P : Submodule F V, finrank F P = 2 → Disjoint P (perp P) → ∀ φ,
  (∀ g : Uni F V, (∀ y ∈ perp P, g.1 y = y) → LinearMap.det g.1.toLinearMap = 1 → H.lift g φ = φ) → φ = 0

end ArtinGalois.CyclicTateCohomology
