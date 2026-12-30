import Mathlib
noncomputable section
open CategoryTheory MonoidalCategory
namespace ArtinAllFields.Top
variable {Λ Γ : Type} [CommRing Λ] [Group Γ]

def IsNullHomotopicInDegree {X Y : ChainComplex (ModuleCat.{0} Λ) ℕ} (φ : X ⟶ Y) (k : ℕ) : Prop :=
  ∃ (h : X.X (k - 1) ⟶ Y.X k) (h' : X.X k ⟶ Y.X (k + 1)), φ.f k = X.d k (k - 1) ≫ h + h' ≫ Y.d (k + 1) k

def Null {P P' : Rep.{0} Λ Γ} (φ : P ⟶ P') (k : ℕ) : Prop := IsNullHomotopicInDegree ((groupHomology.chainsFunctor Λ Γ).map φ) k

structure Small [IsLocalRing Λ] (I : Ideal Λ) (P : Rep.{0} Λ Γ) (T : P ⟶ P) (k g : ℕ) : Prop where
  card : ENat.card (groupHomology (P ⊗ Rep.trivial Λ Γ (IsLocalRing.ResidueField Λ)) k) ≤ g
  kills : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], (∀ a ∈ I, ∀ m : M, a • m = 0) →
    (groupHomology.functor Λ Γ k).map (T ▷ Rep.trivial Λ Γ M) = 0

def Distinguished (I : Ideal Λ) (g : ℕ) (f : Polynomial Λ) : Prop := f.natDegree ≤ g ∧ ∀ i, (f - Polynomial.X ^ g).coeff i ∈ I

variable {B S : Type} [CommRing B] [Algebra Λ B] [AddCommGroup S] [Module Λ S] [Module B S] [IsScalarTower Λ B S] {Δ : Type}

variable (S) in
def eqOn (δ e : Δ → B) : Submodule B S := ⨅ x, LinearMap.eqLocus (δ x • LinearMap.id) (e x • LinearMap.id)

theorem mem_eqOn {δ e : Δ → B} {s : S} : s ∈ eqOn S δ e ↔ ∀ x, δ x • s = e x • s := by simp [eqOn]

variable (Λ) in
def eqRep (ρ : Representation B Γ S) (δ e : Δ → B) : Representation Λ Γ (eqOn S δ e) where
  toFun γ := ((ρ γ).restrict fun s hs => mem_eqOn.2 fun x => by rw [← map_smul, mem_eqOn.1 hs, map_smul]).restrictScalars Λ
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

variable (Λ) in
def eqEnd (ρ : Representation B Γ S) (δ e : Δ → B) (b : B) : Rep.of (eqRep Λ ρ δ e) ⟶ Rep.of (eqRep Λ ρ δ e) :=
  Rep.ofHom ⟨b • LinearMap.id, fun γ => by ext; simp [eqRep]⟩

variable (Λ S) in
def Higman [Group Δ] [Fintype Δ] (δ : Δ → B) : Prop := ∃ ψ : S →ₗ[Λ] S, ∀ s, ∑ x, δ x • ψ (δ x⁻¹ • s) = s

structure Symm (W : Type) [Group W] [Fintype W] [Group Δ] [Fintype Δ] (ρ : Representation B Γ S) (δ : Δ →* B)
    (P₀ : Rep.{0} Λ Γ) where
  act : Representation Λ W S
  actB : W → B →ₐ[Λ] B
  act_smul : ∀ w (b : B) s, act w (b • s) = actB w b • act w s
  act_rho : ∀ w γ s, act w (ρ γ s) = ρ γ (act w s)
  flat : Module.Flat Λ S
  free : Higman Λ S δ
  down : Rep.of (eqRep Λ ρ δ 1) ⟶ P₀
  down_surjective : Function.Surjective down.hom
  ker_down : ∀ s : eqOn S δ (1 : Δ → B), down.hom s = 0 →
    (s : S) ∈ Submodule.span Λ {y | ∃ w, ∃ x ∈ eqOn S δ (1 : Δ → B), y = act w x - x}
  up : P₀.V →ₗ[Λ] S
  up_split : ∃ r : S →ₗ[Λ] P₀.V, ∀ x, r (up x) = x
  up_down : ∀ s : eqOn S δ (1 : Δ → B), up (down.hom s) = ∑ w, act w s
end ArtinAllFields.Top
