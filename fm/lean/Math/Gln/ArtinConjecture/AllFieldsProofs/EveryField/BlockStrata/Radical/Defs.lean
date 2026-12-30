import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Shapiro
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

abbrev Psi (X : Side p K) (𝒮 : Submodule R (GA K N → V)) (A₁ A : Set (Pos K)) (k : ℕ) :
    Sys R (rad (EndAndLeviPositions.stp N K k)) (SubspaceFlagVertex K N) (GA K N → V) :=
  restrictToSubgroup (flatB X 𝒮 A₁ A k) (rad (EndAndLeviPositions.stp N K k))

def Phi (X : Side p K) (𝒮 : Submodule R (GA K N → V)) (A₁ A : Set (Pos K)) (k : ℕ) (𝔣 : Set (CoordSubspace K N))
    (Z₀ : Set (GA K N)) (j : ℕ) : Sys R (rad (EndAndLeviPositions.stp N K k)) (SubspaceFlagVertex K N) (GA K N → V) :=
  { Psi X 𝒮 A₁ A k with
    sub := fun s => if ∀ E ∈ 𝔣, Shares s E then 𝒮 ⊓ vanish R V Z₀ else ⊥
    null := fun s => if ∀ E ∈ 𝔣, Shares s E then vanish R V (ArtinAllFields.Cx.FlagStrata.al X (insert k (Set.Iio j)) A {E | Shares s E}) else ⊥ }

abbrev phiMap (X : Side p K) (𝒮 : Submodule R (GA K N → V)) (A₁ A : Set (Pos K)) (k : ℕ) (𝔣 : Set (CoordSubspace K N))
    (Z₀ : Set (GA K N)) (j : ℕ) (z : par (EndAndLeviPositions.stp N K k)) : (Phi X 𝒮 A₁ A k 𝔣 Z₀ j).Ch →ₗ[R] (Phi X 𝒮 A₁ A k 𝔣 Z₀ j).Ch :=
  (Phi X 𝒮 A₁ A k 𝔣 Z₀ j).map (Phi X 𝒮 A₁ A k 𝔣 Z₀ j) ((flatB X 𝒮 A₁ A k).act z) ((flatB X 𝒮 A₁ A k).ρ z)

def allowSet (X : Side p K) (A : Set (Pos K)) (E : CoordSubspace K N) : Set (GA K N) := {a | X.Allows A E a}

def fixAll (F : CoordSubspace K N) : Subgroup (GeneralLinearOver K N) where
  carrier := {γ | ∀ E : CoordSubspace K N, E ≤ F ∨ F ≤ E → CoordSubspace.move γ E = E}
  mul_mem' := by
    intro a b ha hb E hE
    have e : CoordSubspace.move (a * b) E = CoordSubspace.move a (CoordSubspace.move b E) := by
      show Submodule.map _ E = Submodule.map _ (Submodule.map _ E)
      rw [← Submodule.map_comp, Units.val_mul, Matrix.mulVecLin_mul]
    rw [e, hb E hE, ha E hE]
  one_mem' := by intro E _; simp [CoordSubspace.move]
  inv_mem' := by
    intro a ha E hE
    have h := ha E hE
    calc CoordSubspace.move a⁻¹ E = CoordSubspace.move a⁻¹ (CoordSubspace.move a E) := by rw [h]
      _ = E := by simpa using StratumShapiroLemma.move_inv a⁻¹ E

structure Adm (X : Side p K) (S : Set (Pl K)) (B : Blk N M K) (A₁ : Set (Pos K)) (k : ℕ) (𝔣 : Set (CoordSubspace K N))
    (Z₀ : Set (GA K N)) : Prop where
  mem : EndAndLeviPositions.stp N K k ∈ 𝔣
  cmp : ∀ E ∈ 𝔣, E ≤ EndAndLeviPositions.stp N K k ∨ EndAndLeviPositions.stp N K k ≤ E
  cl : IsClosed Z₀
  le : allowSet X A₁ (EndAndLeviPositions.stp N K k) ⊆ Z₀
  right : ∀ a ∈ Z₀, ∀ h ∈ StratumShapiroLemma.stab p S B, a * h ∈ Z₀
  left : ∀ γ ∈ fixAll (EndAndLeviPositions.stp N K k), ∀ a ∈ Z₀, (X.emb γ)⁻¹ * a ∈ Z₀

end ArtinAllFieldsProofs.StrataBlockAnnihilation
