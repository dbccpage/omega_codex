import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.GroupRingMinimalModel.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

theorem grp_min_model {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A] {p : ℕ} [Fact p.Prime] (hp : IsNilpotent (p : A))
    {P : Type} [Group P] [Finite P] (pg : IsPGroup p P) (Y : ArtinAllFields.OperatorCalculus.Cx A) (act : P → (Y ⟶ Y))
    (act_one : act 1 = 𝟙 Y) (act_mul : ∀ q q', act (q * q') = act q ≫ act q')
    (free : ∀ m, ∃ (ι : Type) (bas : Module.Basis (ι × P) A (Y.X m)), ∀ j q, bas (j, q) = ((act q).f m).hom (bas (j, 1)))
    (bd : ∃ b : ℤ, ∀ m > b, Subsingleton (Y.X m)) :
    ∃ (G : ArtinAllFields.OperatorCalculus.Cx A) (actG : P → (G ⟶ G)) (φ : Y ⟶ G) (ψ : G ⟶ Y) (h₁ : Homotopy (φ ≫ ψ) (𝟙 Y)) (h₂ : Homotopy (ψ ≫ φ) (𝟙 G)),
      actG 1 = 𝟙 G ∧ (∀ q q', actG (q * q') = actG q ≫ actG q') ∧
      (∀ m, ∃ (ι : Type) (bas : Module.Basis (ι × P) A (G.X m)), ∀ j q, bas (j, q) = ((actG q).f m).hom (bas (j, 1))) ∧
      (∀ q, act q ≫ φ = φ ≫ actG q) ∧ (∀ q, actG q ≫ ψ = ψ ≫ act q) ∧
      (∀ q i j, (act q).f i ≫ h₁.hom i j = h₁.hom i j ≫ (act q).f j) ∧
      (∀ q i j, (actG q).f i ≫ h₂.hom i j = h₂.hom i j ≫ (actG q).f j) ∧
      ∀ m (x : G.X m), (G.d m (m + 1)).hom x ∈ (maximalIdeal A • ⊤ : Submodule A (G.X (m + 1))) ⊔
        Submodule.span A (⋃ q : P, Set.range fun v : G.X (m + 1) => ((actG q).f (m + 1)).hom v - v) :=
  ArtinAllFieldsProofs.GroupRingMinimalModel.main hp pg Y act act_one act_mul free

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
