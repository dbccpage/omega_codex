import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.GroupRingModelExistence
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.GroupRingModelRank
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

theorem grp_min {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A] {p : ℕ} [Fact p.Prime] (hp : IsNilpotent (p : A))
    {P : Type} [Group P] [Finite P] (pg : IsPGroup p P) (Y Q : ArtinAllFields.OperatorCalculus.Cx A) (act : P → (Y ⟶ Y))
    (act_one : act 1 = 𝟙 Y) (act_mul : ∀ q q', act (q * q') = act q ≫ act q')
    (free : ∀ m, ∃ (ι : Type) (bas : Module.Basis (ι × P) A (Y.X m)), ∀ j q, bas (j, q) = ((act q).f m).hom (bas (j, 1)))
    (bd : ∃ b : ℤ, ∀ m > b, Subsingleton (Y.X m))
    (π : Y ⟶ Q) (surj : ∀ m, Function.Surjective (π.f m).hom)
    (ker : ∀ m, LinearMap.ker (π.f m).hom = (maximalIdeal A • ⊤ : Submodule A (Y.X m)) ⊔
      Submodule.span A (⋃ q : P, Set.range fun v : Y.X m => ((act q).f m).hom v - v))
    (g : ℤ → ℕ) (fib : ∀ m, Module.length A (Q.homology m) ≤ g m) :
    GrpRank Y act g :=
  grp_min_rank hp pg Y act act_one act_mul free Q π surj ker g fib (grp_min_model hp pg Y act act_one act_mul free bd)

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
