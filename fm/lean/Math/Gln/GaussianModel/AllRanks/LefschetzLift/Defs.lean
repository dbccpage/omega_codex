import Gln.GaussianModel.AllRanks.Families.Defs
import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength

namespace Grand
open CategoryTheory RamanujanBound Chow

variable {U : Type} [AddCommGroup U] (𝒜 : ToricAlg U) (R : Type) [Ring R] [BigLength R]

structure ToricAlg.Sheaf where
  M : Type
  [group : AddCommGroup M]
  [module : Module R M]
  act : 𝒜.A →+* Module.End R M
  sec : (Val U → ℝ) → Submodule R M
  act_mem {P Q : Val U → ℝ} {a : 𝒜.A} {x : M} : IsPolytope P → IsPolytope Q → a ∈ 𝒜.sec P → x ∈ sec Q → act a x ∈ sec (P + Q)
  exact : ExactFrom sec 0
  chi : Chow U →ₗ[ℝ] ℝ
  finite {P : Val U → ℝ} : IsPolytope P → moduleLength R (sec P) ≠ ⊤
  len_sec {P : Val U → ℝ} : IsPolytope P → (moduleLength R (sec P)).toReal = chi (ch P)

namespace ToricAlg.Sheaf
attribute [instance] group module
variable {𝒜 R}

def maps (E F : 𝒜.Sheaf R) : AddSubgroup (E.M →ₗ[R] F.M) where
  carrier := {f | (∀ a x, f (E.act a x) = F.act a (f x)) ∧ ∀ ⦃P⦄, IsPolytope P → ∀ x ∈ E.sec P, f x ∈ F.sec P}
  zero_mem' := by simp
  add_mem' f g := ⟨by simp [f.1, g.1], fun _ p x m => add_mem (f.2 p x m) (g.2 p x m)⟩
  neg_mem' f := ⟨by simp [f.1], fun _ p x m => neg_mem (f.2 p x m)⟩

instance instCategory : Category.{0} (𝒜.Sheaf R) where
  Hom E F := maps E F
  id _ := ⟨.id, fun _ _ => rfl, fun _ _ _ m => m⟩
  comp f g := ⟨g.1 ∘ₗ f.1, by simp [f.2.1, g.2.1], fun _ p x m => g.2.2 p _ (f.2.2 p x m)⟩

instance instPreadditive : Preadditive (𝒜.Sheaf R) where
  homGroup E F := inferInstanceAs (AddCommGroup (maps E F))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add ..)
  comp_add _ _ _ _ _ _ := rfl

abbrev lin {E F : 𝒜.Sheaf R} (f : E ⟶ F) : E.M →ₗ[R] F.M := Subtype.val f

structure Short {E F H : 𝒜.Sheaf R} (f : E ⟶ F) (g : F ⟶ H) : Prop where
  zero : f ≫ g = 0
  inj {P} : IsPolytope P → ∀ x ∈ E.sec P, lin f x = 0 → x = 0
  mid {P} : IsPolytope P → ∀ y ∈ F.sec P, lin g y = 0 → ∃ x ∈ E.sec P, lin f x = y
  onto {P} : IsPolytope P → ∀ z ∈ H.sec P, ∃ y ∈ F.sec P, lin g y = z

end ToricAlg.Sheaf

namespace Lift
open ToricAlg.Sheaf

def Realised (z : Chow U) (B : Val U → ℝ) : Prop :=
  ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (I : Type) (E : I → 𝒜.Sheaf R),
    ∃ (C : LenCat ℚ) (Φ : InducedCategory _ E ⥤ C) (_ : Φ.Additive), (∀ i, len (Φ.obj i) = (E i).chi z) ∧
      (∀ {i j : InducedCategory _ E} (f : i ⟶ j), (∀ x ∈ (E i).sec B, lin f.hom x = 0 → x = 0) → Mono (Φ.map f)) ∧
      ∀ S : ShortComplex (InducedCategory _ E), Short S.f.hom S.g.hom → (S.map Φ).ShortExact

def Liftable {ι : Type} [Fintype ι] (τ : ι → U) (ξ : Chow U) : Prop :=
  ∃ (H : Val U → ℝ) (b : ℕ) (p : Polynomial ℝ), IsPolytope H ∧ 0 < p.eval 1 ∧ ∀ Λ : ℕ, 0 < Λ →
    let h : Val U → ℝ := H + Λ • fun G => ∑ j, max (G (τ j)) 0
    Realised 𝒜 (p.aeval (ch h) + (Λ : ℝ) ^ Fintype.card ι • ξ) (b • h)

end Lift
end Grand
