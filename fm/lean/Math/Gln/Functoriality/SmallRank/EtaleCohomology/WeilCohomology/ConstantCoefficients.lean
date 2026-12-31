import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
section general
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
abbrev ConstantSheafCohomology (X : SmallScheme₂) (M : ModuleCat.{0} Λ) (i : ℕ) : Type := Ext (one Λ X) ((cst Λ X).obj M) i
def ConstantSheafCohomology.map (X : SmallScheme₂) {M N : ModuleCat.{0} Λ} (a : M ⟶ N) (i : ℕ) : ConstantSheafCohomology X M i →ₗ[Λ] ConstantSheafCohomology X N i :=
  (Ext.mk₀ ((cst Λ X).map a)).postcompOfLinear Λ _ (add_zero i)
def ConstantSheafCohomology.pull (f : X ⟶ Y) (M : ModuleCat.{0} Λ) (i : ℕ) : ConstantSheafCohomology Y M i →ₗ[Λ] ConstantSheafCohomology X M i :=
  (Ext.mk₀ ((constantSheafPullbackIso Λ f).hom.app M)).postcompOfLinear Λ _ (add_zero i) ∘ₗ
    (Ext.mk₀ ((constantSheafPullbackIso Λ f).inv.app (ModuleCat.of Λ Λ))).precompOfLinear Λ _ (zero_add i) ∘ₗ
      (pb Λ f).mapExtLinearMap Λ _ _ i
def IsTrSh (c : X ⟶ Y) (M : ModuleCat.{0} Λ) (τ : (push Λ c).obj ((cst Λ X).obj M) ⟶ (cst Λ Y).obj M) : Prop :=
  ∀ (y : GPt Y) (ι : Type) [Fintype ι] (a : ι → (Sp y.Ω ⟶ X)) (h : ∀ j, a j ≫ c = y.x),
    (∀ x : Sp y.Ω ⟶ X, x ≫ c = y.x → ∃! j, a j = x) →
    (pb Λ y.x).map τ ≫ (constantSheafPullbackIso Λ y.x).hom.app M = ∑ j, (pbComp Λ (a j) c y.x (h j)).inv.app _ ≫
      (pb Λ (a j)).map ((etalePullbackPushAdj Λ c).counit.app _) ≫ (constantSheafPullbackIso Λ (a j)).hom.app M
def trSh (c : X ⟶ Y) (M : ModuleCat.{0} Λ) : (push Λ c).obj ((cst Λ X).obj M) ⟶ (cst Λ Y).obj M :=
  if h : ∃ τ, IsTrSh c M τ then h.choose else 0
def unitOne (c : X ⟶ Y) : one Λ Y ⟶ (push Λ c).obj (one Λ X) :=
  (etalePullbackPushAdj Λ c).homEquiv _ _ ((constantSheafPullbackIso Λ c).hom.app _)
instance (c : X ⟶ Y) : PreservesFiniteLimits (push Λ c) := PreservesLimitsOfSize.preservesFiniteLimits _
def ConstantSheafCohomology.tr (c : X ⟶ Y) (M : ModuleCat.{0} Λ) (i : ℕ) : ConstantSheafCohomology X M i →ₗ[Λ] ConstantSheafCohomology Y M i :=
  if _h : PreservesFiniteColimits (push Λ c) then
    (Ext.mk₀ (trSh c M)).postcompOfLinear Λ _ (add_zero i) ∘ₗ
      (Ext.mk₀ (unitOne c)).precompOfLinear Λ _ (zero_add i) ∘ₗ (push Λ c).mapExtLinearMap Λ _ _ i
  else 0
end general
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂} {M N P : ModuleCat.{0} Λ}
instance : (cst Λ X).Additive := inferInstanceAs (constantSheaf _ _).Additive
instance : (cst Λ X).Linear Λ where
  map_smul {P Q} a r := ((cstAdj Λ X).homEquiv _ _).injective (by
    simp only [Adjunction.homEquiv_unit]
    have h1 := (cstAdj Λ X).unit.naturality (r • a)
    have h2 := (cstAdj Λ X).unit.naturality a
    simp only [Functor.comp_map, Functor.id_map] at h1 h2
    rw [← h1, Linear.smul_comp, h2,
      show (Γ' Λ X).map (r • (cst Λ X).map a) = r • (Γ' Λ X).map ((cst Λ X).map a) from rfl,
      Linear.comp_smul])
instance const_preservesColimits : PreservesColimitsOfSize.{0,0} (cst Λ X) := (cstAdj Λ X).leftAdjoint_preservesColimits
instance : PreservesFiniteColimits (cst Λ X) := PreservesColimitsOfSize.preservesFiniteColimits _
instance : PreservesFiniteLimits (cst Λ X) := by
  have : PreservesFiniteLimits (Functor.const (X.Etale)ᵒᵖ : ModuleCat.{0} Λ ⥤ _) :=
    preservesFiniteLimits_of_evaluation _ fun d =>
      preservesFiniteLimits_of_natIso (Functor.constCompEvaluationObj _ d).symm
  exact comp_preservesFiniteLimits (Functor.const (X.Etale)ᵒᵖ) (presheafToSheaf _ _)
theorem ConstantSheafCohomology.map_id (i : ℕ) : ConstantSheafCohomology.map X (𝟙 M) i = LinearMap.id := by
  ext x; simp [ConstantSheafCohomology.map, Ext.comp_mk₀_id]
theorem ConstantSheafCohomology.map_comp (a : M ⟶ N) (b : N ⟶ P) (i : ℕ) : ConstantSheafCohomology.map X (a ≫ b) i = ConstantSheafCohomology.map X b i ∘ₗ ConstantSheafCohomology.map X a i := by
  ext x; simp [ConstantSheafCohomology.map, ← Ext.mk₀_comp_mk₀]
theorem ConstantSheafCohomology.map_smul' (r : Λ) (a : M ⟶ N) (i : ℕ) : ConstantSheafCohomology.map X (r • a) i = r • ConstantSheafCohomology.map X a i := by
  ext x; simp [ConstantSheafCohomology.map, Ext.mk₀_smul]
end EtaleCohomologyTheory
end
end
