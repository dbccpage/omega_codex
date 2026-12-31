import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.MinimalComplexRank.FibreBound
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

theorem grp_min_rank {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A] {p : ℕ} [Fact p.Prime] (hp : IsNilpotent (p : A))
    {P : Type} [Group P] [Finite P] (pg : IsPGroup p P) (Y : ArtinAllFields.OperatorCalculus.Cx A) (act : P → (Y ⟶ Y))
    (act_one : act 1 = 𝟙 Y) (act_mul : ∀ q q', act (q * q') = act q ≫ act q')
    (free : ∀ m, ∃ (ι : Type) (bas : Module.Basis (ι × P) A (Y.X m)), ∀ j q, bas (j, q) = ((act q).f m).hom (bas (j, 1)))
    (Q : ArtinAllFields.OperatorCalculus.Cx A) (π : Y ⟶ Q) (surj : ∀ m, Function.Surjective (π.f m).hom)
    (ker : ∀ m, LinearMap.ker (π.f m).hom = (maximalIdeal A • ⊤ : Submodule A (Y.X m)) ⊔
      Submodule.span A (⋃ q : P, Set.range fun v : Y.X m => ((act q).f m).hom v - v))
    (g : ℤ → ℕ) (fib : ∀ m, Module.length A (Q.homology m) ≤ g m)
    (model : ∃ (G : ArtinAllFields.OperatorCalculus.Cx A) (actG : P → (G ⟶ G)) (φ : Y ⟶ G) (ψ : G ⟶ Y) (h₁ : Homotopy (φ ≫ ψ) (𝟙 Y)) (h₂ : Homotopy (ψ ≫ φ) (𝟙 G)),
      actG 1 = 𝟙 G ∧ (∀ q q', actG (q * q') = actG q ≫ actG q') ∧
      (∀ m, ∃ (ι : Type) (bas : Module.Basis (ι × P) A (G.X m)), ∀ j q, bas (j, q) = ((actG q).f m).hom (bas (j, 1))) ∧
      (∀ q, act q ≫ φ = φ ≫ actG q) ∧ (∀ q, actG q ≫ ψ = ψ ≫ act q) ∧
      (∀ q i j, (act q).f i ≫ h₁.hom i j = h₁.hom i j ≫ (act q).f j) ∧
      (∀ q i j, (actG q).f i ≫ h₂.hom i j = h₂.hom i j ≫ (actG q).f j) ∧
      ∀ m (x : G.X m), (G.d m (m + 1)).hom x ∈ (maximalIdeal A • ⊤ : Submodule A (G.X (m + 1))) ⊔
        Submodule.span A (⋃ q : P, Set.range fun v : G.X (m + 1) => ((actG q).f (m + 1)).hom v - v)) :
    GrpRank Y act g := by
  obtain ⟨G, actG, φ, ψ, h₁, h₂, -, actG_mul, freeG, hφ, hψ, hh₁, hh₂, hmin⟩ := model
  intro m
  obtain ⟨ι, bas, hb⟩ := freeG m
  obtain ⟨e⟩ := ArtinAllFieldsProofs.MinimalComplexRank.exists_embedding actG actG_mul bas hb
    ((ArtinAllFieldsProofs.MinimalComplexRank.length_quot_le_homology act actG φ ψ hφ hψ h₂ hh₂ hmin π surj ker m).trans (fib m))
  obtain ⟨s₀, t₀, hs₀, ht₀, hst⟩ := ArtinAllFieldsProofs.MinimalComplexRank.exists_through actG actG_mul bas hb e
  refine ⟨-h₁.hom m (m - 1), -h₁.hom (m + 1) m, φ.f m ≫ s₀, t₀ ≫ ψ.f m, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, ?_⟩
  · rw [Preadditive.comp_neg, Preadditive.neg_comp, hh₁]
  · rw [Preadditive.comp_neg, Preadditive.neg_comp, hh₁]
  · rw [← Category.assoc, ← HomologicalComplex.comp_f, hφ, HomologicalComplex.comp_f, Category.assoc, hs₀, Category.assoc]
  · rw [← Category.assoc, ht₀, Category.assoc, ← HomologicalComplex.comp_f, hψ, HomologicalComplex.comp_f, Category.assoc]
  · have hc := h₁.comm m
    rw [dNext_eq h₁.hom (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl),
      prevD_eq h₁.hom (show (ComplexShape.up ℤ).Rel (m - 1) m by simp)] at hc
    have e : (φ.f m ≫ s₀) ≫ t₀ ≫ ψ.f m = (φ ≫ ψ).f m := by
      rw [Category.assoc, reassoc_of% hst, HomologicalComplex.comp_f]
    rw [e, hc, Preadditive.neg_comp, Preadditive.comp_neg, HomologicalComplex.id_f]
    abel

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
