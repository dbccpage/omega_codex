import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.VertexExtensionStatement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable (F : Type) [Group F] [TopologicalSpace F]

def locallyConstantHomsZMod : Submodule (ZMod p) (F → ZMod p) where
  carrier := {χ | IsLocallyConstant χ ∧ ∀ x y, χ (x * y) = χ x + χ y}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.add hg, fun x y => ?_⟩
    simp only [Pi.add_apply, hf', hg']; ring
  zero_mem' := ⟨IsLocallyConstant.const 0, fun x y => by simp⟩
  smul_mem' := by
    rintro s f ⟨hf, hf'⟩
    refine ⟨hf.comp (fun z => s • z), fun x y => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf']; ring

def homEvalSurfaceGenerators (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) :
    locallyConstantHomsZMod p F →ₗ[ZMod p] (Fin g → ZMod p) × (Fin g → ZMod p) where
  toFun χ := (fun j => (χ : F → ZMod p) (a j), fun j => (χ : F → ZMod p) (b j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surfaceHom_eq_zero_of_generators [IsTopologicalGroup F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F))
    (hS : SurfSys p ⊤ g a b) (χ : F → ZMod p) (hχ : χ ∈ locallyConstantHomsZMod p F)
    (ha : ∀ j, χ (a j) = 0) (hb : ∀ j, χ (b j) = 0) : ∀ x, χ x = 0 := by
  obtain ⟨hlc, hadd⟩ := hχ
  obtain ⟨-, -, hU⟩ := hS
  have hp : IsPGroup p (Multiplicative (ZMod p)) := by
    apply IsPGroup.of_card (n := 1)
    rw [pow_one]
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
  obtain ⟨t0, -, huniq⟩ := hU (Multiplicative (ZMod p)) hp (fun _ => 1) (fun _ => 1) (by simp)
  let T : (⊤ : Subgroup F) →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (χ x)
      map_one' := by
        have h := hadd 1 1
        simp only [mul_one] at h
        have h0 : χ 1 = 0 := by
          have : χ 1 + χ 1 - χ 1 = χ 1 - χ 1 := by rw [← h]
          simpa using this
        show Multiplicative.ofAdd (χ 1) = 1
        rw [h0]; rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (χ (x * y)) = Multiplicative.ofAdd (χ x) * Multiplicative.ofAdd (χ y)
        rw [hadd]; rfl }
  have hT : IsLocallyConstant (T : (⊤ : Subgroup F) → Multiplicative (ZMod p)) :=
    ((hlc.comp_continuous continuous_subtype_val).comp Multiplicative.ofAdd)
  have h1 := huniq T ⟨hT, fun i => by
    show Multiplicative.ofAdd (χ (a i)) = 1
    rw [ha]; rfl, fun i => by
    show Multiplicative.ofAdd (χ (b i)) = 1
    rw [hb]; rfl⟩
  have h2 := huniq 1 ⟨IsLocallyConstant.const 1, fun i => rfl, fun i => rfl⟩
  intro x
  have := congrArg (fun f : (⊤ : Subgroup F) →* Multiplicative (ZMod p) =>
    Multiplicative.toAdd (f ⟨x, trivial⟩)) (h1.trans h2.symm)
  simpa [T] using this

theorem surfaceHom_generatorValues_injective [IsTopologicalGroup F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F))
    (hS : SurfSys p ⊤ g a b) : Function.Injective (homEvalSurfaceGenerators p F g a b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro χ hχ
  have h1 : ∀ j, (χ : F → ZMod p) (a j) = 0 := fun j => congrFun (congrArg Prod.fst hχ) j
  have h2 : ∀ j, (χ : F → ZMod p) (b j) = 0 := fun j => congrFun (congrArg Prod.snd hχ) j
  ext x
  exact surfaceHom_eq_zero_of_generators p F g a b hS χ χ.2 h1 h2 x

theorem finiteDimensional_surfaceHoms [IsTopologicalGroup F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F))
    (hS : SurfSys p ⊤ g a b) : FiniteDimensional (ZMod p) (locallyConstantHomsZMod p F) :=
  Module.Finite.of_injective _ (surfaceHom_generatorValues_injective p F g a b hS)

theorem finrank_surfaceHoms_le_two_mul_genus [IsTopologicalGroup F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F))
    (hS : SurfSys p ⊤ g a b) : Module.finrank (ZMod p) (locallyConstantHomsZMod p F) ≤ 2 * g := by
  have := LinearMap.finrank_le_finrank_of_injective (surfaceHom_generatorValues_injective p F g a b hS)
  simpa [Module.finrank_prod, Module.finrank_fin_fun, two_mul] using this
end
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
