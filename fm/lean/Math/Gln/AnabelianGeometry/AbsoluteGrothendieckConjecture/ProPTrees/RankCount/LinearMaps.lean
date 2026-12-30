import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RankCount.Gluing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RankCount.SurfaceGroupObstruction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RankCount.LinearAlgebra

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism MulAction Module
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def homIntersectionForm {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) :
    locallyConstantHomsZMod p F →ₗ[ZMod p] locallyConstantHomsZMod p F →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p) (fun l l' => intersectionFormModP p a b (l : F → ZMod p) l')
    (fun l1 l2 l' => by
      simp only [intersectionFormModP, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (fun s l l' => by
      simp only [intersectionFormModP, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (fun l l1 l2 => by
      simp only [intersectionFormModP, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (fun s l l' => by
      simp only [intersectionFormModP, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)

theorem om_apply_eq_intersectionFormModP {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) (l l' : locallyConstantHomsZMod p F) :
    homIntersectionForm p a b l l' = intersectionFormModP p a b (l : F → ZMod p) l' := rfl

open Classical in
def subgroupZeroExtension (G : Subgroup F) (χ : ↥G → ZMod p) (x : F) : ZMod p :=
  if hx : x ∈ G then χ ⟨x, hx⟩ else 0

theorem xt0_mem (G : Subgroup F) (χ : ↥G → ZMod p) (x : F) (hx : x ∈ G) :
    subgroupZeroExtension p G χ x = χ ⟨x, hx⟩ := dif_pos hx

theorem xt0_not (G : Subgroup F) (χ : ↥G → ZMod p) (x : F) (hx : x ∉ G) :
    subgroupZeroExtension p G χ x = 0 := dif_neg hx

def homZeroExtensionLinear (G : Subgroup F) : locallyConstantHomsZMod p G →ₗ[ZMod p] (F → ZMod p) where
  toFun χ := subgroupZeroExtension p G (χ : ↥G → ZMod p)
  map_add' χ χ' := by
    funext x
    by_cases hx : x ∈ G
    · simp only [Pi.add_apply, xt0_mem p G _ x hx, Submodule.coe_add]
    · simp only [Pi.add_apply, xt0_not p G _ x hx, add_zero]
  map_smul' s χ := by
    funext x
    by_cases hx : x ∈ G
    · simp only [Pi.smul_apply, xt0_mem p G _ x hx, Submodule.coe_smul, RingHom.id_apply]
    · simp only [Pi.smul_apply, xt0_not p G _ x hx, smul_zero, RingHom.id_apply]

theorem extendHom_apply_of_mem (G : Subgroup F) (χ : locallyConstantHomsZMod p G) (x : F) (hx : x ∈ G) :
    homZeroExtensionLinear p G χ x = (χ : ↥G → ZMod p) ⟨x, hx⟩ := xt0_mem p G _ x hx

theorem extendHom_homP (G : Subgroup F) (χ : locallyConstantHomsZMod p G) : isLocallyConstantHomZMod p G (homZeroExtensionLinear p G χ) := by
  have e : (fun x : ↥G => homZeroExtensionLinear p G χ x) = (χ : ↥G → ZMod p) := funext fun x => extendHom_apply_of_mem p G χ x x.2
  refine ⟨by rw [e]; exact χ.2.1, fun x hx y hy => ?_⟩
  rw [extendHom_apply_of_mem p G χ _ (G.mul_mem hx hy), extendHom_apply_of_mem p G χ _ hx, extendHom_apply_of_mem p G χ _ hy]
  exact χ.2.2 ⟨x, hx⟩ ⟨y, hy⟩

def homOfHomOnSubgroup (G : Subgroup F) (h : F → ZMod p) (hh : isLocallyConstantHomZMod p G h) : locallyConstantHomsZMod p G :=
  ⟨fun x => h x, hh.1, fun x y => hh.2 x x.2 y y.2⟩

def homRestrictLinear (G : Subgroup F) : locallyConstantHomsZMod p F →ₗ[ZMod p] locallyConstantHomsZMod p G where
  toFun l := ⟨fun x => (l : F → ZMod p) x, l.2.1.comp_continuous continuous_subtype_val,
    fun x y => l.2.2 x y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem modPHom_apply_inv_conj (l : locallyConstantHomsZMod p F) (x z : F) :
    (l : F → ZMod p) (x⁻¹ * z * x) = (l : F → ZMod p) z := by
  rw [contHomZMod_map_mul, contHomZMod_map_mul, contHomZMod_map_inv]
  ring

theorem X_rank {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) (hS : SurfSys p ⊤ g a b) :
    finrank (ZMod p) (locallyConstantHomsZMod p F) = 2 * g := by
  have hbij : Function.Bijective (homEvalSurfaceGenerators p F g a b) := by
    refine ⟨surfaceHom_generatorValues_injective p F g a b hS, fun ab => ?_⟩
    obtain ⟨l, hl, ha, hb⟩ := exists_hom_modP_values_of_surfSys p hS ab.1 ab.2
    exact ⟨⟨l, hl⟩, Prod.ext (funext ha) (funext hb)⟩
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hbij)]
  simp [Module.finrank_prod, two_mul]
end

section
variable {k R : ℕ}

def flagJumps : (Fin k × Bool → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) where
  toFun v s := v (s, true) - v (s, false)
  map_add' v w := by funext s; simp; ring
  map_smul' m v := by funext s; simp; ring

def flagDuplicate : (Fin k → ZMod p) →ₗ[ZMod p] (Fin k × Bool → ZMod p) where
  toFun w f := w f.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flagDuplicate_inj : Function.Injective (flagDuplicate p (k := k)) := by
  intro w w' h
  funext s
  exact congrFun h (s, true)

def vertexRelations (ωs : Fin k × Bool → Fin R) (ε : Fin k × Bool → ZMod p) :
    (Fin k × Bool → ZMod p) →ₗ[ZMod p] (Fin R → ZMod p) where
  toFun v ω := ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), ε f * v f
  map_add' v w := by funext ω; simp [mul_add, Finset.sum_add_distrib]
  map_smul' m v := by funext ω; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring

def quotientGraphCoboundary (ωs : Fin k × Bool → Fin R) : (Fin R → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) where
  toFun φ s := φ (ωs (s, true)) - φ (ωs (s, false))
  map_add' v w := by funext s; simp; ring
  map_smul' m v := by funext s; simp; ring
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)

def evalAtEdgeGenerators : locallyConstantHomsZMod p F →ₗ[ZMod p] (Fin k → ZMod p) where
  toFun l s := (l : F → ZMod p) (c s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flagElement (xs : Fin k × Bool → F) (f : Fin k × Bool) : F := (xs f)⁻¹ * c f.1 * xs f

variable {V : Type} [TopologicalSpace V] [MulAction F V] {R : ℕ} (r : Fin R → V)
  (ωs : Fin k × Bool → Fin R) (xs : Fin k × Bool → F)

def flagValues : (∀ ω : Fin R, locallyConstantHomsZMod p (stabilizer F (r ω))) →ₗ[ZMod p] (Fin k × Bool → ZMod p) where
  toFun h f := homZeroExtensionLinear p _ (h (ωs f)) (flagElement c xs f)
  map_add' h h' := by funext f; simp [map_add]
  map_smul' s h := by funext f; simp [map_smul]

def restrictToVertexGroups : locallyConstantHomsZMod p F →ₗ[ZMod p] (∀ ω : Fin R, locallyConstantHomsZMod p (stabilizer F (r ω))) :=
  LinearMap.pi fun ω => homRestrictLinear p (stabilizer F (r ω))

theorem restrictToVertexGroups_apply (l : locallyConstantHomsZMod p F) (ω : Fin R) (x : stabilizer F (r ω)) :
    ((restrictToVertexGroups p r l ω : locallyConstantHomsZMod p (stabilizer F (r ω))) : stabilizer F (r ω) → ZMod p) x =
      (l : F → ZMod p) x := rfl
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
