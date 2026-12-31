import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Action
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RowFunctor
import Gln.GaussianModel.FormsAsCovers.NearClass.InverseImage.ProductValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.NoCommonZero
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology GenericFibreTheory.Rational Finset Robustness.Hodge
open Transport.Frame (rowModuleFunctor points erank_points)
open Robustness.Ranks (koszulHomologyLength₃)

local notation "I" => ℕ × ℕ × ℕ

attribute [local instance] Abelian.hasFiniteBiproducts

variable {α β : Type} [Fintype α] [Fintype β]

theorem map_matrix {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] (T : C ⥤ D) [T.Additive] {U : α → C} {V : β → C} (u : ∀ i j, U i ⟶ V j) :
    (biproduct.matrix fun i j => T.map (u i j)) = (T.mapBiproduct U).inv ≫ T.map (biproduct.matrix u) ≫ (T.mapBiproduct V).hom := by
  refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
  simp only [Functor.mapBiproduct_inv, Functor.mapBiproduct_hom, Category.assoc, biproduct.matrix_π, biproduct.ι_desc]
  erw [biproduct.lift_π, biproduct.ι_desc_assoc]
  simp [← T.map_comp]

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  (𝔸 : Axes 𝒜 r) {R : Type} [Ring R] [BigLength R] (M : GrMod 𝒜 (Spaces R))

def matRank (a b : G) (x : β → α → B) : ℝ := rank (biproduct.matrix fun i j => M.act a b (x j i))

theorem erank_block (a b) (x : β → α → B) : erank (ModuleCat.ofHom (Summit.Model.block ((rowModuleFunctor R 𝒜).obj M) (fun _ => a) (fun _ => b) x)) = .ofReal (matRank M a b x) := by
  let T := (isFinite R).ι ⋙ points R
  have : ModuleCat.ofHom (Summit.Model.block ((rowModuleFunctor R 𝒜).obj M) (fun _ => a) (fun _ => b) x) = (ModuleCat.biproductIsoPi fun _ => T.obj (M.obj a)).inv ≫
      (biproduct.matrix fun i j => T.map (M.act a b (x j i))) ≫ (ModuleCat.biproductIsoPi _).hom := by
    rw [← Category.assoc, ← Iso.comp_inv_eq]
    refine biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.matrix_π, biproduct.desc_eq, Preadditive.comp_sum, ModuleCat.biproductIsoPi_inv_comp_π, reassoc_of% ModuleCat.biproductIsoPi_inv_comp_π]
    ext v : 2; simpa using! Summit.Model.block_apply ((rowModuleFunctor R 𝒜).obj M) (fun _ => a) (fun _ => b) x v j
  rw [this, imageLength_epi_comp, imageLength_comp_mono, map_matrix T, imageLength_epi_comp, imageLength_comp_mono]; exact erank_points _

def deltaRank (p q : ℤ) (a b : G) : ℝ := matRank M a b fun (U : Idx r q) (T : Idx r p) => (Koszul.coef 𝔸.cen U.1 T.1).1

theorem flaw_eq_sum_ranks (c) : koszulHomologyLength₃ 𝔸 M c = ∑ p ∈ range (r + 2), letI b := c + p • 𝔸.h
    Fintype.card (Idx r p) * len (M.obj b) - deltaRank 𝔸 M p (p + 1) b (b + 𝔸.h) - deltaRank 𝔸 M (p - 1) p (b - 𝔸.h) b := by
  have fin := ENNReal.sum_ne_top.1 (koszulHomologyLength_eq_sum_homology 𝔸 M c ▸ ENNReal.ofReal_ne_top)
  rw [← ENNReal.toReal_ofReal Robustness.Ranks.koszulHomologyLength_nonneg₂, koszulHomologyLength_eq_sum_homology, ENNReal.toReal_sum fin]
  refine sum_congr rfl fun p m => ?_
  replace fin := fin p m
  generalize c + p • 𝔸.h = b at *
  let N := (rowModuleFunctor R 𝒜).obj M
  let T := ShortComplex.moduleCatMk (delta 𝔸 N (p - 1) p (b - 𝔸.h) b) (delta 𝔸 N p (p + 1) b (b + 𝔸.h))
    (LinearMap.ext (delta_delta (sub_add_cancel ..) rfl (sub_add_cancel ..) rfl))
  have e := RamanujanBound.imageLength_add_elen_homology T
  rw [Robustness.Hodge.elength_homology,
    show erank T.f = _ from erank_block .., show erank T.g = _ from erank_block ..,
    ← objectLength_congr (Y := T.X₂) (((isFinite R).ι ⋙ points R).mapBiproduct (fun _ : Idx r p => M.obj b) ≪≫ ModuleCat.biproductIsoPi _)] at e
  replace e := congrArg ENNReal.toReal (e.trans (Transport.Frame.length_points_obj _))
  change (_ + homol 𝔸 N p b + _).toReal = _ at e
  simp [ENNReal.toReal_add, fin, N, matRank] at e
  simp only [deltaRank, matRank]; linarith

variable {𝔸} in
theorem coef_eq_map {B' S' : Type} [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G → S'} [GradedRing 𝒜'] {𝔹 : Axes 𝒜' r} (φ : B →+* B') (x : ∀ i, 𝔹.x i = φ (𝔸.x i))
    (U T) : (Koszul.coef 𝔹.cen U T).1 = φ (Koszul.coef 𝔸.cen U T).1 := by
  simp only [Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum]
  exact sum_congr rfl fun i _ => by split <;> simp [x]

end

end FormsAsCovers.Summit.Far.Line
