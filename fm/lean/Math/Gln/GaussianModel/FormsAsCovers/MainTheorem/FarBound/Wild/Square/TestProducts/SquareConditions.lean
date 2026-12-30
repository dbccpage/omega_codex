import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.AtlasRefinement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.NormContinuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.TotalSpaceSymmetry
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Basic

noncomputable section

namespace FormsAsCovers.Summit

namespace Total

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand
open Grand.Limit (IsConvex majorant)
open FormsAsCovers.Cover.Model (Special)
open scoped Grand.Volume NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n}

theorem label_const {d ι} {W : Source d} {H : W.Fibres 𝓖 ι} {g} {f : W.Hom W} (h : H.IsLabel g f.emb) (a) : f.change.j a = a :=
  let ⟨X, _, e⟩ := (H.hom.const _).1 ((Grand.Volume.const_iff W.k).2 ⟨a, rfl⟩)
  OpHom.injective _ ((f.change.const a).symm.trans <| (W.scalars.adjoins.tower a).subst (motive := fun x => f.change.hom x = x) <| (f.change_emb _).trans
    (congrArg _ (Op.graph_inj.1 ((graph_ofFEmb ..).trans (e.subst (motive := fun x => f.emb x = x) (h.base X))))))

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {T : Total 𝓖 𝓗 S}

theorem convex_turn (g : Fin 2 → Special n) ⦃u : Twin T.under → ℝ⦄ (c : IsConvex u) : IsConvex (u ∘ turn g) := by
  obtain ⟨C, z, bound⟩ := bound_turn (T := T) g
  induction (c : Twin.Cone u) with
  | pull i c => exact Twin.Cone.pull i (T.moves.convex (g i) c)
  | add _ _ a b => exact Twin.Cone.add a b
  | smul p _ a => exact Twin.Cone.smul p a
  | sup _ _ a b => exact Twin.Cone.sup a b
  | limit v _ near a =>
    exact Twin.Cone.limit (fun ε p => v _ (div_pos p z) ∘ turn g) (fun _ _ => a ..) fun ε p x =>
      (near ..).trans ((mul_le_mul_of_nonneg_left (bound x).1 (div_pos p z).le).trans_eq (by rw [← mul_assoc, div_mul_cancel₀ _ z.ne']; rfl))

theorem HasSquare.exp_index (h : T.HasSquare) (ψ i) : h.fibres.hom.exp ψ (h.fibres.index i) = 0 := by
  change (∑ j, Pi.single (M := fun j => (Square.kinds 𝓖 𝓗 S 1 j).E) (.at' 0 (Core.lower j)) _) (Square.Index.at' i (some true)) = 0
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne (by revert i j; simp only [Finset.mem_univ, true_imp_iff]; decide) _

end Total

namespace Joint
open Main Fibres Layers _root_.FormsAsCovers.Summit.Boundary

theorem test_eq_product {G : Given} {C : Choices G} {P : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} (s) {k}
    (all : k.map Prod.fst = w.l) (l) (S : Scale X) (i) :
    test w s (raw s k) l S i = Robustness.ExactTestTheory.product d C.classes.V S.H (S.N i) (k.map fun x => (C.classes.far.ζ x.2, place s x.1.1)) l := by
  have {ι : Type} (c : ℝ) (f : ι → Layers.DegreeFunctionEnd S.H) (l : List ι) : (l.map (c • f ·)).prod = c ^ l.length • (l.map f).prod := by simpa using! (List.smul_prod (l.map f) c).symm
  unfold Robustness.ExactTestTheory.product Robustness.ExactTestTheory.lineOp Robustness.ExactTestTheory.factorOp
  rw [this, this, smul_mul_smul_comm, LinearMap.comp_smul, ← pow_add]
  simp only [test, raw, Far.Prime.exact, points, lifts, map_list_prod, List.map_map, List.length_map]
  refine congrArg (fun f : List (Layers.DegreeFunctionEnd S.H) => S.N i ^ (l.length + k.length) • (LinearMap.proj 0 ∘ₗ
    ((l.map fun υ => derive S.H (FormsAsCovers.Tests.Cox.const d 0) (.X υ⁺)).prod * f.prod) : Transport.Test S.H)) (List.map_congr_left fun x m => ?_)
  have : C.classes.V ∘ (fun q => (place s x.1.1 q).1) = placeClassProfile w s :=
    funext fun q => Near.band_eq_of_det_eq C.classes.outer ((w.factors.each x.1 (all ▸ List.mem_map_of_mem m)).2.2.2.1 q) _
  rw [← this]; rfl

end Joint
end FormsAsCovers.Summit
