import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ModelLabels

noncomputable section

namespace FormsAsCovers.Summit.Source.Small

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Set FormsAsCovers.Summit.Diagonal.True
open Grand.Variety hiding Term
open scoped Pointwise

variable {d e : ℕ}

abbrev _root_.FormsAsCovers.Summit.Source.same (W : Source e) : W.Hom W := .ofMaps (σ := .id _) (e := .id _)
  ⟨id, fun _ _ => rfl, fun j => ⟨j, _, _, Cover.Model.maps_id _, fun _ => rfl, fun _ => rfl⟩⟩ Function.injective_id fun A m => ⟨A, m, rfl⟩

def incl {W : Source e} (C : W.Small) {W' : Source d} (f : W.Hom W') : C.Field f →ₒ W.F := emb (C.Field W.same) W.F

theorem change_incl {W : Source e} (C : W.Small) {W' : Source d} (f : W.Hom W') (a) : f.change.hom (C.incl f a) = emb (C.Field f) W'.F a :=
  DFunLike.congr_fun (f := f.change.hom.comp (C.incl f)) (Laurent.Generates.ext C.𝒮.generates fun
    | .inl a => (congrArg _ (C.emb_compatibility W.same a)).trans ((f.change_emb _).trans (.trans (congrArg _ (Op.graph_inj.1 (by simp))) (C.emb_compatibility f a).symm))
    | .inr ψ => (congrArg _ (C.emb_x W.same ψ)).trans ((f.change_x _).trans (C.emb_x f ψ).symm)) a

theorem eventually_pads {P : Type} [FormsAsCovers.Graph.Meets e P] {W : Counted P} (C : W.Small) {W' : Source d} (f : W.Hom W') : ∀ᶠ A in W.models, ∀ Q, IsPolytope Q →
    Tendsto (C.incl f '' (C.chart.map (C.change f)).variety.pad Q ·) late (A.model.systems fun p => Q ((W.val p).comp C.V.subtype.toAddMonoidHom)) := by
  obtain ⟨s, e⟩ := Module.Finite.iff_fg.1 C.chart.finite
  filter_upwards [Counted.eventually_models_pairwise_piece fun _ => C.eventually_base W.same, s.eventually_all.2 fun ψ _ => W.eventually_mem ψ] with A base mem Q q
  obtain ⟨m, pos, mem⟩ := ((eventually_gt_atTop 0).and (s.eventually_all.2 mem)).exists
  replace mem := e.ge.trans (Submodule.span_le.2 mem)
  let j := (Submodule.inclusion mem).toAddMonoidHom
  refine ((Powers.tendsto_monomials (X := (A.piece m).chart.variety.toPads) (D := fun G => Q (G.comp j)) (base 0 m pos (mem ·.2)) (fun i => (C.chart.finite_grid i Q).image j)
    fun _ => forall_mem_image.2 fun _ k G => k.2 (G.comp _)).mono_right (Model.sections_le_systems (X := A.model) (n := m) (q.comp j))).congr fun i => ?_
  rw [Pads.pad, image_mul, image_image, image_image (C.incl f)]
  exact congrArg (fun s : Set W.F => s * _) (image_congr fun ψ _ => ((A.piece m).x _).trans ((congrArg (C.incl f) (C.x ψ)).trans (C.emb_x W.same ψ)).symm)

end FormsAsCovers.Summit.Source.Small
