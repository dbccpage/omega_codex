import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.BaseSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ChartInclusion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.Flow
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.BaseEnlargement

noncomputable section

namespace FormsAsCovers.Summit

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers Diagonal.True OpHom
open Grand.Variety hiding Term
open scoped Pointwise Grand.Volume

namespace Counted

variable {P P₀ P' ι : Type} {d n : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets 1 P₀] [Limit.Divisors P'] {W : Counted P} {W₀ : Counted P₀} {L : Lin} [World L] [Arith L]
  [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι]

theorem Atlas.IsStable.dilates {A : W.Atlas} (stable : A.IsStable) {t : ℚ} (p : 0 < t) : A.model.Scales A.model (W.flow t) id t where
  pos := mod_cast p
  const a := ((range_graph_iff W.k.incl (y := ofFEmb (W.φ.emb t) (emb W.K _ a))).1 (by
    rw [W.k.range_incl, Laurent.graph_ofFEmb]; exact W.φ.emb_mem (mod_cast p) (W.k.range_incl.le ((range_graph_iff _).2 ⟨a, rfl⟩)))).imp fun b e =>
      (W.scalars.adjoins.1 b).symm.trans ((congrArg _ e).trans ((W.flow_emb p _).symm.trans (congrArg _ (W.scalars.adjoins.1 a))))
  weak := ⟨1, by simp⟩
  maps m := ⟨m + 1, t • (Submodule.inclusion (A.mono m.le_succ)).toAddMonoidHom, ⟨fun φ => (congrArg _ ((A.piece m).x φ)).trans
    ((W.flow_x p _).trans ((A.piece _).x (t • Submodule.inclusion (A.mono m.le_succ) φ)).symm), stable m t p⟩, fun x φ => (map_rat_smul (W.val x) t φ.1).trans (Rat.smul_def ..)⟩

theorem eventually_flow_over_base (H : W.Fibres 𝓖 ι) (σ : W₀.Hom W.toSource) (same : (⟨W₀.toSource, σ⟩ : Σ B : Source 2, B.Hom W.toSource) = ⟨H.base, H.hom⟩) (C : H.base.Small) :
    ∀ᶠ A₀ in W₀.models, ∀ {A : W.Atlas} {Y : A.Places P'} (good : IsGood P' H C A) (S) {B} (Φ : Fibred.Flows B) {pull} (f : A₀.model.Hom Y.model pull),
      B = good.fibred Y S → Φ.hom = W.flow → f.change.hom = σ.change.hom → (∀ ψ, (Y.val · (σ.exp ψ)) = pull (W₀.val · ψ)) → Φ.Footing f := by
  obtain ⟨two, base, σ, gen, lead, index, factor, eq, lower, wide, le, flow, rest⟩ := H
  cases same
  have stage : ∀ᶠ A in W₀.models, ∃ m, (∀ ψ : C.V, ψ.1 ∈ (A.piece m).V) ∧
      Tendsto (emb (C.Field W₀.same) W₀.F '' (C.chart.map (C.change W₀.same)).base ·) late ((A.piece m).chart.variety.sections 0) := by
    obtain ⟨s, e⟩ := Module.Finite.iff_fg.1 C.chart.finite
    filter_upwards [s.eventually_all.2 fun φ _ => W₀.eventually_mem φ, eventually_models_pairwise_piece fun _ => C.eventually_base W₀.same] with A mem base
    obtain ⟨m, mem, pos⟩ := ((s.eventually_all.2 mem).and (eventually_gt_atTop 0)).exists
    have all (ψ : C.V) := e.ge.trans (Submodule.span_le.2 mem) ψ.2
    exact ⟨m, all, base 0 m pos all⟩
  filter_upwards [stage, eventually_isStable]
  rintro A₀ ⟨m, mem, narrow⟩ stable A Y good S _ Φ pull f rfl flows hom val
  let exp : C.V →+ (A₀.piece m).V := C.V.subtype.toAddMonoidHom.codRestrict _ mem
  have cube := Lower.isPolytope_cube (good.fibred Y S).box
  refine ⟨fun k φ V v => ?_, ⟨_, A₀.model.isConvex (n := m) (cube.comp exp), fun p => ?_⟩, ⟨emb (C.Field W₀.same) W₀.F, m, exp, ?_, ?_, ?_⟩, fun {t} p => ⟨_, stable.dilates p, ?_⟩⟩
  · obtain ⟨i, h⟩ := (((A₀.piece k).quot φ.2).eventually_mem (Model.sections_le_systems (X := A₀.model) (n := k) (Q := 0) .zero v)).exists
    refine ⟨((W₀.x.val_isUnit _).mul ((W₀.isUnit_unit ..).map _)).unit, h, ?_⟩
    rw [hom, IsUnit.unit_spec, show (A₀.model.chart k).x φ = _ from (A₀.piece k).x φ, ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]
    exact mem_of_eq_of_mem (σ.change_emb _) (S.wide_mem (le ((range_graph_iff _).2 ⟨_, rfl⟩)))
  · change ∑ i, max (Y.val p (σ.exp _)) 0 ≤ _
    obtain ⟨q, e⟩ | e := f.isPull.apply p <;> simp [fun ψ => congrFun (val ψ) p, e, Lower.cube, Toric.seg, show ∀ ψ, (exp ψ).1 = ψ.1 from fun _ => rfl]
  · exact hom ▸ C.change_incl σ
  · exact σ.onto.forall.2 fun a => ⟨_, (C.tower W₀.same _).symm.trans (congrArg _ ((C.const W₀.same a).trans (C.const σ a).symm))⟩
  · exact ⟨fun φ => (congrArg (emb (C.Field W₀.same) W₀.F) (C.x φ)).trans ((C.emb_x W₀.same φ).trans ((A₀.piece m).x (exp φ)).symm), narrow⟩
  · rw [flows, hom]
    refine DFunLike.congr_fun (f := (W.flow t).comp σ.change.hom) (g := σ.change.hom.comp (W₀.flow t)) (Laurent.Generates.ext W₀.scalars.generates ?_)
    rintro (a | ψ) <;> simp only [Sum.elim_inl, Sum.elim_inr, comp_apply, Source.flow_emb _ p, Source.flow_x _ p, σ.change_emb, σ.change_x, map_rat_smul]
    exact congrArg _ (Op.graph_inj.1 (by simp [flow (t := t) (mod_cast p)]))

end Counted

end FormsAsCovers.Summit
