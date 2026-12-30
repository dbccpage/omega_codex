import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.UnitCongruence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredCompositum

noncomputable section

namespace FormsAsCovers.Summit

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom
open Grand.Variety hiding Term
open FormsAsCovers.Cover.Model (Independent isFree_iff)
open scoped Pointwise Grand.Volume

theorem Diagonal.True.independent_comp {K F G E E' : Type} [OpField K] [OpField F] [OpField G] {j : F →ₒ G} {x : E → G} (h : Independent j x) (φ : K →ₒ F) {f : E' → E}
    (inj : Function.Injective f) : Independent (j.comp φ) (x ∘ f) :=
  fun _ _ _ e y c d => (QuaternionForms.Mx.rk_map (φ := φ.toRingHom) φ.rank_map c).ge.trans (h (inj.comp e) y (c.map φ) d)

namespace Source

variable {d : ℕ} (W : Source d) {t : ℚ}

theorem exists_flow (t : ℚ) : ∃ φ : W.F →ₒ W.F, 0 < t → (∀ a : Op W.Ω, φ (emb _ _ a) = emb _ _ (ofFEmb (W.φ.emb t) a)) ∧ ∀ ψ, φ (W.x ψ) = W.x (t • ψ) :=
  if p : 0 < t then (W.scalars.lift (y := W.x.compAddMonoidHom (t • AddMonoidHom.id W.E)) (fun g _ => W.scalars.scalar g _)
    (independent_comp (isFree_iff.1 W.scalars.adjoins.free) (ofFEmb (W.φ.emb t)) (smul_right_injective W.E p.ne'))).imp fun _ h _ => h else ⟨.id _, (absurd · p)⟩

def flow (t : ℚ) : W.F →ₒ W.F := (W.exists_flow t).choose

variable (p : 0 < t)
include p

theorem flow_emb (a : Op W.Ω) : W.flow t (emb _ _ a) = emb _ _ (ofFEmb (W.φ.emb t) a) := ((W.exists_flow t).choose_spec p).1 a
theorem flow_x (ψ) : W.flow t (W.x ψ) = W.x (t • ψ) := ((W.exists_flow t).choose_spec p).2 ψ

theorem flow_inv (a) : W.flow t⁻¹ (W.flow t a) = a := DFunLike.congr_fun (f := (W.flow t⁻¹).comp (W.flow t)) (g := .id _) (Laurent.Generates.ext W.scalars.generates <| by
  have q := inv_pos.2 p
  rintro (a | ψ) <;> simp only [Sum.elim_inl, Sum.elim_inr, comp_apply, flow_emb, flow_x, p, q, inv_smul_smul₀ p.ne']
  · exact congrArg (emb _ W.F) (Op.graph_inj.1 (by
      rw [Laurent.graph_ofFEmb, Laurent.graph_ofFEmb, ← W.φ.emb_mul (mod_cast q) (mod_cast p), ← Rat.cast_mul, inv_mul_cancel₀ p.ne', Rat.cast_one, W.φ.emb_one]))
  rfl) a

theorem exists_thin_flow {δ : ℝ} (q : 0 < δ) : ∃ η > 0, ∀ s, W.Thin η s → W.Thin δ (Prod.map (t • ·) (ofFEmb (W.φ.emb t)) '' s) := by
  obtain ⟨η, z, h⟩ := W.exists_thin_of_mono q
  refine ⟨η / max (t : ℝ) 1, by positivity, fun s thin => ?_⟩
  have := thin.1.fintype
  rw [image_eq_range]
  refine h _ (fun i => ofFEmb (W.φ.emb t) ∘ W.𝓚.units (.id _) i.1.1) (fun i => ?_) (thin.2.mono fun j k =>
    ((Blur.True.tinySet_flow W.𝓚 (t := t) (mod_cast p) k).mono (mul_div_cancel₀ _ (by positivity)).le).subset
      (range_subset_iff.2 fun i : s => (mem_image ..).2 ⟨_, mem_image_of_mem _ i.2, by simp⟩))
  by_cases e : i.1.1 = 0
  · simpa [Compositum.units, e] using W.monos.one
  rw [show W.𝓚.units (.id _) i.1.1 = W.𝓚.unit i.1.1 by simp [Compositum.units, e], Compositum.unit, W.𝓚.flow_word (mod_cast p)]
  exact W.𝓚.mono_word (ψ := t • i.1.1) W.𝓢 fun j => ⟨_, ((W.𝓕 j).isUnits.agrees_rep (i.1.1 j)).flow (W.𝓕 j).stable p, funext fun _ => by simp [Volume.ofMap_hom]⟩

end Source

namespace Counted

variable {P P' : Type} {d n : ℕ} [FormsAsCovers.Graph.Meets d P] [Limit.Divisors P'] {W : Counted P} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}
  {ι : Type} [Fintype ι] {H : W.Fibres 𝓖 ι} {C : H.base.Small} {A : W.Atlas}

def Atlas.IsStable (A : W.Atlas) : Prop := ∀ m, ∀ t > 0, Tendsto (W.flow t '' (A.piece m).chart.base ·) late ((A.piece (m + 1)).chart.variety.sections 0)

theorem eventually_isStable : ∀ᶠ A in W.models, A.IsStable :=
  (eventually_models_pairwise_piece fun B => eventually_countable_forall.2 fun t : ℚ => W.pieces_narrows (B.countable_auxSet.image (Prod.map (t • ·) (ofFEmb (W.φ.emb t)) '' ·))).mono
    fun A h m t p => (A.piece m).tendsto_base _ (by simp [term, W.flow_x p, W.flow_emb p]) (fun _ i => Submodule.smul_mem _ t (A.mono m.le_succ i))
      (fun _ => W.exists_thin_flow p) (h m _ m.lt_succ_self t)

theorem flow_mem {s : Set W.F} {B : Type} [OpField B] [Consts B W.F] (e : range (emb B W.F) ⊆ field s) {t} (h : ∀ a ∈ s, W.flow t a ∈ range (emb B W.F)) (a) :
    W.flow t (emb B _ a) ∈ range (emb B W.F) := field_le ((isSub_range (emb B W.F).toRingHom).comap (W.flow t).toRingHom) h (e ⟨a, rfl⟩)

def IsGood.flows (Y : A.Places P') (h : IsGood P' H C A) (S : Split H C A) (stable : A.IsStable) : (h.fibred Y S).Flows where
  hom := W.flow
  inv := W.flow_inv
  const {t} p a := ((range_graph_iff W.k.incl (y := ofFEmb (W.φ.emb t) (emb W.K _ a))).1 (by
    rw [W.k.range_incl, Laurent.graph_ofFEmb]; exact W.φ.emb_mem (mod_cast p) (W.k.range_incl.le ((range_graph_iff _).2 ⟨a, rfl⟩)))).imp fun b e =>
      (W.scalars.adjoins.1 b).symm.trans ((congrArg _ e).trans ((W.flow_emb p _).symm.trans (congrArg _ (W.scalars.adjoins.1 a))))
  small {t} p := flow_mem (B := C.Field H.hom) (C.range_le _ (s := W.flow t ⁻¹' range (emb (C.Field H.hom) W.F))
    (fun a => ⟨_, (C.emb_compatibility _ (ofFEmb (H.base.φ.emb t) a)).trans (.trans (congrArg _ (Op.graph_inj.1 (by simp [H.flow (t := t) (mod_cast p)]))) (W.flow_emb p _).symm)⟩)
    fun ψ => ⟨_, (C.emb_x _ (t • ψ)).trans (.trans (congrArg _ (map_rat_smul H.hom.exp t ψ.1)) (W.flow_x p _).symm)⟩) fun _ => id
  base {t} p := flow_mem S.range.le <| by
    rintro _ (⟨a, m, rfl⟩ | ⟨ψ, e : _ = _, rfl⟩)
    · rw [W.flow_emb p]; exact S.wide_mem (by simpa using H.stable (t := t) (mod_cast p) _ m)
    rw [W.flow_x p]; exact S.x_mem (by simp [map_rat_smul, e])
  factor {t} p i s := (W.flow_emb p _).trans <| congrArg (emb _ W.F) <| Op.graph_inj.1 <| by
    simpa [Blur.Thick.flow] using! (H.transfer (fun 𝓕 σ => ∀ X : Lin.Sub _ (Unit ⊕ Unit), σ (𝓕.φ.emb t X) = W.φ.emb t (σ X)) i (fun X => W.𝓚.flow _ (mod_cast p) X) s.graph).symm
  x {t} p m φ := (congrArg _ ((A.piece m).x φ)).trans ((W.flow_x p _).trans ((A.piece m).x (t • φ)).symm)
  maps {t} p m := ⟨m + 1, t • (Submodule.inclusion (A.mono m.le_succ)).toAddMonoidHom, ⟨fun φ => (congrArg _ ((A.piece m).x φ)).trans
    ((W.flow_x p _).trans ((A.piece _).x (t • Submodule.inclusion (A.mono m.le_succ) φ)).symm), stable m t p⟩, fun x φ => (map_rat_smul (Y.val x) t φ.1).trans (Rat.smul_def ..)⟩
  quot m φ := ⟨(Finset.univ : Finset W.J).toList.length, fun V v => by
    obtain ⟨i, k⟩ := (((A.piece m).quot φ.2).eventually_mem (Model.sections_le_systems (X := Y.model) (n := m) (Q := 0) .zero v)).exists
    refine ⟨_, (W.x.val_isUnit _).mul ((W.isUnit_unit ..).map _), k, ?_⟩
    rw [show (Y.model.chart m).x φ = _ from (A.piece m).x φ, ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul, Compositum.unit, Compositum.word]
    induction (Finset.univ : Finset W.J).toList with
    | nil => exact map_one (emb (Op W.Ω) W.F)
    | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, map_mul, List.length_cons, pow_succ']
    refine mul_mem_mul ⟨?_, (((((W.𝓕 j).u _ i).rep.isUnit).map Volume.ofMap).map (W.𝓚.op j)).map _⟩ ih
    obtain ⟨i, rfl⟩ | o := em (j ∈ range H.index)
    · exact .inr (mem_iUnion.2 ⟨i, (H.eq i).symm.subst (motive := fun x : Σ 𝓕 : Factor, SitedFieldEmbedding 𝓕.F W.Ω => ∀ a, emb _ W.F (ofFEmb x.2 a) ∈ range (H.f i)) (⟨·, rfl⟩) _⟩)
    exact .inl (S.wide_mem (H.le (H.lower j o ((range_graph_iff _).2 ⟨_, rfl⟩))))⟩

end Counted
end FormsAsCovers.Summit
