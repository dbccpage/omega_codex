import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.TameFrames
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.MonomialPencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ChartInclusion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.UpperBound

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent Grand Grand.Limit Filter FormsAsCovers.Graph FormsAsCovers.Period NumberField Model.Over
open Grand.Variety hiding Term
open GaussianFoundations (Lin World)

local notation "I" => ℕ × ℕ × ℕ

theorem mem_of_maps {P E : Type} [Divisors P] [AddCommGroup E] [Module ℚ E] {d e n} {X : Model P d} {Y : X.Over} {A : Chart Y.K Y.F E e} {f Q} {a : I → Y.F}
    (h : A.Maps ((X.chart n).map Y.change) id f) (q : IsPolytope Q) (t : Tendsto (fun i => ({a i} : Set Y.F)) tripleUltrafilter (A.variety.sections Q)) :
    .mk tripleUltrafilter a ∈ sec Y fun p => Q ((X.val n p).comp f) := by
  have c := X.isConvex (q.comp f)
  refine (mk_mem_sec c).2 (nearby_of_fractions c fun U u V v ε p => ?_)
  filter_upwards [t.eventually (Summit.Free.eventually_pads (X := A.variety.toPads) (Z := (Y.variety n).toPads) (i := .id Y.F) A.axioms
    (fun D => ⟨_, h.tendsto_pad D, fun _ => (Set.image_id _).symm⟩) (eventually_nearby (q.comp f) v) (eventually_nearby (Q := 0) .zero u) p)] with i k
  obtain ⟨N, x, N₀, y, b, i, _, j, ⟨σ, rfl⟩, l⟩ := k _ rfl
  have up {N : Set Y.F} {b} (m : b ∈ Submodule.span Y.Kᵐᵒᵖ (OpHom.id Y.F '' N)) : Y.embed b ∈ Submodule.span Y.Cᵐᵒᵖ (Y.embed '' N) :=
    Submodule.span_induction (by rintro _ ⟨x, m, rfl⟩; exact Submodule.subset_span ⟨x, m, rfl⟩) (by simp) (fun _ _ _ _ a b => map_add Y.embed .. ▸ add_mem a b)
      (fun c x _ m => show Y.embed (x * emb _ _ c.unop) ∈ _ by rw [map_mul, embed_emb]; exact Submodule.smul_mem _ (MulOpposite.op _) m) m
  refine ⟨_, y _ (up j), _, x _ (up i), Y.embed σ⁻¹.1, by simpa only [← map_mul, σ.mul_inv, map_one, sub_self, norm_zero] using p.le, .inl ?_⟩
  rw [← map_mul, ← map_sub, Y.embed.rank_map]
  exact le_of_eq_of_le (by rw [sub_mul, σ.mul_inv_cancel_right]) ((rank_mul_le_left _ σ⁻¹.1).trans l)

section
variable {P : Type} {d e : ℕ} [Meets e P] {W : Counted P} {W' : Source d} (f : W.Hom W')

abbrev inside (A : W.Atlas) : A.model.Over := ⟨W'.K, W'.F, f.change⟩

theorem eventually_receives (C : W.Small) : ∀ᶠ A in W.models, ∀ B : Degrees (UltraPower W'.K tripleUltrafilter) (UltraPower (C.Field f) tripleUltrafilter),
    (∀ c, ∃ Q, IsPolytope Q ∧ ∀ s ∈ B.sec c, ∃ p : I → C.Field f, Tendsto (fun q => ({p q} : Set _)) tripleUltrafilter ((C.chart.map (C.change f)).variety.sections Q) ∧ .mk tripleUltrafilter p = s) →
      Receives (inside f A) B (UltraPower.map tripleUltrafilter (emb (C.Field f) W'.F)) := by
  obtain ⟨s, e⟩ := Module.Finite.iff_fg.1 C.chart.finite
  filter_upwards [Counted.eventually_models_pairwise_piece fun _ => C.eventually_base W.same, s.eventually_all.2 fun ψ _ => W.eventually_mem ψ] with A base mem B h c
  obtain ⟨m, pos, mem⟩ := ((eventually_gt_atTop 0).and (s.eventually_all.2 mem)).exists
  replace mem := e.ge.trans (Submodule.span_le.2 mem)
  let j := (Submodule.inclusion mem).toAddMonoidHom
  let up : Change W'.K (C.Field f) W'.K W'.F := .ofOnto (.id _) (emb _ _) (C.tower f) Function.surjective_id
  have maps : ((C.chart.map (C.change f)).map up).Maps ((A.piece m).chart.map f.change) id j := by
    refine ⟨fun ψ => ?_, ?_⟩
    · have e : (A.piece m).chart.x (j ψ) = C.incl f (C.chart.x ψ) := ((A.piece m).x _).trans ((congrArg (C.incl f) (C.x ψ)).trans (C.emb_x W.same ψ)).symm
      exact ((congrArg f.change.hom e).trans (C.change_incl f _)).symm
    refine ((((A.piece m).chart.change f.change).tendsto_sections 0).comp (base 0 m pos (mem ·.2))).congr fun i => ?_
    exact (Set.image_image ..).trans ((Set.image_congr fun a _ => C.change_incl f a).trans (Set.image_id _).symm)
  obtain ⟨Q, q, h⟩ := h c
  have ⟨t, ne, eq⟩ := q
  refine ⟨∑ φ ∈ t, (A.model.val m · (j φ))⁺, sum_mem fun φ _ => AddSubmonoid.subset_closure ⟨_, ⟨_, isMonomial (inside f A) m (j φ)⟩, rfl⟩, fun s i => ?_⟩
  obtain ⟨p, lim, rfl⟩ := h s i
  rw [UltraPower.map_mk]
  refine sec_mono (fun p => ?_) (mem_of_maps (Y := inside f A) (n := m) maps q (((((C.chart.map (C.change f)).change up).tendsto_sections Q).comp lim).congr fun _ => Set.image_singleton))
  rw [eq, Finset.sum_apply]
  exact Finset.sup'_le _ _ fun φ i => (le_posPart _).trans (Finset.single_le_sum (f := fun φ => (A.model.val m p (j φ))⁺) (fun _ _ => posPart_nonneg _) i)

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n}
  [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (T : Total 𝓖 𝓗 S) (full : T.IsFull)

def chained : T.counted.Base 1 := T.tameBase full

abbrev chain (p : (chained T full).Place) : Chain (Graph.base n) := (T.place p.1).1.det

theorem val_lowExp (p φ) : (chained T full).counted.val p (T.lowExp full φ 0) = (chain T full p).val φ := (T.val_lowExp full p.1 φ 0).trans (by simp)

theorem isChains : IsChains (chain T full) where
  fixed _ := T.places.dets.fixed _
  unit f := let ⟨_, _, _, exp⟩ := Build.exists_exponent (HasField.pos (Graph.base n)).ne' 0; let ⟨φ, _, e⟩ := exp f; ⟨_, funext fun p => (val_lowExp T full p φ).trans (e _).symm⟩
  bound := T.bound_tameBase full

end FormsAsCovers.Summit.Far.Wild.Base
