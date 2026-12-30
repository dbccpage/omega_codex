import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre.Main
import Gln.GaussianModel.Ramanujan.Averaging.Corner.JetElements
import Gln.GaussianModel.Ramanujan.Averaging.Poles.Main
import Gln.GaussianModel.Ramanujan.Lifting.NineLemma

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety Average GrMod Function

noncomputable section

def HasSection {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) (c : A) : Prop :=
  ∃ s : N →ₗ[A] M, ∀ m, f (s m) = c • m

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {B : P.Params} {β : B.generic.CMBound} {C : Type} [SmallCategory C] [Abelian C]
  {M N : P.Sheaf C} {S : Type} [Ring S] (U : C ⥤ ModuleCat.{0} S) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

variable (β) in
structure Onto (v : M ⟶ N) : Prop where
  src : M.OnGeneric B β
  tgt : N.OnGeneric B β
  surjOn : P.SurjOn .univ v.el.hom
  ker : ∃ (L : P.Sheaf C) (u : L ⟶ M), L.OnGeneric B β ∧ ∀ g, Mono (u.app g) ∧ Lift.Exact (u.app g) (v.app g)

theorem Onto.epi {v : M ⟶ N} (h : Onto β v) (n : ℕ) : Epi (v.app (β.g + n • β.h :)) := by
  have good {E : P.Sheaf C} (h : E.OnGeneric B β) : E.el.Good (β.g + n • β.h :) := by
    obtain ⟨N, h, rfl⟩ := h
    exact (B.same N).good.1 (h.regular n)
  obtain ⟨L, u, l, e⟩ := h.ker
  have inj := (mono_iff_mod (FreydMitchellEmbedding C) u).1 ((mono_iff u).2 fun g => (e g).1)
  have ex := (exact_modMap (FreydMitchellEmbedding C) u v).2 fun g => (exact_iff_elements (FreydMitchellEmbedding C) _).1 (e g).2.2
  have short : P.ShortExact u.el.hom v.el.hom := .of_on (.of_injective inj) (.of_exact ex) h.surjOn
  refine (FreydMitchellEmbedding C).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 fun x => ?_)
  obtain ⟨_, m, e⟩ := Mod.Good.surjOn short ((good l).higher 0) (good h.src) (good h.tgt) (N.of_mem _ x)
  obtain ⟨y, rfl⟩ := (M.mem_deg _).1 m
  exact ⟨y, N.of_injective _ _ ((modMap_of ..).symm.trans e)⟩

variable (I : Ideal P.A) [P.Homog I] [G : B.Good I]

theorem exists_model (h : M.OnGeneric B β) : letI Z := B.generic.zeros (I.map B.genericMap.ring)
    ∃ (E F : B.generic.Mod) (f : E ⟶ F) (r : (M.satOn (horizontal B I)).mod U →ₛₗ[B.genericMap.ring] F), Bijective r ∧ B.generic.SaturatedOn Z F ∧
      B.generic.IsoOn Z f.hom ∧ E.Regular β.h β.g ∧ E.Deep B.generic.dim β.h β.g' ∧
      ∀ g, ∀ n ∈ E.deg g, ∃ x, r (modMap U (M.toSatOn _) (M.of U g x)) = f n := by
  have := h.hasSat I
  obtain ⟨N, h, rfl⟩ := h
  have := G.integral
  have := h.hasSat (B.regularAlong I) G.weakLef
  have := h.isRegular
  obtain ⟨e, w⟩ := (isSat ..).exists_iso (h.isSat_res I)
  refine ⟨N.mod U, _, modMap U (N.toSatOn (zeros _ (I.map B.genericMap.ring))), (Corner.incl U B.genericMap _).comp (modMap U e.hom).hom,
    Bijective.comp (g := Corner.incl U B.genericMap _) ⟨Corner.injective_incl U _ _ injective_id, Corner.surjective_incl U _ _ surjective_id⟩
      (Mod.equiv ⟨modMap U e.hom, modMap U e.inv, by rw [← modMap_comp, e.hom_inv_id, modMap_id], by rw [← modMap_comp, e.inv_hom_id, modMap_id]⟩).bijective,
    saturated_mod (N.saturated _) (𝟭 C) U, Poles.isoOn_mod (N.isoNear_toSatOn _) U, regular_mod (𝟭 C) U β.polarises h.regular, deep_mod (𝟭 C) U h.deep,
    fun g n m => ((N.mem_deg U).1 m).imp fun x q => ?_⟩
  have := congr(modMap U $w ((B.res N).of U g x))
  rw [modMap_comp] at this
  exact (congrArg (Corner.incl U B.genericMap _) this).trans ((Corner.incl_map U B.genericMap _ _).trans (congrArg _ ((Corner.incl_of ..).trans q)))

variable (β) in
theorem exists_section {z : P.Point} (hz : z ∈ horizontal B I) : ∃ σ : P.Form, σ.val ∉ z.ideal ∧ ∀ {C : Type} [SmallCategory C] [Abelian C]
    {M N : P.Sheaf C} {v : M ⟶ N}, Onto β v → ∀ {S : Type} [Ring S] (U : C ⥤ ModuleCat.{0} S) [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U], HasSection (modMap U (satMap (horizontal B I) v)).hom σ.val := by
  obtain ⟨y, hy, rfl⟩ := (B.image_zeros I).ge hz
  have := G.integral
  obtain ⟨n, J, _, dis, H⟩ := (Mod.eventually_stable β.polarises (isClosed_zeros _) (B.regularAlong I) β.generated β.g β.g').exists
  obtain ⟨c, mem, out⟩ := exists_form (I := J) (J := y.ideal) (Set.disjoint_right.1 dis hy)
  obtain ⟨σ, out, t, eq⟩ := B.localises y c out
  replace mem : B.genericMap.ring σ.val ∈ J := eq ▸ J.mul_mem_left t mem
  refine ⟨σ, out, fun {C _ _ M N v} h S _ U _ _ _ => ?_⟩
  have := h.tgt.hasSat I
  have := h.epi n
  obtain ⟨-, M', -, r, bij, sat, -⟩ := exists_model U I h.src
  obtain ⟨E, N', f, r', bij', sat', iso, reg, deep, ex⟩ := exists_model U I h.tgt
  obtain ⟨null, -, le⟩ := H E reg deep
  have range : ∀ e ∈ E.deg (β.g + n • β.h), ∃ m, r' ((modMap U (satMap _ v)).hom m) = f e := fun e m => by
    obtain ⟨x, q⟩ := ex _ e m
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (U.map (v.app (β.g + n • β.h :)))).1 inferInstance x
    have := congr(modMap U $(toSatOn_satMap (Z := horizontal B I) v) (M.of U _ x))
    rw [modMap_comp, modMap_comp] at this
    exact ⟨_, (congrArg r' (this.trans (congrArg (modMap U _) (modMap_of ..)))).trans q⟩
  generalize (modMap U (satMap (horizontal B I) v)).hom = w at range
  obtain ⟨i, left, right⟩ := bijective_iff_has_inverse.1 bij
  obtain ⟨w', lin⟩ : ∃ w' : M' →ₗ[B.generic.A] N', ∀ m, w' (r m) = r' (w m) := by
    refine ⟨⟨⟨fun m => r' (w (i m)), bij.2.forall₂.2 fun a b => by rw [← map_add, left, left, left, map_add, map_add]⟩, fun a m => ?_⟩,
      fun m => congrArg (fun m => r' (w m)) (left m)⟩
    obtain ⟨u, s, unit, e⟩ := (family B).exists_fraction isGeneric a
    have : u.val • i (a • m) = s • i m := bij.1 (by rw [map_smulₛₗ, map_smulₛₗ, right, right, smul_smul]; exact congrArg (· • m) e.symm)
    have := congr(r' (w $this))
    rw [w.map_smul, w.map_smul, r'.map_smulₛₗ, r'.map_smulₛₗ] at this
    exact sat'.eq fun y _ => ⟨B.genericMap.form u, unit y, this.trans ((congrArg (· • _) e).trans (mul_smul ..))⟩
  have sub : E.spanDeg {β.g + n • β.h} ≤ w'.range.comap f.hom := Submodule.span_le.2 fun e m =>
    let ⟨m, q⟩ := range e (by simpa using m); ⟨r m, (lin m).trans q⟩
  choose ℓ lifts using fun e : E.spanDeg {β.g + n • β.h} => sub e.2
  obtain ⟨u, hu⟩ := le mem
  let j : E.sub (E.spanDeg {β.g + n • β.h}) ⟶ N' := ⟨f.hom ∘ₗ Submodule.subtype _, fun h => f.map_mem h⟩
  have near : B.generic.IsoOn _ j.hom := iso.comp (isoOn_iff.2 ⟨.of_injective Subtype.val_injective, .of_null (by rwa [Submodule.range_subtype])⟩)
  obtain ⟨s, hs⟩ := sat.exists_extend near (Finsupp.linearCombination _ ℓ ∘ₗ u)
  have key := sat'.hom_ext (fun x m => (near x m).2) (u := w' ∘ₗ s) (v := B.genericMap.ring σ.val • .id) fun e => by
    have : w' ∘ₗ Finsupp.linearCombination _ ℓ = (f.hom ∘ₗ Submodule.subtype _) ∘ₗ Finsupp.linearCombination _ id := by ext; simp [lifts]
    exact (congrArg w' (hs e)).trans ((LinearMap.congr_fun this (u e)).trans ((congrArg j.hom (hu e)).trans (map_smul ..)))
  refine ⟨⟨⟨fun m => i (s (r' m)), fun _ _ => bij.1 (by simp only [map_add, right _])⟩,
    fun _ _ => bij.1 (by simp only [map_smulₛₗ, right _, RingHom.id_apply])⟩, fun m => bij'.1 ?_⟩
  exact (lin _).symm.trans ((congrArg w' (right _)).trans ((LinearMap.congr_fun key _).trans (r'.map_smulₛₗ ..).symm))

end

end ArthurParameters.Tower.Match
