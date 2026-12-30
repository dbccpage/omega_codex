import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.SheetDefs
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Sh
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {B C X : Type} [CommRing B] [CommRing C] [CommRing X] [IsLocalRing C] [IsLocalRing X]
  {δ : Pt O (S.Tor (n + 1)) B} {φ : B →+* X} {𝔰 : Ideal B} [𝔰.IsPrime] {u : B →+* C}

theorem comap_eq_and_near_of_isCpl (h : S.IsSeedPt (𝔰.comap δ)) (c : AdicCompletionLimits.IsLocalisedAdicCompletion ((S.eis O _).map δ) 𝔰.primeCompl u) :
    (maximalIdeal C).comap u = 𝔰 ∧ S.Near (δ.map u) := by
  obtain ⟨_, -, e⟩ := c.isLocalRing (Ideal.map_le_of_le_comap h.eis_le)
  rw [← e] at h
  exact ⟨e, map_pt _ δ u ▸ c.complete, h⟩

theorem over_of_near₂ (h : S.Near (δ.map φ)) (le : (maximalIdeal X).comap φ ≤ 𝔰) : AdicCompletionLimits.Ov ((S.eis O _).map δ) 𝔰.primeCompl φ :=
  ⟨map_pt _ δ φ ▸ h.complete, fun _ ha => not_not.1 fun m => ha (le m)⟩

variable (P : Th.ComplexesTheorems) (hS : S.Large)
include P hS

theorem exists_isSheet_quotient_completion (h : S.IsSeedPt (𝔰.comap δ)) (c : AdicCompletionLimits.IsLocalisedAdicCompletion ((S.eis O _).map δ) 𝔰.primeCompl u) :
    ∃ (X : Type) (_ : CommRing X) (_ : IsLocalRing X) (q : C →+* X), Function.Surjective q ∧ RingHom.ker q = Th.sheet (δ.map u) ∧
      Th.IsSheet δ (q.comp u) ∧ (maximalIdeal X).comap (q.comp u) = 𝔰 := by
  obtain ⟨e, near⟩ := comap_eq_and_near_of_isCpl h c
  have := c.noetherian
  obtain ⟨X, _, _, _, q, _, su, ker⟩ := AdicCompletionLimits.exists_quot (le_maximalIdeal (P.sheet_ne_top hS near))
  have e' : (maximalIdeal X).comap (q.comp u) = 𝔰 := by rw [← Ideal.comap_comap, maximalIdeal_comap, e]
  refine ⟨X, _, ‹_›, q, su, ker, ⟨(P.on_map_iff hS near (near.map_finite (.of_surjective q su))).2 ker.ge, fun R _ _ f on le => ?_⟩, e'⟩
  obtain ⟨g, rfl⟩ := c.lift (over_of_near₂ on.near (le.trans e'.le))
  obtain ⟨g, rfl⟩ := AdicCompletionLimits.exists_factor su (ker.le.trans ((P.on_map_iff hS near (g := g) on.near).1 on))
  exact ⟨g, rfl, fun g' hg => (RingHom.cancel_right su).1
    (c.ext (g := g.comp q) (g' := g'.comp q) (over_of_near₂ on.near (le.trans e'.le)).complete hg.symm).symm⟩

theorem exists_surjective_ker_eq_sheet (h : Th.IsSheet δ φ) (c : AdicCompletionLimits.IsLocalisedAdicCompletion ((S.eis O _).map δ) ((maximalIdeal X).comap φ).primeCompl u) :
    ∃ g : C →+* X, g.comp u = φ ∧ Function.Surjective g ∧ RingHom.ker g = Th.sheet (δ.map u) := by
  obtain ⟨Y, _, _, q, su, ker, h', e⟩ := exists_isSheet_quotient_completion P hS (𝔰 := (maximalIdeal X).comap φ) h.on.near.seed c
  obtain ⟨f, hf, -⟩ := h.lift Y _ h'.on e.le
  obtain ⟨g, hg, -⟩ := h'.lift X _ h.on e.ge
  have a : g.comp f = .id _ := (h.lift X _ h.on le_rfl).unique (by rw [RingHom.comp_assoc, hf, hg]) rfl
  have b : f.comp g = .id _ := (h'.lift Y _ h'.on le_rfl).unique (by rw [RingHom.comp_assoc, hg, hf]) rfl
  exact ⟨g.comp q, hg, Function.Surjective.comp (g := g) (fun x => ⟨f x, RingHom.congr_fun a x⟩) su,
    (RingHom.ker_comp_of_injective q (Function.LeftInverse.injective (g := f) (RingHom.congr_fun b))).trans ker⟩

variable [IsNoetherianRing B]

theorem exists_sheet (h : S.IsSeedPt (𝔰.comap δ)) :
    ∃ (X : Type) (_ : CommRing X) (_ : IsLocalRing X) (φ : B →+* X), Th.IsSheet δ φ ∧ (maximalIdeal X).comap φ = 𝔰 := by
  obtain ⟨C, _, u, c⟩ := AdicCompletionLimits.exists_isLocalisedAdicCompletion ((S.eis O _).map δ) 𝔰.primeCompl
  obtain ⟨_, -⟩ := c.isLocalRing (Ideal.map_le_of_le_comap h.eis_le)
  obtain ⟨X, _, _, q, -, -, k⟩ := exists_isSheet_quotient_completion P hS h c
  exact ⟨X, _, _, _, k⟩

theorem sheet_dense (h : Th.IsSheet δ φ) : IsNoetherianRing X ∧
    ∀ f (k : ℕ), ∃ s ∉ (maximalIdeal X).comap φ, ∃ r, φ s * f - φ r ∈ (S.eis O _).map (δ.map φ) ^ k := by
  obtain ⟨C, _, u, c⟩ := AdicCompletionLimits.exists_isLocalisedAdicCompletion ((S.eis O _).map δ) ((maximalIdeal X).comap φ).primeCompl
  obtain ⟨_, -⟩ := c.isLocalRing (Ideal.map_le_of_le_comap h.on.near.seed.eis_le)
  obtain ⟨g, rfl, su, -⟩ := exists_surjective_ker_eq_sheet P hS h c
  have := c.noetherian
  refine ⟨isNoetherianRing_of_surjective _ _ g su, su.forall.2 fun f k => ?_⟩
  obtain ⟨s, hs, r, e⟩ := c.dense f k
  have := AdicCompletionLimits.map_mem_pow g e
  rw [map_sub, map_mul, ← map_pt] at this
  exact ⟨s, hs, r, this⟩

theorem sheet_chart [FFinite p B] (flat : δ.Flat) (etale : PEtale p δ) (h : Th.IsSheet δ φ) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (f : B →+* R) (g : R →+* X), S.IsChart (δ.map f) ∧ f.Flat ∧ FFinite p R ∧
      g.comp f = φ ∧ Function.Surjective g ∧ RingHom.ker g = Th.sheet (δ.map f) := by
  obtain ⟨C, _, _, u, a⟩ := exists_along p (𝔰 := (maximalIdeal X).comap φ) (Ideal.map_le_of_le_comap (f := δ) h.on.near.seed.eis_le)
  have c : AdicCompletionLimits.IsLocalisedAdicCompletion ((S.eis O _).map δ) ((maximalIdeal X).comap φ).primeCompl u :=
    ⟨⟨a.complete, fun _ hb => not_not.1 fun m => hb (a.comap.le m)⟩, a.noetherian, a.flat, a.dense, fun o => (a.lift _ _ o.1 o.2).exists⟩
  obtain ⟨g, k⟩ := exists_surjective_ker_eq_sheet P hS h c
  exact ⟨C, _, ‹_›, u, g, ⟨(comap_eq_and_near_of_isCpl (𝔰 := (maximalIdeal X).comap φ) h.on.near.seed c).2, a.noetherian, flat.comp a.flat, a.etale.comp etale, a.isFFinite⟩,
    a.flat, a.isFFinite, k⟩

end ArtinAllFields.EisensteinContinuation₃.Sh
