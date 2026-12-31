import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Word
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}
variable {D 𝒪} {y : Datum (n + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) A} {𝒯 : Set (D.Ops (n + 1) S R × C)} {𝔭 𝔯 : Ideal C} {L : Type} [Field L]

theorem Leads.interior (l : Leads 𝔯 n δ 𝔭) : contributingFamilies δ 𝔭 = ∅ := by
  cases n with
  | zero => exact Set.eq_empty_of_forall_notMem fun I ⟨⟨r, k⟩, _⟩ => by grind
  | succ n => exact l.1

theorem AtSeed.on_init {y : Datum (n + 1 + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1 + 1)) A} (h : AtSeed C x y δ) (on : 𝒪.Th.sheet (δ.map (algebraMap A C)) ≤ 𝔭)
    (edge : faceFam S _ (n + 1) false ∈ contributingFamilies δ 𝔭) : 𝒪.Th.sheet ((δ.pull (S.trunc _)).map (algebraMap A C)) ≤ 𝔭 := fun c m => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun B _ _ _ q _ le => by
  have P := 𝒪.real.partI
  have nr := AdicCompletionLimits.near_map h.near q
  have e : ⇑(S.torusElementOfFamily (faceFam S (n + 1 + 1) (n + 1) false)) = S.emb (Fin.last _) := by
    funext a i
    change S.part _ a = (Pi.mulSingle (Fin.last _) a : S.Tor _) i
    induction i using Fin.lastCases <;> simp [faceFam, Fin.is_le, not_lt.2]
  refine (P.on_map_iff h.large h.near.trunc nr.trunc).1 ((P.atLevel h.large n).eis _ ((P.on_map_iff h.large h.near nr).2 (on.trans le)) fun a k => le (edge.2 ?_)).1 m
  rwa [Fld.Lev.famIdeal, e]

variable {B : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] [Algebra A B] {k : B →+* C} (e : algebraMap A C = k.comp (algebraMap A B))
include e

theorem Leads.comap (l : Leads 𝔯 n δ 𝔭) : Leads (𝔯.comap k) n δ (𝔭.comap k) := by
  induction n generalizing 𝔭 with
  | zero => exact Ideal.comap_mono l
  | succ n ih =>
    obtain ⟨int, 𝔦, le, q, i0, edge, l⟩ := l
    have f (𝔮 : Ideal C) : contributingFamilies δ (𝔮.comap k) = contributingFamilies δ 𝔮 := by simp only [contributingFamilies, Ideal.under, e]; rfl
    exact ⟨(f _).trans int, 𝔦.comap k, Ideal.comap_mono le, inferInstance, by simpa using i0, (f _).trans edge, ih l⟩

variable [IsLocalHom k] (h : AtSeed C x y δ)
include h

theorem AtSeed.comap : AtSeed B x y δ := by
  have u : (maximalIdeal B).under A = (maximalIdeal C).under A := by ext; simp [e]
  have c : (δ.map (algebraMap A B)).centre = (δ.map (algebraMap A C)).centre := congrArg (Ideal.comap δ) u
  have f (𝔰 : Ideal A) [𝔰.IsPrime] (u : 𝔰 = (maximalIdeal C).under A) : ((algebraMap A (Localization.AtPrime 𝔰)).comp (Ideal.Quotient.lift _ δ h.tf)).Flat := by
    subst u; exact h.flat
  have ch (𝔰 : Ideal (S.𝔸 (OO W) (n + 1))) [𝔰.IsPrime] (u : 𝔰 = (δ.map (algebraMap A C)).centre) : S.IsChain (S.ratios 𝔰) := by subst u; exact h.chain
  exact { h with seed := c ▸ h.seed, chain := ch _ c, disc := .of_map k _ (by simpa only [e, RingHom.comp_apply] using h.disc), flat := f _ u }

theorem AtSeed.sheet_comap : 𝒪.Th.sheet (δ.map (algebraMap A B)) ≤ (𝒪.Th.sheet (δ.map (algebraMap A C))).comap k ∧ ∀ v ∉ S.primes, ∀ i,
    k ((𝒪.Th.hecke (δ.map (algebraMap A B)) v).coeff i) - (𝒪.Th.hecke (δ.map (algebraMap A C)) v).coeff i ∈ 𝒪.Th.sheet (δ.map (algebraMap A C)) := by
  have P := 𝒪.real.partI.atLevel h.large n
  have nb := (h.comap e).near
  have nr := h.near
  rw [e] at nr ⊢
  refine ⟨Ideal.le_comap_of_map_le (P.sheet_map _ k nb nr).ge, fun v m i => AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun _ _ _ _ q _ le => ?_⟩
  have on := (𝒪.real.partI.on_map_iff h.large nr (AdicCompletionLimits.near_map nr q)).2 le
  have m := mt S.mem_primes.2 m
  simpa [sub_eq_zero] using congrArg (·.coeff i) ((P.hecke_map _ (q.comp k) nb on _ m).symm.trans (P.hecke_map _ q nr on _ m))

end ArtinAllFields.EF.MC.MainConjecturePropagation
