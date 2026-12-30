import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.AllFields.Complexes.Statement
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.AdicCompletionLimits
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O B R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing B] [CommRing R] [CommRing R']

theorem over_iff {𝔰 : Ideal (S.𝔸 O N)} [𝔰.IsPrime] {x : Pt O (S.Tor N) R} : S.Over 𝔰 x ↔ Ov (S.eis O N) 𝔰.primeCompl x :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem ideal_map {O Γ : Type} [CommRing O] [CommGroup Γ] [TopologicalSpace Γ] (x : Pt O Γ R) (g : R →+* R') (I : Ideal (Iwasawa O Γ)) :
    I.map (x.map g) = (I.map x).map g := (Ideal.map_map x g).symm

variable [IsLocalRing B] {u : Pt O (S.Tor N) B} {x : Pt O (S.Tor N) R}

theorem over_of_near (h : S.Near u) {𝔰} (le : u.centre ≤ 𝔰) : S.Over 𝔰 u := ⟨h.complete, fun _ ha => not_not.1 fun hu => ha (le hu)⟩

structure IsUniv (u : Pt O (S.Tor N) B) : Prop where
  seed : S.IsSeedPt u.centre
  isAdicCompletion : IsLocalisedAdicCompletion (S.eis O N) u.centre.primeCompl u

theorem exists_univ {𝔰 : Ideal (S.𝔸 O N)} (h : S.IsSeedPt 𝔰) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsNoetherianRing B) (u : Pt O (S.Tor N) B), IsUniv u ∧ u.centre = 𝔰 := by
  have := h.prime
  obtain ⟨B, _, u, c⟩ := exists_isLocalisedAdicCompletion (S.eis O N) 𝔰.primeCompl
  obtain ⟨l, -, rfl⟩ := c.isLocalRing h.eis_le
  exact ⟨B, _, l, c.noetherian, u, ⟨h, c⟩, rfl⟩

namespace IsUniv
variable (h : IsUniv u)
include h
theorem near : S.Near u := ⟨h.isAdicCompletion.complete, h.seed⟩
theorem lift (hx : S.Over u.centre x) : ∃ g : B →+* R, x = u.map g := h.isAdicCompletion.lift (over_iff.1 hx)
variable [IsLocalRing R] {g g' : B →+* R}
theorem ext (hg : S.Near (u.map g)) (e : u.map g = u.map g') : g = g' := h.isAdicCompletion.ext hg.complete e
theorem isLocalHom (e : u.centre ≤ (u.map g).centre) : IsLocalHom g := by
  obtain ⟨_, m, -⟩ := h.isAdicCompletion.isLocalRing h.seed.eis_le
  exact ⟨fun b hb => not_not.1 fun n => (Ideal.map_le_iff_le_comap (f := u) (K := (maximalIdeal R).comap g)).2 e (m.ge n) hb⟩
theorem flat [IsNoetherianRing R] (hg : S.Near (u.map g)) (fl : (u.map g).Flat) : g.Flat :=
  h.isAdicCompletion.flat_of_comp (@IsAdicComplete.le_jacobson_bot _ _ _ hg.complete) fl
end IsUniv

variable [IsLocalRing R] [IsLocalRing R']

theorem exists_fac (h : S.Near x) : ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsNoetherianRing B) (u : Pt O (S.Tor N) B)
    (g : B →+* R), IsLocalHom g ∧ IsUniv u ∧ x = u.map g := by
  obtain ⟨B, _, l, n, u, hu, e⟩ := exists_univ h.seed
  obtain ⟨g, rfl⟩ := hu.lift (over_of_near h e.ge)
  exact ⟨B, _, l, n, u, g, hu.isLocalHom e.le, hu, rfl⟩

theorem exists_sub (h : S.Near x) : ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsNoetherianRing B) (u : Pt O (S.Tor N) B)
    (g : B →+* R), IsLocalHom g ∧ Function.Injective g ∧ S.Near u ∧ x = u.map g := by
  obtain ⟨B, _, l, n, u, g, lg, i, c, rfl⟩ := exists_noeth h.complete
  exact ⟨B, _, l, n, u, g, lg, i, ⟨c, Pt.centre_map u g ▸ h.seed⟩, rfl⟩

theorem exists_sub_pull {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {φ : S.Tor N →ₜ* Γ} {y : Pt O Γ R} (h : S.Near (y.pull φ)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsNoetherianRing B) (u : Pt O Γ B)
    (g : B →+* R), IsLocalHom g ∧ Function.Injective g ∧ S.Near (u.pull φ) ∧ y = u.map g := by
  obtain ⟨B, _, l, n, u, g, lg, i, c, rfl⟩ := exists_noeth (I := (S.eis O N).map (push O φ).toRingHom) (y := y) (by rw [Ideal.map_map]; exact h.complete)
  rw [Ideal.map_map] at c
  exact ⟨B, _, l, n, u, g, lg, i, ⟨c, (Pt.pull u φ).centre_map g ▸ h.seed⟩, rfl⟩

structure Fac (x : Pt O (S.Tor N) R) : Type 1 where
  B : Type
  [ring : CommRing B]
  [loc : IsLocalRing B]
  u : Pt O (S.Tor N) B
  g : B →+* R
  univ : IsUniv u
  centre : u.centre = x.centre
  eq : x = u.map g
attribute [instance] Fac.ring Fac.loc

theorem nonempty_fac (h : S.Near x) : Nonempty (Fac x) := by
  obtain ⟨B, _, _, _, u, g, _, hu, rfl⟩ := exists_fac h
  exact ⟨.mk B u g hu (u.centre_map g).symm rfl⟩

theorem IsUniv.toFac (h : IsUniv u) {g : B →+* R} (hg : S.Near (u.map g)) (c : Fac (u.map g)) : ∃ k : B →+* c.B, c.u = u.map k ∧ c.g.comp k = g := by
  obtain ⟨k, e⟩ := h.lift (over_of_near c.univ.near (c.centre.le.trans (u.centre_map_le g)))
  exact ⟨k, e, (h.ext hg (c.eq.trans (by rw [e, Pt.map_map]))).symm⟩

variable (f : ∀ (B : Type) [CommRing B], Pt O (S.Tor N) B → Ideal B)
open Classical in
def extend (x : Pt O (S.Tor N) R) : Ideal R := if h : Nonempty (Fac x) then (f _ h.some.u).map h.some.g else ⊥

def Compat : Prop := ∀ ⦃B C : Type⦄ [CommRing B] [IsLocalRing B] [CommRing C] [IsLocalRing C] [IsNoetherianRing B] [IsNoetherianRing C]
  (u : Pt O (S.Tor N) B) (g : B →+* C), IsUniv u → IsUniv (u.map g) → f C (u.map g) = (f B u).map g

variable {f} (hf : Compat f)
include hf
theorem Compat.eq_map (h : IsUniv u) {g : B →+* R} (hg : S.Near (u.map g)) : extend f (u.map g) = (f B u).map g := by
  rw [extend, dif_pos (nonempty_fac hg)]
  generalize (nonempty_fac hg).some = c
  obtain ⟨k, e, e'⟩ := h.toFac hg c
  have := h.isAdicCompletion.noetherian
  have := c.univ.isAdicCompletion.noetherian
  rw [e, hf u k h (e ▸ c.univ), Ideal.map_map, e']
theorem Compat.map (h : S.Near x) {g : R →+* R'} (hg : S.Near (x.map g)) : extend f (x.map g) = (extend f x).map g := by
  obtain ⟨B, _, _, _, u, k, _, hu, rfl⟩ := exists_fac h
  rw [Pt.map_map] at hg ⊢
  rw [hf.eq_map hu h, hf.eq_map hu hg, Ideal.map_map]

end ArtinAllFields.AdicCompletionLimits
