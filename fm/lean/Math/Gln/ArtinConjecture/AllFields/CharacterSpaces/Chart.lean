import Gln.ArtinConjecture.AllFields.Complexes.Statement
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.CharacterSpaces.CompletionAlongIdeal
noncomputable section
namespace ArtinAllFields
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev Sheet
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']

namespace Sheet
variable (O) in
theorem isFFinite_coef : FFinite p O := .of_completeNoetherianLocal p O

theorem taylor_padicIntPoint {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (x : Pt O Γ R) : x.taylor.zp = x.zp.taylor := RingHom.ext fun μ => by
  change mapCoeff Γ x (prodEquiv O Γ Γ (push O _ (mapCoeff Γ _ μ))) = _
  rw [push_mapCoeff, prodEquiv_mapCoeff, mapCoeff_mapCoeff]; rfl

def rat (x : Pt O (S.Tor N) R) (i j : Fin N) : Pt ℤ_[p] S.LevelClassGroup R := (x.pull (S.glob i / S.glob j)).zp

theorem mem_ratios [IsLocalRing R] {x : Pt O (S.Tor N) R} {i j μ} : μ ∈ S.ratios x.centre i j ↔ rat x i j μ ∈ maximalIdeal R := .rfl

theorem glob_div (i j : Fin N) (c : S.LevelClassGroup) : (S.glob i / S.glob j) c = S.emb i (S.sec c) * (S.emb j (S.sec c))⁻¹ := by
  rw [div_eq_mul_inv]; rfl

theorem rat_trunc (x : Pt O (S.Tor (N + 1)) R) (i j) : rat (x.pull (S.trunc N)) i j = rat x i.castSucc j.castSucc := by
  rw [rat, rat, Pt.pull_pull]
  congr 2
  refine ContinuousMonoidHom.ext fun c => ?_
  change S.trunc N ((S.glob i / S.glob j) c) = _
  rw [glob_div, glob_div, map_mul, map_inv, trunc_emb, trunc_emb]

theorem map_linkIdeal_le {x : Pt O (S.Tor N) R} {𝔰} {K : Ideal R} : (S.linkIdeal 𝔰).map x ≤ K ↔
    ∀ i j, i < j → S.zeta ∈ S.ratios 𝔰 i j → rat x i j S.zeta ∈ K ∧ rat x i j S.zeta' ∈ K := by
  simp only [linkIdeal, Ideal.map_le_iff_le_comap, iSup_le_iff, Ideal.span_le, Set.pair_subset_iff]; rfl

omit [IsCoef p O]
theorem map_globalCharacterIdeal_le_iff {x : Pt O (S.Tor N) R} {i} {K : Ideal R} : (S.GlobalCharacterIdeal O i).map x ≤ K ↔ ∀ a ∈ S.U, (x.chr (S.emb i a) : R) - 1 ∈ K := by
  rw [GlobalCharacterIdeal, Pt.map_augIdeal, Ideal.span_le, Set.image_image, Set.image_subset_iff]; rfl

theorem map_globalCharacterIdeal_trunc (x : Pt O (S.Tor (N + 1)) R) (i) : (S.GlobalCharacterIdeal O i).map (x.pull (S.trunc N)) = (S.GlobalCharacterIdeal O i.castSucc).map x :=
  eq_of_forall_ge_iff fun K => by simp only [map_globalCharacterIdeal_le_iff, Pt.chr_pull, trunc_emb]

theorem map_tors_trunc (x : Pt O (S.Tor (N + 1)) R) : (tors O _).map (x.pull (S.trunc N)) ≤ (tors O _).map x := by
  simp only [tors, Pt.map_augIdeal]
  refine Ideal.span_mono (Set.image_subset_iff.2 fun a ha => ⟨S.trunc N a, (S.trunc N).toMonoidHom.isOfFinOrder ha, by simp only [Pt.chr_pull]⟩)

theorem apply_u (x : Pt O (S.Tor (N + 1)) R) (a) : x (S.u O N a) = (x.chr (S.emb (Fin.last N) a) : R) - 1 := by
  rw [u, x.map_sub, x.map_one]; rfl

theorem map_pt (I : Ideal (S.𝔸 O N)) (x : Pt O (S.Tor N) R) (g : R →+* R') : I.map (x.map g) = (I.map x).map g := (Ideal.map_map x g).symm
end Sheet

variable [IsLocalRing R] [IsLocalRing R']

namespace Fld.Lev
variable (S) in
structure IsChart (x : Pt O (S.Tor N) R) : Prop where
  near : S.Near x
  noetherian : IsNoetherianRing R
  flat : x.Flat
  etale : PEtale p x
  isFFinite : FFinite p R

theorem IsSeedPt.exists_along {𝔰 : Ideal (S.𝔸 O N)} (h : S.IsSeedPt 𝔰) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (x : Pt O (S.Tor N) B), S.IsChart x ∧ IsAlong p (S.eis O N) 𝔰 x := by
  have := h.prime
  have := isFFinite_coef O
  obtain ⟨B, _, _, x, k⟩ := Sheet.exists_along p h.eis_le
  exact ⟨B, _, ‹_›, x, ⟨⟨k.complete, by rwa [Pt.centre, k.comap]⟩, k.noetherian, k.flat, k.etale, k.isFFinite⟩, k⟩

theorem Near.over {x : Pt O (S.Tor N) R} (h : S.Near x) {𝔰} (le : x.centre ≤ 𝔰) : S.Over 𝔰 x :=
  ⟨h.complete, fun _ ha => not_not.1 fun hu => ha (le hu)⟩

theorem Near.exists_along {x : Pt O (S.Tor N) R} (h : S.Near x) : ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (y : Pt O (S.Tor N) B)
    (g : B →+* R), x = y.map g ∧ x.centre = y.centre ∧ S.IsChart y ∧ IsAlong p (S.eis O N) x.centre y := by
  obtain ⟨B, _, _, y, c, k⟩ := h.seed.exists_along
  obtain ⟨g, e, -⟩ := k.lift R x h.complete (h.over le_rfl).isUnit
  exact ⟨B, _, ‹_›, y, g, e, k.comap.symm, c, k⟩

theorem IsChart.le_of_points {x : Pt O (S.Tor N) R} (h : S.IsChart x) {I J : Ideal R}
    (k : ∀ (R' : Type) [CommRing R'] [IsLocalRing R'] (g : R →+* R'), S.Near (x.map g) → (x.map g).centre = x.centre → J.map g = ⊥ → I.map g = ⊥) :
    I ≤ J := by
  obtain rfl | ne := eq_or_ne J ⊤
  · exact le_top
  have := h.noetherian
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have su := Ideal.Quotient.mk_surjective (I := J)
  have := IsLocalRing.of_surjective' _ su
  have := IsLocalHom.of_surjective _ su
  exact ((Ideal.map_eq_bot_iff_le_ker _).1 (k _ _ (h.near.map_finite (.of_surjective _ su)) (x.centre_map _) J.map_quotient_self)).trans J.mk_ker.le

theorem Near.map_globalCharacterIdeal_le_of_near {x : Pt O (S.Tor N) R} (h : S.Near x) (i) : (S.GlobalCharacterIdeal O i).map x ≤ maximalIdeal R :=
  Ideal.map_le_iff_le_comap.2 ((IU_le_eis_ideal i).trans h.seed.eis_le)

theorem _root_.ArtinAllFields.Sheet.tors_le {𝔰 : Ideal (S.𝔸 O N)} (h : S.IsSeedPt 𝔰) : tors O _ ≤ 𝔰 := by
  have key {A : Type} [CommRing A] {P : Ideal A} (_ : P.IsPrime) (hp : (p : A) ∈ P) {a : A} {k : ℕ} (e : a ^ p ^ k = 1) : a - 1 ∈ P := by
    have : CharP (A ⧸ P) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hp)
    refine Ideal.Quotient.eq_zero_iff_mem.1 (IsNilpotent.eq_zero ⟨p ^ k, ?_⟩)
    rw [map_sub, sub_pow_char_pow, ← map_pow, e]; simp
  refine augIdeal_le.2 fun g hg => ?_
  obtain ⟨k, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) hg
  exact key h.prime (h.eis_le p_mem_eis) (k := k) (by rw [← map_pow, e, map_one])

variable (S) in
def IsChartUnit (𝔰 : Ideal (S.𝔸 O N)) (j : Fin N) (a : S.H) : Prop :=
  a ∈ S.U ∧ ∀ i < j, S.zeta ∈ S.ratios 𝔰 i j → S.zetaDifferential (S.kummerClass a) ∉ S.ratios 𝔰 i j

theorem IsChartUnit.trunc {x : Pt O (S.Tor (N + 1)) R} {j : Fin N} {a} (h : S.IsChartUnit x.centre j.castSucc a) : S.IsChartUnit (x.pull (S.trunc N)).centre j a :=
  ⟨h.1, fun i hi => by simpa only [mem_ratios, rat_trunc] using h.2 i.castSucc hi⟩
end Fld.Lev

structure Theory.UpTo (Th : Theory E O) (S : F.Lev) : Prop where
  large : S.Large
  atLevel : ∀ n, Th.AtLevel S (n + 1)
  one : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor 1) R), S.Near x →
    Th.T x = (S.GlobalCharacterIdeal O 0).map x ∧ Th.sheet x = (S.GlobalCharacterIdeal O 0 ⊔ tors O _).map x ∧ (Th.IsPointOfSheet x → ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ →
      Th.hecke x (F.prime w) = 1 - Polynomial.C (x.chr (S.glob 0 (S.toCl φ)) : R) * Polynomial.X)

theorem Theory.ComplexesTheorems.upTo {Th : Theory E O} (P : Th.ComplexesTheorems) (hS : S.Large) : Th.UpTo S := ⟨hS, P.atLevel hS, P.one hS⟩

end ArtinAllFields
