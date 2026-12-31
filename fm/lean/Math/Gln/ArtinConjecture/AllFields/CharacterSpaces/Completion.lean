import Gln.ArtinConjecture.AllFields.Complexes.Ends
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Universal
namespace ArtinAllFields
open AdicCompletionLimits
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O B R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing B] [CommRing R] [CommRing R'] [IsLocalRing B] [IsLocalRing R] [IsLocalRing R']

namespace AdicCompletionLimits
variable {x : Pt O (S.Tor N) R}
theorem near_of_nil (h : S.Nil x) : S.Near x := .of_nilpotent h.seed h.nil.choose_spec
theorem nil_of_isArtinianRing [IsArtinianRing R] (h : S.IsSeedPt x.centre) : S.Nil x := by
  obtain ⟨k, e⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  exact ⟨h, k, (Ideal.pow_right_mono h.eis_le k).trans ((Ideal.le_comap_pow _ _).trans (Ideal.comap_mono e.le))⟩
theorem nil_map [IsArtinianRing R'] (h : S.IsSeedPt x.centre) (q : R →+* R') [IsLocalHom q] : S.Nil (x.map q) := nil_of_isArtinianRing (by rwa [Pt.centre_map])
theorem near_map [IsArtinianRing R'] (h : S.Near x) (q : R →+* R') [IsLocalHom q] : S.Near (x.map q) := near_of_nil (nil_map h.seed q)
omit [IsLocalRing R] in
theorem pow_le_ker {g : R →+* R'} (h : S.Nil (x.map g)) : ∃ k : ℕ, (S.eis O N).map x ^ k ≤ RingHom.ker g :=
  h.nil.imp fun k hk => by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 hk
theorem exists_nil [IsNoetherianRing R] (h : S.IsSeedPt x.centre) (k : ℕ) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : IsNoetherianRing C) (q : R →+* C),
      Function.Surjective q ∧ RingHom.ker q ≤ (S.eis O N).map x ^ k ∧ S.Nil (x.map q) := by
  obtain ⟨C, _, l, n, q, _, su, e⟩ := exists_quot ((Ideal.pow_le_self k.succ_ne_zero).trans (Ideal.map_le_iff_le_comap.2 h.eis_le))
  refine ⟨C, _, l, n, q, su, e.le.trans (Ideal.pow_le_pow_right k.le_succ), by rwa [Pt.centre_map], k + 1, ?_⟩
  rw [← Ideal.map_pow] at e
  exact fun a ha => e.ge (Ideal.mem_map_of_mem x ha)
end AdicCompletionLimits

namespace Ends.AtLevel
variable [IsNoetherianRing R] [IsNoetherianRing R'] {D : Ends E O} (h : D.AtLevel S N) (e : ℕ → Bool) {x : Pt O (S.Tor N) R}

theorem _root_.ArtinAllFields.AdicCompletionLimits.hat_eq_of_artinian (hx : S.IsSeedPt x.centre) {J : Ideal R}
    (H : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C), S.Nil (x.map q) → D.T e (x.map q) = J.map q) : D.hat e x = J := by
  refine le_antisymm (fun b hb => ?_) (le_sInf ?_)
  · obtain rfl | ne := eq_or_ne J ⊤
    · trivial
    refine mem_of_forall (maximalIdeal_le_jacobson _) fun k => sup_le_sup_left (Ideal.pow_le_pow_right k.le_succ) J (Ideal.mem_sInf.1 hb ?_)
    set K := J ⊔ maximalIdeal R ^ k.succ
    have : Nontrivial (R ⧸ K) := Ideal.Quotient.nontrivial_iff.2
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (sup_le (le_maximalIdeal ne) (Ideal.pow_le_self k.succ_ne_zero)))
    have su := Ideal.Quotient.mk_surjective (I := K)
    have l := IsLocalRing.of_surjective' _ su
    have := IsLocalHom.of_surjective _ su
    have a : IsArtinianRing (R ⧸ K) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2 ⟨k + 1, by
      rw [← map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow]
      exact Ideal.map_mk_eq_bot_of_le le_sup_right⟩
    exact ⟨a, l, nil_map hx _, (H _ _ (nil_map hx _)).trans (Ideal.map_mk_eq_bot_of_le le_sup_left)⟩
  · rintro K ⟨_, _, n, z⟩
    rwa [H _ _ n, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at z

include h

theorem hat_eq (hx : S.Nil x) : D.hat e x = D.T e x := hat_eq_of_artinian e hx.seed fun _ _ _ _ q => h.T_map e x q hx

theorem T_map_eq_hat_map_of_artinian (hx : S.Near x) : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C),
    S.Nil (x.map q) → D.T e (x.map q) = (D.hat e x).map q := by
  have := hx.complete
  have ex (k : ℕ) : ∃ J : Ideal R, ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C),
      S.Nil (x.map q) → (S.eis O N).map x ^ k ≤ RingHom.ker q → D.T e (x.map q) = J.map q := by
    obtain ⟨B, _, _, _, r, su, le, nil⟩ := exists_nil hx.seed k
    refine ⟨(D.T e (x.map r)).comap r, fun C _ _ _ q hq hk => ?_⟩
    obtain ⟨g, rfl⟩ := exists_factor su (le.trans hk)
    rw [← Ideal.map_map, Ideal.map_comap_of_surjective r su]
    exact h.T_map e (x.map r) g nil hq
  choose J hJ using ex
  obtain ⟨L, hL⟩ := exists_ideal ((S.eis O N).map x) J fun k m n hm hn => ideal_le_of_artinian_localHom fun C _ _ _ q _ z => by
    rw [Ideal.map_eq_bot_iff_le_ker, sup_le_iff] at z
    rw [← hJ m C q (nil_map hx.seed q) ((Ideal.pow_le_pow_right hm).trans z.2),
      hJ n C q (nil_map hx.seed q) ((Ideal.pow_le_pow_right hn).trans z.2), Ideal.map_eq_bot_iff_le_ker]
    exact z.1
  have H (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) (hq : S.Nil (x.map q)) : D.T e (x.map q) = L.map q := by
    obtain ⟨k, hk⟩ := pow_le_ker hq
    simpa only [hJ k C q hq hk, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker q).2 hk, sup_bot_eq] using congrArg (Ideal.map q) (hL k).symm
  rwa [hat_eq_of_artinian e hx.seed H]

theorem hat_map (hx : S.Near x) {g : R →+* R'} (hg : S.Near (x.map g)) : D.hat e (x.map g) = (D.hat e x).map g :=
  hat_eq_of_artinian e hg.seed fun C _ _ _ q hq => (h.T_map_eq_hat_map_of_artinian e hx C (q.comp g) hq).trans (Ideal.map_map _ _).symm
theorem on_iff (hx : S.Near x) {g : R →+* R'} (hg : S.Nil (x.map g)) : D.IsPointOfLocus e (x.map g) ↔ D.hat e x ≤ RingHom.ker g := by
  rw [← Ideal.map_eq_bot_iff_le_ker, ← h.hat_map e hx (near_of_nil hg), h.hat_eq e hg]
  exact ⟨IsPointOfLocus.eq_bot, IsPointOfLocus.mk hg⟩

theorem exists_coeff (hx : S.Near x) {w : Place p} (hw : w ∉ S) (i : ℕ) : ∃ b : R,
    ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C), D.IsPointOfLocus D.e₀ (x.map q) → (D.hecke (x.map q) (F.prime w)).coeff i = q b := by
  have := hx.complete
  have ex (k : ℕ) : ∃ b : R, ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C),
      D.IsPointOfLocus D.e₀ (x.map q) → (S.eis O N).map x ^ k ≤ RingHom.ker q → (D.hecke (x.map q) (F.prime w)).coeff i = q b := by
    obtain ⟨B, _, _, _, r, su, le, nil⟩ := exists_nil hx.seed k
    obtain ⟨b, hb⟩ := su ((D.hecke (x.map r) (F.prime w)).coeff i)
    refine ⟨b, fun C _ _ _ q hq hk => ?_⟩
    obtain ⟨g, rfl⟩ := exists_factor su (le.trans hk)
    rw [← Pt.map_map, h.hecke_map (x.map r) g nil hq w hw, Polynomial.coeff_map, ← hb]; rfl
  choose b hb using ex
  obtain ⟨L, hL⟩ := AdicCompletionLimits.exists_lim ((S.eis O N).map x) (D.hat D.e₀ x) b fun k => mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ z => by
    rw [sup_le_iff] at z
    have o := (h.on_iff _ hx (nil_map hx.seed q)).2 z.1
    rw [map_sub, ← hb k C q o z.2, ← hb _ C q o ((Ideal.pow_le_pow_right k.le_succ).trans z.2), sub_self]
  refine ⟨L, fun C _ _ _ q o => ?_⟩
  obtain ⟨k, hk⟩ := pow_le_ker o.nil
  exact (hb k C q o hk).trans ((RingHom.sub_mem_ker_iff q).1 (sup_le ((h.on_iff _ hx o.nil).1 o) hk (hL k)))

theorem exists_hecke (hx : S.Near x) {w : Place p} (hw : w ∉ S) : ∃ P : Polynomial R,
    ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C), D.IsPointOfLocus D.e₀ (x.map q) → D.hecke (x.map q) (F.prime w) = P.map q := by
  choose b hb using h.exists_coeff hx hw
  refine ⟨∑ i ∈ .range (N + 1), .monomial i (b i), fun C _ _ _ q o => ?_⟩
  simpa only [Polynomial.map_sum, Polynomial.map_monomial, hb _ C q o] using
    Polynomial.as_sum_range' _ _ (Nat.lt_succ_of_le (h.hecke_deg _ o w hw).2)

end Ends.AtLevel
end ArtinAllFields
