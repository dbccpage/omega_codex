import Gln.ArtinConjecture.AllFields.CharacterSpaces.Level.Raising
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Sheet.LevelChange₄
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']
variable [IsLocalRing R] [IsLocalRing R'] {Th : Theory E O} {B X : Type} [CommRing B] [IsLocalRing B] [CommRing X] [IsLocalRing X]

variable (Th) in
structure Univ (𝔰 : Ideal (S.𝔸 O N)) (y : Pt O (S.Tor N) B) (π : B →+* X) (z : Pt O (T.Tor N) X) : Prop where
  PS : Th.UpTo S
  PT : Th.UpTo T
  le : S ≤ T
  chart : S.IsChart y
  along : IsAlong p (S.eis O N) 𝔰 y
  surj : Function.Surjective π
  ker : RingHom.ker π = Th.sheet y
  raise : IsRaise Th S z
  dn_eq : dn S z = y.map π
  centre : (dn S z).centre = 𝔰
  near : T.Near z

theorem exists_sheet (P : Th.UpTo S) [IsNoetherianRing B] {y : Pt O (S.Tor (n + 1)) B} (h : S.Near y) :
    ∃ (X : Type) (_ : CommRing X) (_ : IsLocalRing X) (π : B →+* X), Function.Surjective π ∧ RingHom.ker π = Th.sheet y ∧
      Th.IsPointOfSheet (y.map π) ∧ (y.map π).centre = y.centre := by
  obtain ⟨X, _, _, π, _, su, k⟩ := exists_quot (P.sheet_ne_top h)
  exact ⟨X, _, ‹_›, π, su, k, (on_iff P h (h.map_finite (.of_surjective _ su))).2 k.ge, y.centre_map π⟩

theorem exists_univ (PS : Th.UpTo S) (PT : Th.UpTo T) (le : S ≤ T) {𝔰 : Ideal (S.𝔸 O (n + 1))} (h : S.IsSeedPt 𝔰)
    (h' : T.IsSeedPt (levelRaisedIdeal le 𝔰)) : ∃ (B X : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : CommRing X) (_ : IsLocalRing X)
      (y : Pt O (S.Tor (n + 1)) B) (π : B →+* X) (z : Pt O (T.Tor (n + 1)) X), Univ Th 𝔰 y π z := by
  obtain ⟨B, _, _, y, c, al⟩ := h.exists_along
  have := c.noetherian
  obtain ⟨X, _, _, π, su, k, o, e⟩ := exists_sheet PS c.near
  replace e := e.trans al.comap
  obtain ⟨z, hz, d⟩ := exists_isRaise PS PT le o (by rwa [e])
  rw [← d] at e
  exact ⟨B, X, _, ‹_›, _, ‹_›, y, π, z, PS, PT, le, c, al, su, k, hz, d, e, hz.near PS le (by rwa [e])⟩

theorem exists_factor {π : B →+* X} (su : Function.Surjective π) {g : B →+* R} (h : RingHom.ker π ≤ RingHom.ker g) :
    ∃ f : X →+* R, f.comp π = g := ⟨π.liftOfSurjective su ⟨g, h⟩, RingHom.liftOfRightInverse_comp ..⟩

namespace Univ
variable {𝔰 : Ideal (S.𝔸 O (n + 1))} {y : Pt O (S.Tor (n + 1)) B} {π : B →+* X} {z : Pt O (T.Tor (n + 1)) X} (U : Univ Th 𝔰 y π z)
  {x : Pt O (T.Tor (n + 1)) R}
include U

theorem centre_up : z.centre = levelRaisedIdeal U.le 𝔰 :=
  (centre_unr U.PS.hasSplitArtinAndInjectiveUnits₂ U.le U.near.seed.eis_le U.raise.unr).trans (congrArg _ U.centre)

theorem near_dn (hx : T.Near x) (hu : T.Unr S x) (hc : (dn S x).centre = 𝔰) : S.Near (dn S x) :=
  (hx.lower U.PS.hasSplitArtinAndInjectiveUnits₂ U.PT.hasSplitArtinAndInjectiveUnits₂ U.le hu).2.2 (by
    have := U.raise.low.near.seed.seed
    rwa [U.centre, ← hc] at this)

theorem bijective [IsNoetherianRing R] (hx : Th.IsPointOfSheet x) (hu : T.Unr S x) (hc : (dn S x).centre = 𝔰) {q : R →+* X} (hq : z = x.map q)
    (dense : ∀ r, ∃ c ∉ levelRaisedIdeal U.le 𝔰, ∃ a, x c * r - x a ∈ (T.eis O _).map x) : Function.Surjective q ∧ RingHom.ker q = ⊥ := by
  have h₀ := U.near_dn hx.near hu hc
  have hS := U.PS.hasSplitArtinAndInjectiveUnits₂
  have hT := U.PT.hasSplitArtinAndInjectiveUnits₂
  have := U.chart.noetherian
  obtain ⟨s, hs, -⟩ := U.along.lift R _ h₀.complete (h₀.over hc.le).isUnit
  replace hs : dn S x = y.map s := hs
  have qs : q.comp s = π := (U.along.lift X _ U.raise.low.near.complete (U.raise.low.near.over U.centre.le).isUnit).unique
    (by rw [hq, dn_map, hs]; rfl) U.dn_eq
  have qs' (b) : q (s b) = π b := RingHom.congr_fun qs b
  have su : Function.Surjective q := fun r => (U.surj r).elim fun b h => ⟨s b, (qs' b).trans h⟩
  choose a _ ha using fun j : Fin n => exists_isT hS h₀.seed j.succ
  choose b hb e using fun j => exists_isT_up hS hT U.le hx.near hu h₀ (ha j)
  have reg := U.PS.mem_of_mul_mem (a := a) U.chart.near U.chart.flat (by rwa [Pt.centre, U.along.comap, ← hc])
  generalize ht : (Fin.cons (p : B) fun j => (y.chr (S.emb j.succ (a j)) : B) - 1 : Fin (n + 1) → B) = t at reg
  have t0 : s (t 0) = p := by simp [← ht]
  have t1 (j : Fin n) : s (t j.succ) = (dl x j.succ (b j) : R) - 1 := by rw [e, hs, delta_apply₂]; simp [← ht]
  have mem (A : Set (Fin (n + 1))) (c : B) : π c ∈ (Ideal.span ((s ∘ t) '' A)).map q ↔ c ∈ Th.sheet y ⊔ Ideal.span (t '' A) := by
    rw [Set.image_comp, ← Ideal.map_span, Ideal.map_map, qs, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ U.surj, U.ker, sup_comm]
  refine ⟨su, ker_eq_bot su (t := s ∘ t) (fun i => ?_) (fun A i hi r => ?_) .univ fun r hr => ?_⟩
  · rw [Function.comp_apply]
    induction i using Fin.cases with
    | zero => rw [t0, ← map_natCast x]; exact hx.near.seed.eis_le p_mem_eis
    | succ j => rw [t1]; exact map_globalCharacterIdeal_le_iff.1 (hx.near.map_globalCharacterIdeal_le_of_near _) _ (hb j).1
  · obtain ⟨c, rfl⟩ := U.surj r
    rw [Function.comp_apply, qs', ← map_mul, mem, mem]
    exact reg A i hi c
  specialize mem .univ
  have tJ (i) : s (t i) ∈ Ideal.span ((s ∘ t) '' .univ) := Ideal.subset_span ⟨i, trivial, rfl⟩
  generalize Ideal.span ((s ∘ t) '' .univ) = J at mem tJ ⊢
  have h0 : Th.sheet x ≤ J := hx.eq_bot.trans_le bot_le
  have h1 := fun i => U.PT.map_IU_le_of_chr_sub_one_mem hx.near hb i h0 fun j _ => by rw [← delta_apply₂, ← t1]; exact tJ _
  have h2 : T.eis O _ ≤ J.comap x := sup_le ((Ideal.span_singleton_le_iff_mem _).2 (by
    rw [Ideal.mem_comap, map_natCast, ← t0]; exact tJ 0)) (iSup_le fun i => Ideal.map_le_iff_le_comap.1 (h1 i))
  have h2' := Ideal.map_le_iff_le_comap.2 h2
  have h3 : Th.sheet (dn S x) ≤ J := by
    refine (U.PS.sheet_le_iff h₀ fun i => (Ideal.map_mono (IU_le_eis_ideal i)).trans ((hx.near.lower hS hT U.le hu).1.trans h2')).2
      ⟨(map_tors.2 fun g hg => ?_).trans_le bot_le, linkIdeal_le hS hT U.le hx.near hu h2 ((U.PT.sheet_le_iff hx.near h1).1 h0).2⟩
    rw [dn, Pt.chr_pull]
    exact on_tors U.PT hx _ ((S.toTor T _ le_rfl).toMonoidHom.isOfFinOrder hg)
  rw [hs, U.PS.sheet_map U.chart.near (hs ▸ h₀), Ideal.map_le_iff_le_comap] at h3
  obtain ⟨d, hd⟩ : ∃ d, s d - r ∈ J := by
    obtain ⟨c, nc, f, h⟩ := dense r
    have k (μ) : Ideal.Quotient.mk J (x μ) = Ideal.Quotient.mk J (s (up U.le y μ)) := by
      rw [Ideal.Quotient.eq.2 (up_dn hS U.le hu h2 μ), hs]; rfl
    obtain ⟨v, hv⟩ := IsUnit.exists_left_inv (a := up U.le y c) ((U.chart.near.over U.along.comap.le).isUnit _ nc)
    refine ⟨v * up U.le y f, Ideal.Quotient.eq.1 ?_⟩
    rw [map_mul, map_mul, ← k, ← Ideal.Quotient.eq.2 (h2' h), map_mul, k, ← mul_assoc, ← map_mul, ← map_mul s, hv]; simp
  have m := Ideal.mem_map_of_mem q hd
  rw [map_sub, RingHom.mem_ker.1 hr, sub_zero, qs', mem] at m
  exact (Submodule.sub_mem_iff_right J (sup_le h3 (Ideal.span_le.2 (Set.image_subset_iff.2 fun i _ => tJ i)) m)).1 hd

theorem factors (hz : Th.IsPointOfSheet z) (hx : Th.IsPointOfSheet x) (hu : T.Unr S x) (hc : (dn S x).centre = 𝔰) : ∃ g : X →+* R, x = z.map g := by
  obtain ⟨C, _, _, w, q, hq, cz, c, al⟩ := U.near.exists_along
  have := c.noetherian
  obtain ⟨g, hg, -⟩ := al.lift R x hx.near.complete (hx.near.over (by
    rw [U.centre_up, centre_unr U.PS.hasSplitArtinAndInjectiveUnits₂ U.le hx.near.seed.eis_le hu, hc])).isUnit
  replace hg : x = w.map g := hg
  subst hq hg
  obtain ⟨Z, _, _, f, _, su, k⟩ := exists_quot (J := RingHom.ker q ⊓ RingHom.ker g) (ne_top_of_le_ne_top (RingHom.ker_ne_top q) inf_le_left)
  have o : Th.IsPointOfSheet (w.map f) := (on_iff U.PT c.near (c.near.map_finite (.of_surjective _ su))).2
    ((le_inf ((on_iff U.PT c.near hz.near).1 hz) ((on_iff U.PT c.near hx.near).1 hx)).trans k.ge)
  have u : T.Unr S (w.map f) := fun v hv a ha i => Units.ext <| by
    rw [Pt.coe_chr_map, Units.val_one, ← f.map_one, ← RingHom.sub_mem_ker_iff, k, Ideal.mem_inf, RingHom.sub_mem_ker_iff,
      RingHom.sub_mem_ker_iff, map_one, map_one]
    exact ⟨congrArg Units.val (U.raise.unr v hv a ha i), congrArg Units.val (hu v hv a ha i)⟩
  obtain ⟨q, rfl⟩ := exists_factor su (k.trans_le inf_le_left)
  obtain ⟨g, rfl⟩ := exists_factor su (k.trans_le inf_le_right)
  have := isNoetherianRing_of_surjective _ _ f su
  obtain ⟨sq, iq⟩ := U.bijective o u (by rw [dn, Pt.centre_pull, w.centre_map f, ← cz]; exact U.centre) (q := q) rfl fun r => by
    obtain ⟨b, rfl⟩ := su r
    obtain ⟨d, hd, a, h⟩ := al.dense b 1
    rw [U.centre_up] at hd
    have m := Ideal.mem_map_of_mem f h
    rw [pow_one, map_sub, map_mul, ← map_pt] at m
    exact ⟨d, hd, a, m⟩
  obtain ⟨g, rfl⟩ := exists_factor sq (g := g) (iq.trans_le bot_le)
  exact ⟨g, rfl⟩

theorem lowers (H : Th.IsPointOfSheet z ∧ ∀ w ∉ T, Th.hecke z (F.prime w) = Th.hecke (dn S z) (F.prime w)) (hx : T.Near x) (hu : T.Unr S x)
    (hc : (dn S x).centre = 𝔰) : Th.Lowers x (dn S x) := by
  have h₀ := U.near_dn hx hu hc
  refine ⟨⟨fun o => ?_, fun ⟨o, r⟩ => ?_⟩, fun o w hw => ?_⟩
  · obtain ⟨g, rfl⟩ := U.factors H.1 o hu hc
    have := U.raise.map U.PS h₀
    exact ⟨this.low, this.roots⟩
  · obtain ⟨s, hs, -⟩ := U.along.lift R _ h₀.complete (h₀.over hc.le).isUnit
    replace hs : dn S x = y.map s := hs
    rw [hs] at o
    obtain ⟨g, rfl⟩ := exists_factor U.surj (U.ker.trans_le ((on_iff U.PS U.chart.near o.near).1 o))
    have e : dn S (z.map g) = dn S x := by rw [dn_map, U.dn_eq, hs]; rfl
    obtain rfl := (U.raise.map U.PS (g := g) (by rwa [e])).unique U.PS U.PT U.le hx hu r e
    exact on_map U.PT H.1 hx
  · obtain ⟨g, rfl⟩ := U.factors H.1 o hu hc
    rw [(U.PT.atLevel n).hecke_map z g U.near o w hw, H.2 w hw]
    exact ((U.PS.atLevel n).hecke_map _ g U.raise.low.near (U.raise.map U.PS h₀).low w fun h => hw (U.le h)).symm

theorem on_of_T (reg : S.IsRegularPt 𝔰) (h : Th.T z = ⊥) : Th.IsPointOfSheet z := by
  have : (RingHom.ker π).IsPrime := U.ker ▸ (U.PS.isPrime U.chart).1
  have : IsDomain X := (π.quotientKerEquivOfSurjective U.surj).symm.toMulEquiv.isDomain _
  have nb : ¬ T.bdry O _ ≤ RingHom.ker z := fun l => by
    obtain ⟨I, hI, l⟩ := (RingHom.ker_isPrime z).prod_le.1 l
    obtain ⟨-, h0, h1⟩ := Finset.mem_filter.1 hI
    refine U.PS.not_famIdeal_le U.chart (𝔱 := 𝔰) (U.centre ▸ U.raise.low.near.seed) U.along.comap.ge reg (I := fun _ => I)
      ⟨I.card, Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0), by simpa using I.card_lt_iff_ne_univ.2 h1, fun _ => rfl⟩
      (le_sup_of_le_left (Ideal.map_le_iff_le_comap.2 ?_))
    rw [← U.ker]
    refine (y.map π).augIdeal_le_ker.2 (Set.forall_mem_image.2 fun a ha => ?_)
    obtain ⟨b, hb, -, e⟩ := exists_unit U.PS.hasSplitArtinAndInjectiveUnits₂ U.PT.hasSplitArtinAndInjectiveUnits₂ U.le U.raise.unr ha
    rw [← U.dn_eq, ← z.augIdeal_le_ker.1 l _ ⟨b, hb, rfl⟩, chr_eq, chr_eq, torusElementOfFamily_const, torusElementOfFamily_const]
    exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ I <;> simp [hi, e]
  obtain ⟨b, hb, ne⟩ := Set.not_subset.1 nb
  obtain ⟨C, _, _, w, q, rfl, -, c, -⟩ := U.near.exists_along
  have := c.noetherian
  refine (on_iff U.PT c.near U.near).2 fun r hr => ?_
  obtain ⟨k, hk⟩ := ((U.PT.atLevel n).mem_sheet w c.near c.flat r).1 hr
  have m := Ideal.mem_map_of_mem q (hk _ (Ideal.pow_mem_pow hb k))
  rw [Ideal.map_sup, ← (U.PT.atLevel n).T_map w q c.near U.near, h, ← map_pt, map_tors.2 U.raise.tors, bot_sup_eq, Ideal.mem_bot,
    map_mul, w.map_pow, map_pow] at m
  exact (mul_eq_zero.1 m).resolve_left (pow_ne_zero _ ne)

end Univ

end ArtinAllFields.Sheet.LevelChange₄
