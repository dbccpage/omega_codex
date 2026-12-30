import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.LargeLevels
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.ContinuationLifting
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}
open Fld.Lev.Sd (ch character_eq_one_iff_sub_one_mem isClosed_ker)

section
variable {σ : Spot Th S j} {I : Ideal σ.B} {v : S.primes} {i l : Fin (n + 2)}

theorem u_sub {a} : σ.u i a - σ.u l a ∈ I ↔ ch (I.comap σ.δ) (S.emb i a / S.emb l a) = 1 := by
  rw [Spot.u, Spot.u, sub_sub_sub_cancel_right, Pt.coe_chr, Pt.coe_chr, ← map_sub, map_div, div_eq_one, Units.ext_iff]
  exact (Ideal.Quotient.eq (I := I.comap σ.δ)).symm

theorem coll_le : σ.coll v i ≤ I ↔ ∀ g ∈ Dec v.1, σ.u i (S.loc v.1.place g) - σ.u j.succ (S.loc v.1.place g) ∈ I := by
  rw [Spot.coll, Ideal.span_le, Set.range_subset_iff]
  refine ⟨fun h g _ => by rw [S.loc_place]; exact h _, fun h a => ?_⟩
  obtain ⟨g, hg, e⟩ := BaseChange₃.ZetaIdealMembership.exists_loc a
  rw [e]; exact h g hg

theorem coll_le_of_deep (deep : Deep v.1) (τ : σ.u i (S.loc v.1.place (tau v.1)) - σ.u j.succ (S.loc v.1.place (tau v.1)) ∈ I)
    (φ : σ.u i (S.loc v.1.place (frob v.1)) - σ.u j.succ (S.loc v.1.place (frob v.1)) ∈ I) : σ.coll v i ≤ I := by
  let f := (S.emb i / S.emb j.succ).comp (S.locHom v.1.place)
  refine coll_le.2 fun g hg => u_sub.2 ?_
  obtain ⟨x, hx, e⟩ := deep.marked.toIsOver.D_le (K := F.K) (H := ((ch (I.comap σ.δ)).ker.comap f.toMonoidHom).map (Subgroup.subtype _))
    ((v.1.place.isClosed_D.inter F.K.isClosed).isClosedMap_subtype_val _ ((isClosed_ker (I.comap σ.δ)).preimage f.continuous))
    ⟨⟨_, tau_mem deep.not_wild, (tau v.1).2⟩, u_sub.1 τ, rfl⟩ ⟨⟨_, frob_mem v.1, (frob v.1).2⟩, u_sub.1 φ, rfl⟩
    (x := g) ⟨hg, g.2⟩
  rw [← e]; exact hx

theorem collides (le : S.eis O _ ≤ I.comap σ.δ) (h : σ.coll v i ≤ I) : S.Collides (S.ratios (I.comap σ.δ) i j.succ) v.1.place := by
  intro g hg
  have e (i : Fin (n + 2)) : ch (I.comap σ.δ) (S.emb i (S.sec (S.toCl g))) = ch (I.comap σ.δ) (S.emb i (S.loc v.1.place g)) := by
    rw [← div_eq_one, ← map_div, ← map_div]
    refine character_eq_one_iff_sub_one_mem.2 ((Fld.Lev.eis_le_iff.1 le).2 i _ (S.mem_U.2 ?_))
    rw [map_div, (BaseChange₃.hypU_of_full σ.large.toFull).artin_section, S.artin_loc (S.mem_primes.1 v.2) g hg, div_self']
  have := u_sub.1 (coll_le.1 h g hg)
  rw [map_div, ← e, ← e, ← map_div, character_eq_one_iff_sub_one_mem, ← Fld.Lev.Sd.glob_div] at this
  simpa only [Fld.Lev.Sd.mem_ratios, map_sub, map_one, mapCoeff_of, push_of] using this

theorem not_coll_seed (e : σ.Seed) (lt : i < j.succ) : ¬ σ.coll v i ≤ ((maximalIdeal e.D).comap e.ψ).comap σ.π := fun h => by
  have sd := e.sheet.on.near.seed
  have c : S.Collides (S.ratios (σ.δ.map e.φ).centre i j.succ) v.1.place :=
    collides (I := (maximalIdeal e.X).comap e.φ) sd.eis_le fun x hx u => h hx (e.comm x ▸ u.map e.ρ)
  obtain ⟨k, -, link, only⟩ := sd.seed j.succ j.succ_pos
  obtain rfl := only i lt (BaseChange₃.zeta_mem_of_collides ((BaseChange₃.exists_deep σ.large.toFull).imp fun _ h => ⟨h.1, h.2.1.not_mem_pPlaces⟩)
    (by rw [Ideal.mem_comap, map_natCast]; exact sd.eis_le Fld.Lev.p_mem_eis) (S.mem_primes.1 v.2) c)
  exact link.free _ (S.mem_primes.1 v.2) c

theorem isT {k : Fin (n + 1)} (ne : k ≠ j) {a} (ha : a ∈ S.U) (h : S.zetaDifferential (S.kummerClass a) ∉ S.ratios σ.δ.centre k.castSucc k.succ) :
    S.IsChartUnit σ.δ.centre k.succ a := ⟨ha, fun i lt z => by
  rcases (Fin.le_castSucc_iff.2 lt).eq_or_lt with rfl | lt
  exacts [h, (σ.sp1.zeta i k.succ (Nat.succ_lt_succ lt) (by simpa) z).elim]⟩

variable (σ) in
theorem exists_isT {k : Fin (n + 1)} (ne : k ≠ j) : ∃ a, S.IsChartUnit σ.δ.centre k.succ a := by
  have link := σ.sp1.link k.castSucc k.succ rfl (by simpa)
  by_contra! h
  have key {η} (hη : η ∈ S.homs ℤ_[p]) : S.zetaMul η ∈ S.ratios σ.δ.centre k.castSucc k.succ := by
    obtain ⟨a, ha, e⟩ := BaseChange₃.kummerClass_surjective_of_hypU (BaseChange₃.hypU_of_full σ.large.toFull) (η := BaseChange₃.bar η)
      ⟨by simp only [BaseChange₃.bar, hη.1, map_add, implies_true], fun g hg => by simp [BaseChange₃.bar, hη.2 g hg]⟩
    rw [← BaseChange₃.dzeta_bar_mem link.p_mem hη, ← e]
    exact by_contra fun k => h a (isT ne ha k)
  obtain ⟨η, hη, η', hη', m⟩ := link.exists_minor
  exact m (sub_mem (Ideal.mul_mem_right _ _ (key hη)) (Ideal.mul_mem_right _ _ (key hη')))

theorem coll_up {σ' : Spot Th T j} {e : σ.Seed} {e' : σ'.Seed} (U : e.Up e') {𝔶 : Ideal σ.Λ} {v : T.primes} (hv : v.1 ∈ S.primes)
    (h : σ'.coll v i ≤ (𝔶.comap U.onΛ).comap σ'.π) : σ.coll ⟨v, hv⟩ i ≤ 𝔶.comap σ.π := coll_le.2 fun g hg => by
  have e (i : Fin (n + 2)) : U.toB (σ.u i (S.loc v.1.place g)) = σ'.u i (T.loc v.1.place g) := by
    rw [Spot.u, map_sub, map_one, ← Pt.coe_chr_map, U.δ_eq, Pt.chr_pull, Fld.Lev.toTor, Fld.Lev.torMap_emb,
      S.levelNormHom_loc T le_rfl (S.mem_primes.1 hv) g.2, Spot.u]
  rw [Ideal.mem_comap, ← U.onΛ_toB, map_sub, e, e]
  exact coll_le.1 h g hg
end

theorem at_self (z : Point (Y n b S)) (h : S ≤ S) : z.at h = z := by
  rw [Point.at, Y.hom_ext (f := lower n b h) (g := .id _) (universalPoint_map_lower n b h)]; rfl

theorem eq_of_apart {z : Point (Y n b S)} (h0 : I0 n b S ≤ z.ker) {v i l} (h : z.pt.Apart v)
    (e : ∀ g ∈ Dec v, z.pt.χ i g = z.pt.χ l g) : i = l :=
  Finset.singleton_injective (h {i} {l} rfl fun g hg _ => by simpa only [Finset.prod_singleton, δ_eq_χ h0] using e g hg)

theorem mild_only {z : Point (Y n b S)} {V v i l k} (h : z.Mild V i k) (hv : v ∈ S.primes) (ne : l ≠ k)
    (e : ∀ g ∈ Dec v, z.pt.χ l g = z.pt.χ k g) : V = {v} ∧ l = i := by
  have m : v ∈ V := by_contra fun m => ne (eq_of_apart h.le (h.apart v hv m) e)
  refine ⟨Finset.eq_singleton_iff_unique_mem.2 ⟨m, fun w hw => Finset.card_le_one.1 h.card w hw v m⟩, by_contra fun ne' => ?_⟩
  obtain ⟨c, hc⟩ := ((h.collides v m).2 (rootVec l k)).1 fun g hg _ => by
    have u (i : Fin (n + 1)) : z.pt.χ i g ≠ 0 := ((Y0.chars n b S i g).isUnit.map (Ideal.Quotient.lift _ z.f h.le)).ne_zero
    simp [δ_eq_χ h.le, rootVec, zpow_sub₀ (u _), Pi.single_apply, e g hg, u]
  simpa [rootVec, ne, ne'] using congrFun hc l

variable {𝒜 : Base O (n + 1) b S} {z : Point 𝒜.A} (𝒱 : View (Th := Th) T j 𝒜 z.ker) (H : Imports F Th n)
include H

theorem ratios_eq (h0 : I0 _ b S ≤ (z.comap 𝒜.ι).ker) (i l) :
    T.ratios 𝒱.σ.δ.centre i l = ((z.comap 𝒜.ι).characterRatioPrimes i l).comap (BaseChange₃.down 𝒱.le) := by
  obtain ⟨g, s⟩ := 𝒱.exists_residue H
  have := 𝒜.isStalk.2.1
  have e : (upt _ b T).map (𝒜.ι.comp (lower _ b 𝒱.le)) = 𝒜.P := by rw [Univ.map_comp, universalPoint_map_lower]; rfl
  have k : (Point.mk (((residue _).comp 𝒱.f).comp (𝒜.ι.comp (lower _ b 𝒱.le)))).ker = ((z.comap 𝒜.ι).at 𝒱.le).ker :=
    Ideal.ext fun x => (residue_eq_zero_iff _).trans (SetLike.ext_iff.1 𝒱.centre _)
  have := (torus_ker (𝒜.ι.comp (lower _ b 𝒱.le)) (ι := algebraMap O _) (f := (residue _).comp 𝒱.f) (x := (𝒱.σ.δ.map (residue _)).map g)
    (by rw [e]; exact s.torus) (by rw [Univ.map_comp, e, ← maximalIdeal_eq_bot]; exact s.order) ⟨𝒱.fam.base, 𝒱.σ.deep, 𝒱.σ.large.l1⟩
    (k ▸ Ideal.span_le.2 (Set.insert_subset (Ideal.mem_comap (K := (z.comap 𝒜.ι).ker) (f := lower _ b 𝒱.le) |>.2
      (by rw [map_natCast]; exact h0 p_mem_I0)) (Set.range_subset_iff.2 fun i =>
        h0 (Ideal.subset_span (.inr ⟨i, congrArg (·.t i) (universalPoint_map_lower _ b 𝒱.le).symm⟩)))))).2.1
  rw [Point.characterRatioPrimes, Point.specialFibrePrime, k, show RingHom.ker ((𝒱.σ.δ.map (residue _)).map g) = 𝒱.σ.δ.centre from
    Ideal.ext fun x => (map_eq_zero g).trans (residue_eq_zero_iff _)] at this
  rw [← spots_at h0, this]; rfl

theorem χ_eq (h0 : I0 _ b S ≤ (z.comap 𝒜.ι).ker) {v i} (h : 𝒱.σ.coll v i ≤ maximalIdeal _) :
    ∀ g ∈ Dec v.1, (z.comap 𝒜.ι).pt.χ i g = (z.comap 𝒜.ι).pt.χ j.succ g := by
  have : T.Collides (T.ratios 𝒱.σ.δ.centre i j.succ) v.1.place := collides 𝒱.σ.eis_le h
  rw [ratios_eq 𝒱 H h0, BaseChange₃.collides_down, collides_spots h0] at this
  simpa using this

theorem dzeta_notMem {V i} (sp : (z.comap 𝒜.ι).Special V i j.succ) (spared : (z.comap 𝒜.ι).IsApartAtNewDeepPrimes T) {a : S.H}
    (suits : Suits (z.comap 𝒜.ι) a) (ne : j ≠ Fin.last n) :
    T.zetaDifferential (S.kummerClass a) ∉ T.ratios 𝒱.σ.δ.centre (Fin.last n).castSucc (Fin.last n).succ := by
  have link := sp.link (Fin.last n).castSucc (Fin.last n).succ rfl fun h => ne (Fin.succ_injective _ (congrArg Prod.snd h)).symm
  rw [ratios_eq 𝒱 H sp.le, BaseChange₃.dzeta_mem_down link.toIsZero _ (spared.spares sp.le Fin.castSucc_lt_succ.ne)
    (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full 𝒱.ready.large.toFull) suits.mem.1).1]
  obtain ⟨u, -, e⟩ := tripleAt_eq_dzeta sp.le 𝒱.ready.toOk (Fin.last n) (BaseChange₃.isSimple_of_isLink link)
  refine fun m => suits.ne ((e a suits.mem.1).trans (mul_eq_zero_of_right _ ?_))
  exact (Ideal.ker_quotient_lift (z.comap 𝒜.ι).f sp.le).ge m

end ArtinAllFields.EisensteinContinuation₃.ContinuationLifting
