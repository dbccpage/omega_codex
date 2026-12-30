import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Torus
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.BaseRing
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Frames
import Gln.ArtinConjecture.AllFields.Complexes.Transitions
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
namespace ArtinAllFields.EisensteinContinuation₃.CollisionDescent
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {w : F.Prime}
  {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']

theorem res_eq {x y : R} : residue R x = residue R y ↔ x - y ∈ maximalIdeal R := Ideal.Quotient.eq

theorem zeta_of_collides (large : T.Large) {𝔰 : Ideal (T.𝔸 O n)} [𝔰.IsPrime] (hp : T.eis O n ≤ 𝔰) (hw : w ∈ T.primes) {a c}
    (h : T.Collides (T.ratios 𝔰 a c) w.place) : T.zeta ∈ T.ratios 𝔰 a c := by
  obtain ⟨v, hv, d⟩ := BaseChange₃.exists_deep large.toFull
  exact BaseChange₃.zeta_mem_of_collides ⟨v, hv, d.1.not_mem_pPlaces⟩ (by rw [Ideal.mem_comap, map_natCast]; exact hp Fld.Lev.p_mem_eis) (T.mem_primes.1 hw) h

section
variable {𝒜 : Base O n b S} {f : 𝒜.A →+* R} {x : Pt O (T.Tor (n + 1)) R}

variable (𝒜) in
theorem locPt (le : S ≤ T) : IsLocPt b T 𝒜.P := let h := InitialPoints₂.isLocPt 𝒜; ⟨h.1.mono le, h.2, h.3⟩

variable (h : 𝒜.Sends f x)
include h

theorem p_max : (p : R) ∈ maximalIdeal R := map_natCast f p ▸ h.le (InitialPoints₂.p_mem 𝒜)

theorem residue_rt_eq_residue_frob (hw : w ∈ T.primes) (d : Deep w) (i) : residue R (rt x w i) = residue R (f (𝒜.P.χ i (frob w))) :=
  res_eq.2 (h.order w hw d i)

theorem sends_map (g : R →+* R') [IsLocalHom g] : 𝒜.Sends (g.comp f) (x.map g) :=
  ⟨fun _ m => (mem_max g).2 (h.le m), h.torus.map g, fun w hw d i => by
    have := (mem_max g).2 (h.order w hw d i); rwa [map_sub] at this⟩

theorem dict (ok : Ok n b T) (φ : Y n b T →+* 𝒜.A) [IsLocalHom φ] (e : (upt n b T).map φ = 𝒜.P) {y : Point (Y n b T)}
    (hy : y.ker = ((maximalIdeal R).comap f).comap φ) : T.eis O _ ≤ x.centre ∧ T.ratios x.centre = y.characterRatioPrimes ∧
      ∀ I, T.IsFamily I ∧ T.famIdeal O I ≤ x.centre ↔ y.Contributes I := by
  have k : (Point.mk (((residue R).comp f).comp φ)).ker = y.ker := hy ▸ Ideal.ext fun _ => residue_eq_zero_iff _
  have := torus_ker φ (f := (residue R).comp f) (ι := algebraMap O _) (x := x.map (residue R)) (by rw [e]; exact h.torus.map _)
    (fun w hw d i => by have := residue_rt_eq_residue_frob h hw d i; rw [← e] at this; exact sub_eq_zero.2 this) ok (by
      rw [k, hy]
      refine le_trans (Ideal.span_le.2 ?_) (Ideal.comap_mono h.le)
      rintro _ (rfl | ⟨i, rfl⟩)
      · simpa using InitialPoints₂.p_mem 𝒜
      · have := InitialPoints₂.t_mem 𝒜 i; rwa [← e] at this)
  rw [show RingHom.ker (x.map (residue R)) = x.centre from Ideal.ext fun _ => residue_eq_zero_iff _] at this
  simpa only [Point.characterRatioPrimes, Point.Contributes, Point.specialFibrePrime, k] using this

variable (le : S ≤ T) (deep : T.IsDeep)
include le deep

theorem chr_res (i) {a g} (e : T.art a = T.toCl g) : residue R (x.chr (T.emb i a)) = residue R (f (𝒜.P.χ i g)) :=
  chr_sum (f := (residue R).comp f) (locPt 𝒜 le) deep (fun j => (residue_eq_zero_iff _).2 (h.le (InitialPoints₂.t_mem 𝒜 j))) (h.torus.map _)
    (fun _ => residue_rt_eq_residue_frob h) i e

theorem collides_iff (hU : T.HasSplitArtinAndInjectiveUnits) {a c} :
    T.Collides (T.ratios x.centre a c) w.place ↔ ∀ g ∈ Dec w, residue R (f (𝒜.P.χ a g)) = residue R (f (𝒜.P.χ c g)) := by
  refine forall₂_congr fun g _ => ?_
  rw [← chr_res h le deep a (hU.artin_section _), ← chr_res h le deep c (hU.artin_section _)]
  change (x.pull (T.glob a / T.glob c)).zp _ ∈ maximalIdeal R ↔ _
  rw [map_sub, map_one, ← Pt.coe_chr, Pt.character_padicIntPoint, Pt.chr_pull, Fld.Lev.Sd.glob_div, map_div, res_eq,
    ← Ideal.mul_unit_mem_iff_mem _ (x.chr (T.emb c (T.sec (T.toCl g)))).isUnit, sub_mul, one_mul, ← Units.val_mul, div_mul_cancel]

theorem collides_of (hU : T.HasSplitArtinAndInjectiveUnits) (hw : w ∈ T.primes) (d : Deep w) {a c} (u : ¬ IsUnit (f (𝒜.P.χ a (frob w)) - f (𝒜.P.χ c (frob w)))) :
    T.Collides (T.ratios x.centre a c) w.place := (collides_iff h le deep hU).2 fun g hg => by
  simp only [← chr_res h le deep _ (T.artin_loc (T.mem_primes.1 hw) g hg)]
  exact congrArg Units.val (chr_loc_eq_of_rt_eq (locPt 𝒜 le) (h.torus.map (residue R)) hw d
    (by rw [torusCoordinate_map, torusCoordinate_map, residue_rt_eq_residue_frob h hw d, residue_rt_eq_residue_frob h hw d]; exact res_eq.2 u) hg)

theorem sep_of_seed (large : T.Large) (hU : T.HasSplitArtinAndInjectiveUnits) (seed : T.IsSeedPt x.centre) (hw : w ∈ T.primes) (d : Deep w) : (𝒜.P.map f).Sep w := by
  have key (a c) (lt : a < c) : IsUnit (f (𝒜.P.χ a (frob w)) - f (𝒜.P.χ c (frob w))) := by_contra fun u => by
    have co := collides_of h le deep hU hw d u
    obtain ⟨i, -, link, only⟩ := seed.seed c (by omega)
    obtain rfl := only a lt (zeta_of_collides large seed.eis_le hw co)
    exact link.free _ (T.mem_primes.1 hw) co
  exact fun a c ne => ne.lt_or_gt.elim (key a c) fun lt => IsUnit.sub_iff.1 (key c a lt)

theorem IU_le_comap_of_t_mem (sep : ∀ w ∈ T.primes, Deep w → (𝒜.P.map f).Sep w) {j : Fin n} {J : Ideal R} (hJ : ∀ l ≥ j, f (𝒜.P.t l) ∈ J) {i}
    (hi : j.succ ≤ i) : T.GlobalCharacterIdeal O i ≤ J.comap x := by
  rw [← Ideal.mk_ker (I := J)]
  refine (Fld.Lev.IU_le_ker_iff (x := x.map (Ideal.Quotient.mk J))).2 fun a ha => ?_
  have cut (m : ℕ) (hm : j < m) : (x.map (Ideal.Quotient.mk J)).chr (fun i => if m ≤ i then a else 1) = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := m) (by omega)
    by_cases k : m < n
    · obtain ⟨γ, e, -⟩ := (locPt 𝒜 le).torus_cut deep h.torus (fun j => h.le (InitialPoints₂.t_mem 𝒜 j)) h.order ⟨m, k⟩ ha fun w d => .inr (sep w w.2 d)
      have := J.mul_mem_right γ (hJ ⟨m, k⟩ (Nat.le_of_lt_succ hm))
      rw [← e] at this
      exact Units.ext (Ideal.Quotient.eq.2 this)
    · exact (congrArg _ (funext fun i => if_neg (by omega))).trans (map_one _)
  rw [← mul_one (Pt.chr _ _)]
  nth_rw 1 [← cut (i + 1) (Nat.lt_succ_of_lt hi), ← cut i hi, ← map_mul]
  congr 1; funext l
  rw [Pi.mul_apply, Fld.Lev.Sd.emb_apply]
  split_ifs <;> first | omega | simp
end

variable {𝒜 : Base O (n + 1) b S} {f : 𝒜.A →+* R}

theorem eq_succ_of_not_isUnit_frob_sub {x : Pt O (T.Tor (n + 2)) R} (h : 𝒜.Sends f x) (le : S ≤ T) (hU : T.HasSplitArtinAndInjectiveUnits) (σ : Spot Th T j)
    (e : x.centre = σ.δ.centre) (hw : w ∈ T.primes) (d : Deep w) {a c} (lt : a < c)
    (u : ¬ IsUnit (f (𝒜.P.χ a (frob w)) - f (𝒜.P.χ c (frob w)))) : c = j.succ := by
  have co := collides_of h le σ.deep hU hw d u
  rw [e] at co
  by_contra ne
  obtain k | k := (Nat.succ_le_of_lt lt).eq_or_lt
  · exact (σ.sp1.link a c k ne).free _ (T.mem_primes.1 hw) co
  · exact σ.sp1.zeta a c k ne (zeta_of_collides σ.large σ.eis_le hw co)

theorem ker_ρ_le {σ : Spot Th T j} {e : σ.Seed} {k : e.X →+* R} [IsLocalHom k] (h : 𝒜.Sends f ((σ.δ.map e.φ).map k)) (le : S ≤ T)
    (hU : T.HasSplitArtinAndInjectiveUnits) {J : Ideal R} (hJ : ∀ l ≥ j, f (𝒜.P.t l) ∈ J) : RingHom.ker e.ρ ≤ J.comap k := by
  have key {i} := IU_le_comap_of_t_mem (i := i) h le σ.deep
    (fun _ => sep_of_seed h le σ.deep σ.large hU (by rw [Pt.centre_map]; exact e.sheet.on.near.seed)) hJ
  rw [e.ker, Ideal.map_le_iff_le_comap]
  exact sup_le (Ideal.map_le_iff_le_comap.2 (key le_rfl)) (Ideal.map_le_iff_le_comap.2 (iSup₂_le fun i l => key l.le))

structure Hull (f : 𝒜.A →+* R) (c : R →+* R') : Prop where
  last : f (𝒜.P.t (Fin.last n)) = 0
  coord : IsCoord (Matrix.vecCons (p : R) (f ∘ Fin.init 𝒜.P.t))
  max : (𝒜.AugmentationIdealModP.map f).map c = maximalIdeal R'
  comap_pow : ∀ i : ℕ, (maximalIdeal R' ^ i).comap c = 𝒜.AugmentationIdealModP.map f ^ i
  dense : ∀ r, RegAt c (maximalIdeal R') (𝒜.AugmentationIdealModP.map f) r

theorem range_t (last : f (𝒜.P.t (Fin.last n)) = 0) :
    insert (p : R) (Set.range (f ∘ 𝒜.P.t)) = insert 0 (Set.range (Matrix.vecCons (p : R) (f ∘ Fin.init 𝒜.P.t))) := by
  rw [Matrix.range_cons]
  ext x
  simp [Fin.exists_fin_succ', last, Fin.init]
  tauto

theorem map_I0 (last : f (𝒜.P.t (Fin.last n)) = 0) : 𝒜.AugmentationIdealModP.map f = ideal (Matrix.vecCons (p : R) (f ∘ Fin.init 𝒜.P.t)) := by
  rw [ideal, ← Ideal.span_insert_zero, ← range_t last, InitialPoints₂.I0_eq, Ideal.map_span]
  simp [Set.image_insert_eq, Set.range_comp]

namespace Hull
variable {c : R →+* R'} (h : Hull f c)
include h

theorem comap : (maximalIdeal R').comap c = 𝒜.AugmentationIdealModP.map f := by simpa using h.comap_pow 1

theorem map_le (s : Set _) : (Ideal.span (f ∘ 𝒜.P.t '' s)).map c ≤ maximalIdeal R' :=
  h.max ▸ Ideal.map_mono (Ideal.span_le.2 (Set.image_subset_iff.2 fun i _ => Ideal.mem_map_of_mem _ (InitialPoints₂.t_mem 𝒜 i)))

theorem le_max (s : Set _) : Ideal.span (f ∘ 𝒜.P.t '' s) ≤ maximalIdeal R :=
  fun _ m u => h.map_le s (Ideal.mem_map_of_mem _ m) (u.map c)

theorem back {s : Set R} (sub : s ⊆ insert (p : R) (Set.range (f ∘ 𝒜.P.t))) : ((Ideal.span s).map c).comap c = Ideal.span s := by
  have := h.coord.1
  have : (𝒜.AugmentationIdealModP.map f).IsPrime := h.comap ▸ inferInstance
  rw [range_t h.last, ← Set.diff_singleton_subset_iff] at sub
  rw [← Ideal.span_sdiff_singleton_zero]
  refine comap_map_of_dense h.comap_pow h.dense ?_ (map_I0 h.last ▸ Ideal.span_mono sub)
  rw [← Set.image_preimage_eq_of_subset sub]
  exact Box.frame_prime h.coord.isFrame _

theorem back_t (s : Set _) : ((Ideal.span (f ∘ 𝒜.P.t '' s)).map c).comap c = Ideal.span (f ∘ 𝒜.P.t '' s) :=
  h.back ((Set.image_subset_range ..).trans (Set.subset_insert ..))

theorem inj : Function.Injective c := (RingHom.injective_iff_ker_eq_bot c).2 (by simpa [RingHom.ker] using h.back_t ∅)

theorem inj_t (s : Set _) : Function.Injective (Ideal.quotientMap ((Ideal.span (f ∘ 𝒜.P.t '' s)).map c) c Ideal.le_comap_map) :=
  Ideal.quotientMap_injective' (h.back_t s).le
end Hull

end ArtinAllFields.EisensteinContinuation₃.CollisionDescent
