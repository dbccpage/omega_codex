import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Basic
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.DoubleCover
import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension.Wild
namespace ArtinAllFields.EisensteinContinuation₃.CollisionDescent
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {w : F.Prime}
  {𝒜 : Base O (n + 1) b S} {z : Point 𝒜.A} (𝒱 : View (Th := Th) T j 𝒜 z.ker) {i : Fin (n + 2)}

theorem tor_ext {M : Type} [CommGroup M] {χ χ' : T.Tor n →* M}
    (h : ∀ i, ∀ w ∈ T.primes, ∀ g ∈ Dec w, χ (T.emb i (T.loc w.place g)) = χ' (T.emb i (T.loc w.place g))) : χ = χ' := by
  refine MonoidHom.functions_ext _ _ _ fun i a => ?_
  change χ (T.emb i a) = χ' (T.emb i a)
  obtain ⟨g, hg, rfl⟩ := T.exists_prod_loc a
  simp only [map_prod]
  exact Finset.prod_congr rfl fun v _ => h i v v.2 ⟨g v, (hg v).2⟩ (hg v).1

include 𝒱 in
theorem ok : Ok (n + 1) b T := ⟨𝒱.ready.base, 𝒱.σ.deep, 𝒱.σ.large.l1⟩

theorem ratios_eq : T.ratios 𝒱.σ.δ.centre = ((z.comap 𝒜.ι).at 𝒱.le).characterRatioPrimes ∧
    ∀ I, T.IsFamily I ∧ T.famIdeal O I ≤ 𝒱.σ.δ.centre ↔ ((z.comap 𝒜.ι).at 𝒱.le).Contributes I := by
  obtain ⟨g, _, -, s⟩ := exists_closed 𝒱
  have := (dict s (ok 𝒱) (𝒜.ι.comp (lower _ b 𝒱.le)) (congrArg (GPt.map · 𝒜.ι) (universalPoint_map_lower _ b 𝒱.le)) (y := (z.comap 𝒜.ι).at 𝒱.le)
    (by rw [← Ideal.comap_comap 𝒱.f, maximalIdeal_comap, 𝒱.centre]; rfl)).2
  rwa [Pt.centre_map, Pt.centre_map] at this

theorem χ_ne (y : Point (Y n b T)) (i g) : y.pt.χ i g ≠ 0 := by
  have := (isLocPt_universalPoint n b T).mem (.y g i i)
  rw [show (b.o n _).coord (.y g i i) = (1 : Y n b T) from Matrix.one_apply_eq i] at this
  exact ((isUnit_of_mem_nonunits_one_sub_self _ (mt IsUnit.sub_iff.1 this)).map y.f).ne_zero

theorem only_of_mild {y : Point (Y n b T)} {V i k} (sp : y.Mild V i k) (hw : w ∈ T.primes) {a c} (lt : a < c)
    (h : ∀ g ∈ Dec w, y.pt.χ a g = y.pt.χ c g) : w ∈ V ∧ a = i ∧ c = k := by
  have m : w ∈ V := by_contra fun m => lt.ne <| Finset.singleton_injective <|
    sp.apart w hw m {a} {c} rfl fun g hg _ => by simpa [δ_eq_χ sp.le] using h g hg
  obtain ⟨r, hr⟩ := ((sp.collides w m).2 (rootVec a c)).1 fun g hg _ => by
    simp only [δ_eq_χ sp.le]
    rw [Count.prod_rootVec fun _ => χ_ne y _ g, h g hg, div_self (χ_ne y _ g)]
  have x := congrFun hr a
  have y := congrFun hr c
  have := sp.lt
  simp only [rootVec, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, lt.ne, lt.ne', if_true, if_false] at x y
  refine ⟨m, ?_⟩
  split_ifs at x y <;> omega

variable (hU : T.HasSplitArtinAndInjectiveUnits)
include hU

theorem exists_sp2 {v : T.primes} (sp : ((z.comap 𝒜.ι).at 𝒱.le).Special {v.1} i j.succ)
    (coll : ∀ g ∈ Dec v.1, (z.comap 𝒜.ι).pt.χ i g = (z.comap 𝒜.ι).pt.χ j.succ g) : ∃ s, 𝒱.σ.IsReflectionTransition v i s := by
  obtain ⟨g, _, -, h⟩ := exists_closed 𝒱
  have key : ((𝒱.σ.δ.map 𝒱.σ.π).map g).pull (T.perm v (Equiv.swap i j.succ)) = (𝒱.σ.δ.map 𝒱.σ.π).map g := by
    generalize (𝒱.σ.δ.map 𝒱.σ.π).map g = x at h
    have : x.chr.comp (T.perm v (Equiv.swap i j.succ)).toMonoidHom = x.chr := tor_ext fun a w hw γ hγ => by
      refine (congrArg x.chr (perm_loc ..)).trans (Units.ext ((residue _).injective ?_))
      simp only [chr_res h 𝒱.le 𝒱.σ.deep _ (T.artin_loc (T.mem_primes.1 hw) γ hγ)]
      refine congrArg _ ((res_iff 𝒱).2 ?_)
      split_ifs with e
      exacts [Equiv.apply_swap_eq_self (v := fun a => z.f (𝒜.P.χ a γ)) (coll γ (e ▸ hγ)) a, rfl]
    exact (x.pull_congr (ψ := .id _) (DFunLike.congr_fun this)).trans x.pull_id
  have : CharP (ResidueField 𝒱.σ.B) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    simpa only [map_natCast] using (residue_eq_zero_iff _).2 (Ideal.mem_comap.1 (𝒱.σ.eis_le Fld.Lev.p_mem_eis)))
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := Stalk.lift 𝒱.σ.stalk.etale residue_surjective (𝒱.σ.δ.pull (T.perm v (Equiv.swap i j.succ))) (residue _)
    (RingHom.ext fun μ => (ResidueField.lift (g.comp 𝒱.σ.π)).injective (RingHom.congr_fun key μ).symm)
  obtain ⟨r, fam⟩ := ratios_eq 𝒱
  refine ⟨s, sp.lt, s1, fun x => res_eq.1 (RingHom.congr_fun s2 x), fun w a c lt co => ?_, fun I a c => ?_, fun η m k => ?_, _, 𝒱.ready.base⟩
  · rw [r, collides_spots sp.le, F.prime_place] at co
    simpa using only_of_mild sp.toMild w.2 lt co
  · simpa using sp.families I ((fam I).1 ⟨a, c⟩)
  · exact sp.l1 η m fun w hw => k w.place (T.mem_primes.1 (Finset.mem_sdiff.1 hw).1) (by simpa using (Finset.mem_sdiff.1 hw).2)

open Polynomial in
theorem exists_inv {v s} (sp : 𝒱.σ.IsReflectionTransition v i s) {x : 𝒱.σ.B} (inv : s x = x) : ∃ w, 𝒱.c w = 𝒱.k (𝒱.e.φ x) := by
  have only {w} (hw : w ∈ T.primes) (d : Deep w) {a c} (ne : a ≠ c) (u : ¬ IsUnit (𝒱.f (𝒜.P.χ a (frob w)) - 𝒱.f (𝒜.P.χ c (frob w)))) :
      w = v ∧ (a = i ∧ c = j.succ ∨ c = i ∧ a = j.succ) := by
    obtain ⟨g, _, -, h⟩ := exists_closed 𝒱
    have key {a c} (lt : a < c) (u : ¬ IsUnit (𝒱.f (𝒜.P.χ a (frob w)) - 𝒱.f (𝒜.P.χ c (frob w)))) := sp.only ⟨w, hw⟩ a c lt (by
      have := collides_of h 𝒱.le 𝒱.σ.deep hU hw d (a := a) (c := c) fun k => u (.of_map (residue _) _ k)
      rwa [Pt.centre_map, Pt.centre_map] at this)
    obtain lt | lt := ne.lt_or_gt
    exacts [(key lt u).imp (congrArg Subtype.val) .inl, (key lt (mt IsUnit.sub_iff.1 u)).imp (congrArg Subtype.val) .inr]
  by_cases co : Deep v.1 ∧ ¬ IsUnit (𝒱.f (𝒜.P.χ j.succ (frob v.1)) - 𝒱.f (𝒜.P.χ i (frob v.1)))
  swap
  · obtain ⟨g, -, -, e⟩ := exists_hom 𝒱 fun w hw d a c ne => by_contra fun u => by
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := only hw d ne u
      exacts [co ⟨d, mt IsUnit.sub_iff.1 u⟩, co ⟨d, u⟩]
    exact ⟨_, (e x).1⟩
  have pt := locPt 𝒜 𝒱.le
  have mem (w) (hw : w ∈ T.primes) (d : Deep w) (a) (k : w = v → a ≠ i ∧ a ≠ j.succ) :=
    exists_c_eq_rt_of_simple_eigenvalue 𝒱 hw d (a := a) fun c ne => by_contra fun u =>
      let ⟨e, o⟩ := only hw d ne.symm u; o.elim (fun o => (k e).1 o.1) fun o => (k e).2 o.2
  have pW : (p : 𝒱.W) ∈ maximalIdeal _ := 𝒱.coord.2.1 0
  have two : IsUnit (2 : 𝒱.W) := by
    obtain ⟨m, e⟩ := (Fact.out : p.Prime).odd_of_ne_two F.odd
    have e := congrArg (Nat.cast (R := 𝒱.W)) e
    exact isUnit_of_dvd_unit ⟨-m, by rw [e]; push_cast; ring⟩ (isUnit_one_sub_self_of_mem_nonunits _ pW)
  obtain ⟨𝒟, y, hy, ey⟩ := exists_double_roots two (hull 𝒱).inj (χ := fun a => 𝒱.f (𝒜.P.χ a (frob v.1))) (residue_rt_eq_residue_frob 𝒱.sends v.2 co.1) sp.lt.ne co.2
    (fun a h k => mem v v.2 co.1 a fun _ => ⟨h, k⟩) ((Polynomial.map_map 𝒱.f 𝒱.c _).trans (roots pt 𝒱.sends.torus v.2 co.1))
  choose! r hr using fun w hw d (k : w ≠ v.1) a => mem w hw d a (absurd · k)
  obtain ⟨ξ, t, e, hξ⟩ := torus_lift (ι := algebraMap O _) (f := 𝒟.i.comp 𝒱.f) (g := 𝒟.c') (y := (𝒱.σ.δ.map 𝒱.e.φ).map 𝒱.k) pt 𝒱.σ.deep
    (by rw [← RingHom.comp_assoc, show 𝒟.c'.comp 𝒟.i = 𝒱.c from RingHom.ext 𝒟.comm]; exact 𝒱.sends.torus)
    (fun w a => if w = v then y a else 𝒟.i (r w a))
    (fun w hw d => by
      rw [← Polynomial.map_map]
      split_ifs with k
      · rwa [k]
      have : (𝒜.P.mat (frob w)).charpoly.map 𝒱.f = ∏ a, (X - Polynomial.C (r w a)) := map_injective _ (hull 𝒱).inj (by
        simp [Polynomial.map_map, roots pt 𝒱.sends.torus hw d, Polynomial.map_prod, hr w hw d k])
      simp [this, Polynomial.map_prod])
    fun w hw d a => by
      split_ifs with k
      exacts [k ▸ (hy a).1, (𝒟.comm _).trans (hr w hw d k a)]
  have flip := torus_ext (x := ξ.map 𝒟.τ) pt 𝒱.σ.deep
    ((show 𝒟.τ.comp (𝒟.i.comp 𝒱.f) = 𝒟.i.comp 𝒱.f from RingHom.ext fun _ => (𝒟.fix _).2 ⟨_, rfl⟩) ▸ t.map 𝒟.τ)
    (torus_perm pt t co.1 (Equiv.swap i j.succ)) fun w hw d a => by
      rw [torusCoordinate_map, hξ w hw d, rt, Pt.chr_pull, perm_loc, ← rt, hξ w hw d]
      split_ifs
      exacts [(hy a).2, (𝒟.fix _).2 ⟨_, rfl⟩]
  have near (x) : 𝒱.k.comp 𝒱.e.φ x - 𝒟.c' (𝒟.i (ext 𝒱 x)) ∈ maximalIdeal _ := by rw [𝒟.comm]; exact ext_max 𝒱 x
  obtain ⟨g, rfl, hg⟩ := lift_through 𝒱.σ.stalk.etale 𝒟.c' _ complete (p_max 𝒱.sends) (𝒱.k.comp 𝒱.e.φ) ξ e fun x => ⟨_, near x⟩
  have : IsLocalHom g := ⟨fun x u => ext_local 𝒱 <| .of_map 𝒟.i _ <| by
    have := near x
    rw [← hg, RingHom.comp_apply, ← map_sub] at this
    rwa [← residue_ne_zero_iff_isUnit, ← (res_eq (x := g x)).2 fun u => this (u.map _), residue_ne_zero_iff_isUnit]⟩
  have eq : 𝒟.τ.comp g = g.comp s := 𝒱.σ.stalk.etale.ext (maximalIdeal _) (Ideal.le_radical (map_natCast 𝒟.i p ▸ (mem_max 𝒟.i).2 pW))
    (flip.trans (congrArg g.comp sp.map).symm) fun x => by
      simpa only [map_sub, sub_sub_sub_cancel_right, RingHom.comp_apply] using sub_mem (𝒟.res (g x)) ((mem_max g).2 (sp.res x))
  obtain ⟨w, hw⟩ := (𝒟.fix (g x)).1 ((RingHom.congr_fun eq x).trans (congrArg g inv))
  exact ⟨w, by rw [← 𝒟.comm, hw]; exact RingHom.congr_fun hg x⟩

end ArtinAllFields.EisensteinContinuation₃.CollisionDescent
