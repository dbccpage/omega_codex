import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Maps
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
namespace ArtinAllFields.EisensteinContinuation₃.CollisionDescent
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {w : F.Prime}
  {𝒜 : Base O (n + 1) b S} {z : Ideal 𝒜.A} (𝒱 : View (Th := Th) T j 𝒜 z) {y : Ideal 𝒱.W}

theorem hull : Hull 𝒱.f 𝒱.c := ⟨by obtain ⟨g, e, -⟩ := 𝒱.stalk; simp [← e], 𝒱.coord, 𝒱.max, 𝒱.comap_pow, 𝒱.dense⟩

theorem back_𝔱 : (𝒱.𝔱.map 𝒱.c).comap 𝒱.c = 𝒱.𝔱 := by
  rw [View.𝔱, ← Ideal.span_insert]; exact (hull 𝒱).back (Set.insert_subset_insert (Set.image_subset_range ..))

theorem p_mem_𝔱 : (p : 𝒱.C) ∈ 𝒱.𝔱.map 𝒱.c :=
  map_natCast 𝒱.c p ▸ Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

noncomputable def ext (x : 𝒱.σ.B) : 𝒱.W := (Ideal.Quotient.mk_surjective (𝒱.ω (𝒱.σ.π x))).choose

theorem ext_spec (x) : 𝒱.ω (𝒱.σ.π x) = Ideal.Quotient.mk _ (ext 𝒱 x) := (Ideal.Quotient.mk_surjective (𝒱.ω (𝒱.σ.π x))).choose_spec.symm

theorem ext_max (x) : 𝒱.k (𝒱.e.φ x) - 𝒱.c (ext 𝒱 x) ∈ maximalIdeal 𝒱.C := (hull 𝒱).map_le _ (𝒱.comm _ _ (ext_spec 𝒱 x))
theorem ext_𝔱 (x) : 𝒱.k (𝒱.e.φ x) - 𝒱.c (ext 𝒱 x) ∈ 𝒱.𝔱.map 𝒱.c := Ideal.map_mono le_sup_right (𝒱.comm _ _ (ext_spec 𝒱 x))

theorem mk_eq {x w} (h : 𝒱.c w = 𝒱.k (𝒱.e.φ x)) : Ideal.Quotient.mk _ w = 𝒱.ω (𝒱.σ.π x) := by
  rw [ext_spec, Ideal.Quotient.eq, ← (hull 𝒱).back_t, Ideal.mem_comap, map_sub, h]
  exact 𝒱.comm _ _ (ext_spec 𝒱 x)

theorem mem_image (le : Ideal.span (𝒱.f ∘ 𝒜.P.t '' Set.Ici j) ≤ y) {x} : 𝒱.σ.π x ∈ 𝒱.image y ↔ ext 𝒱 x ∈ y := by
  rw [View.image, Ideal.mem_comap, ext_spec, Ideal.mem_quotient_iff_mem le]

theorem exists_pt {R : Type} [CommRing R] (r : 𝒱.W →+* R) (le : Ideal.span (𝒱.f ∘ 𝒜.P.t '' Set.Ici j) ≤ RingHom.ker r) :
    ∃ g : 𝒱.σ.Λ →+* R, (∀ x, g (𝒱.σ.π x) = r (ext 𝒱 x)) ∧ 𝒜.P.ToTorus b T (algebraMap O _) (r.comp 𝒱.f) ((𝒱.σ.δ.map 𝒱.σ.π).map g) := by
  have : 𝒜.P.ToTorus b T (algebraMap O _) ((Ideal.Quotient.mk _).comp 𝒱.f) ((𝒱.σ.δ.map 𝒱.σ.π).map 𝒱.ω) := by
    refine torus_of_map (locPt 𝒜 𝒱.le) 𝒱.σ.deep ((hull 𝒱).inj_t _)
      ((congrArg _ (RingHom.ext fun a => ?_)).mp (𝒱.sends.torus.map (Ideal.Quotient.mk _)))
    simp only [Pt.map_apply, ext_spec]
    exact Ideal.Quotient.eq.2 (𝒱.comm _ _ (ext_spec 𝒱 _))
  exact ⟨(Ideal.Quotient.lift _ r le).comp 𝒱.ω, fun x => congrArg (Ideal.Quotient.lift _ r le) (ext_spec 𝒱 x), this.map (Ideal.Quotient.lift _ r le)⟩

scoped instance π_local (σ : Spot Th T j) : IsLocalHom σ.π := .of_surjective _ σ.onto

theorem ext_local {x} (h : IsUnit (ext 𝒱 x)) : IsUnit x := .of_map 𝒱.σ.π _ (.of_map 𝒱.ω _ (ext_spec 𝒱 x ▸ h.map _))

theorem I0_le : 𝒜.AugmentationIdealModP ≤ (maximalIdeal 𝒱.W).comap 𝒱.f := fun _ m u => 𝒱.sends.le m (u.map 𝒱.c)

theorem exists_closed : ∃ g : 𝒱.σ.Λ →+* ResidueField 𝒱.W, IsLocalHom g ∧ (∀ x, g (𝒱.σ.π x) = residue _ (ext 𝒱 x)) ∧
    𝒜.Sends ((residue _).comp 𝒱.f) ((𝒱.σ.δ.map 𝒱.σ.π).map g) := by
  obtain ⟨g, e, t⟩ := exists_pt 𝒱 (residue _) (((hull 𝒱).le_max _).trans ker_residue.ge)
  refine ⟨g, ⟨𝒱.σ.onto.forall.2 fun x u => (ext_local 𝒱 (.of_map (residue _) _ (e x ▸ u))).map _⟩, e,
    fun _ m => (mem_max (residue _)).2 (I0_le 𝒱 m), t, fun w hw d i => ?_⟩
  rw [Pt.coe_chr_map, Pt.coe_chr_map, e, GPt.χ_map, RingHom.comp_apply, ← map_sub, mem_max]
  exact fun u => res_eq.1 ((res_eq.2 (ext_max 𝒱 _)).symm.trans (residue_rt_eq_residue_frob 𝒱.sends hw d i)) (map_sub 𝒱.c .. ▸ u.map 𝒱.c)

theorem image_I0 : 𝒱.image (𝒜.AugmentationIdealModP.map 𝒱.f) = (maximalIdeal 𝒱.e.D).comap 𝒱.e.ψ := Ideal.ext <| 𝒱.σ.onto.forall.2 fun x => by
  have := IsLocalHom.of_surjective _ 𝒱.e.onto
  rw [← (hull 𝒱).comap, mem_image 𝒱 (Ideal.map_le_iff_le_comap.1 ((hull 𝒱).map_le _)), Ideal.mem_comap, Ideal.mem_comap, ← 𝒱.e.comm,
    mem_max 𝒱.e.ρ, ← mem_max 𝒱.k, ← residue_eq_zero_iff, ← residue_eq_zero_iff, res_eq.2 (ext_max 𝒱 x)]

theorem exists_c_eq_rt_of_simple_eigenvalue (hw : w ∈ T.primes) (d : Deep w) {a} (h : ∀ c ≠ a, IsUnit (𝒱.f (𝒜.P.χ a (frob w)) - 𝒱.f (𝒜.P.χ c (frob w)))) :
    ∃ r, 𝒱.c r = rt ((𝒱.σ.δ.map 𝒱.e.φ).map 𝒱.k) w a :=
  root_mem 𝒱.c (χ := fun a => 𝒱.f (𝒜.P.χ a (frob w))) (residue_rt_eq_residue_frob 𝒱.sends hw d) (fun c k => .inl (h c k)) (Finset.mem_univ a)
    ((Polynomial.map_map 𝒱.f 𝒱.c _).trans (roots (locPt 𝒜 𝒱.le) 𝒱.sends.torus hw d))

theorem exists_hom (sep : ∀ w ∈ T.primes, Deep w → (𝒜.P.map 𝒱.f).Sep w) : ∃ g : 𝒱.σ.B →+* 𝒱.W, IsLocalHom g ∧
    𝒜.Sends 𝒱.f (𝒱.σ.δ.map g) ∧ ∀ x, 𝒱.c (g x) = 𝒱.k (𝒱.e.φ x) ∧ Ideal.Quotient.mk _ (g x) = 𝒱.ω (𝒱.σ.π x) := by
  obtain ⟨g, e⟩ := stalk_inj (k := 𝒱.k.comp 𝒱.e.φ) (locPt 𝒜 𝒱.le) 𝒱.σ.deep (p_max 𝒱.sends) (hull 𝒱).inj 𝒱.σ.stalk.etale 𝒱.sends.torus
    (fun w hw d i => exists_c_eq_rt_of_simple_eigenvalue 𝒱 hw d fun _ k => sep w hw d k.symm) fun x => ⟨_, ext_max 𝒱 x⟩
  have e' (x) : 𝒱.c (g x) = 𝒱.k (𝒱.e.φ x) := RingHom.congr_fun e x
  have s := 𝒱.sends
  rw [Pt.map_map, ← e] at s
  exact ⟨g, ⟨fun x u => .of_map 𝒱.σ.π _ (.of_map 𝒱.ω _ (mk_eq 𝒱 (e' x) ▸ u.map _))⟩,
    ⟨I0_le 𝒱, torus_of_map (locPt 𝒜 𝒱.le) 𝒱.σ.deep (hull 𝒱).inj s.torus,
      fun w hw d i u => s.order w hw d i (by have := u.map 𝒱.c; rwa [map_sub] at this)⟩, fun x => ⟨e' x, mk_eq 𝒱 (e' x)⟩⟩

theorem res_iff {z : Point 𝒜.A} (𝒱 : View (Th := Th) T j 𝒜 z.ker) {x y} : residue _ (𝒱.f x) = residue _ (𝒱.f y) ↔ z.f x = z.f y := by
  rw [res_eq, ← map_sub, ← Ideal.mem_comap, 𝒱.centre, Point.mem_ker, map_sub, sub_eq_zero]

variable (hU : T.HasSplitArtinAndInjectiveUnits)
include hU

theorem ker_ρ : RingHom.ker 𝒱.e.ρ ≤ ((Ideal.span (𝒱.f ∘ 𝒜.P.t '' Set.Ici j)).map 𝒱.c).comap 𝒱.k :=
  ker_ρ_le 𝒱.sends 𝒱.le hU fun l h => Ideal.mem_map_of_mem 𝒱.c (Ideal.subset_span ⟨l, h, rfl⟩)

theorem 𝔪_le : 𝒱.e.𝔪 ≤ (𝒱.𝔱.map 𝒱.c).comap 𝒱.k := by
  rw [Spot.Seed.𝔪, ← map_natCast 𝒱.e.ρ, ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective _ 𝒱.e.onto]
  exact sup_le (by simpa using p_mem_𝔱 𝒱) fun _ m => Ideal.map_mono le_sup_right (ker_ρ 𝒱 hU m)

theorem 𝔢_le : 𝒱.e.𝔢 ≤ 𝒱.image 𝒱.𝔱 := 𝒱.σ.onto.forall.2 fun x m =>
  (mem_image 𝒱 le_sup_right).2 <| (back_𝔱 𝒱).le <| (Submodule.sub_mem_iff_right (𝒱.𝔱.map 𝒱.c)
    (𝔪_le 𝒱 hU (show 𝒱.e.ρ (𝒱.e.φ x) ∈ Ideal.span _ from 𝒱.e.comm x ▸ m))).1 (ext_𝔱 𝒱 x)

variable [y.IsPrime] (le : 𝒱.𝔱 ≤ y) (free : 𝒱.σ.NoDeep (𝒱.image y))
include le free

open Polynomial in
theorem regularLocalRings_rt (hw : w ∈ T.primes) (d : Deep w) (a) : 𝒱.Reg y (𝒱.e.φ (rt 𝒱.σ.δ w a)) := by
  have pt := locPt 𝒜 𝒱.le
  obtain ⟨g, e, t⟩ := exists_pt 𝒱 (Ideal.Quotient.mk y) ((le_sup_right.trans le).trans Ideal.mk_ker.ge)
  have iff (u v) : g (𝒱.σ.π u) = g (𝒱.σ.π v) ↔ ext 𝒱 (u - v) ∈ y := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, e, Ideal.Quotient.eq_zero_iff_mem]
  have inj : Function.Injective (rt ((𝒱.σ.δ.map 𝒱.σ.π).map g) w) := .of_lt_imp_ne fun a c lt eq => by
    obtain ⟨g', _, e', s⟩ := exists_closed 𝒱
    obtain rfl := eq_succ_of_not_isUnit_frob_sub s 𝒱.le hU 𝒱.σ (by rw [Pt.centre_map, Pt.centre_map]) hw d lt (res_eq.1 (by
      have := le_maximalIdeal_of_isPrime y ((iff (rt 𝒱.σ.δ w a) (rt 𝒱.σ.δ w c)).1 eq)
      rw [← residue_eq_zero_iff, ← e', map_sub, map_sub, sub_eq_zero] at this
      rw [← residue_rt_eq_residue_frob s hw d, ← residue_rt_eq_residue_frob s hw d]
      exact congrArg _ this))
    refine free ⟨w, hw⟩ d a lt (Box.ideal_le.2 fun h => (mem_image 𝒱 (le_sup_right.trans le)).2 ?_)
    obtain ⟨γ, hγ, k⟩ := exists_loc (S := T) h
    rw [k, Spot.u, Spot.u, sub_sub_sub_cancel_right, ← iff]
    exact congrArg Units.val (chr_loc_eq_of_rt_eq pt t hw d eq hγ)
  refine regAt_of_root ((back_𝔱 𝒱).le.trans le) ((𝒜.P.mat (frob w)).charpoly.map 𝒱.f) _ ?_ (ext_𝔱 𝒱 _) ?_
  · rw [← eval_map, Polynomial.map_map, roots pt 𝒱.sends.torus hw d, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [torusCoordinate_map])
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, ← derivative_map, Polynomial.map_map, roots pt t hw d, ← e,
      ← torusCoordinate_map, ← torusCoordinate_map, eval_derivative_prod _ (Finset.mem_univ a)]
    exact Finset.prod_ne_zero_iff.2 fun c m => sub_ne_zero.2 (inj.ne (Finset.ne_of_mem_erase m).symm)

omit hU le free [Fact p.Prime] in
theorem approx {A B W R : Type} [CommRing A] [CommRing B] [CommRing W] [CommRing R] {δ : A →+* B} (et : PEtale p δ) (c : W →+* R)
    {I : Ideal R} (hp : (p : R) ∈ I) (h : B →+* R) (x : A →+* W) (e : c.comp x = h.comp δ) (m : ∀ b, ∃ w, h b - c w ∈ I) (k : ℕ) (b) :
    ∃ w, h b - c w ∈ I ^ k := by
  have nil : I.map (Ideal.Quotient.mk (I ^ k)) ^ k = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have := complete_of_nilpotent ⟨k, nil⟩
  obtain ⟨g, -, hg⟩ := lift_through et (Ideal.quotientMap (I ^ k) c le_rfl) (I.map (Ideal.Quotient.mk _))
    (complete_of_nilpotent ⟨k, le_bot_iff.1 ((Ideal.le_comap_pow _ k).trans (by
      rw [nil]; exact Ideal.comap_bot_le_of_injective _ Ideal.quotientMap_injective))⟩)
    (Ideal.mem_map_of_mem _ hp) ((Ideal.Quotient.mk _).comp h) ((Ideal.Quotient.mk _).comp x)
    (congrArg (Ideal.Quotient.mk (I ^ k)).comp e) fun b => let ⟨w, hw⟩ := m b; ⟨w, Ideal.mem_map_of_mem _ hw⟩
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (g b)
  have := RingHom.congr_fun hg b
  rw [RingHom.comp_apply, ← hw] at this
  exact ⟨w, Ideal.Quotient.eq.1 this.symm⟩

theorem reg_of_regAt {x : 𝒱.e.X} (h : RegAt 𝒱.e.φ 𝒱.e.𝔪 ((𝒱.image y).comap 𝒱.σ.π) x) : 𝒱.Reg y x := by
  refine h.trans 𝒱.k (𝔪_le 𝒱 hU) ((back_𝔱 𝒱).le.trans le) (fun x => .of_approx fun k => ?_)
    fun x m => ⟨1, _, mt (mem_image 𝒱 (le_sup_right.trans le)).2 m, by simpa using ext_𝔱 𝒱 x⟩
  let R : Subring 𝒱.C :=
    { carrier := {x | RegAt 𝒱.c (𝒱.𝔱.map 𝒱.c) y x}, mul_mem' := .mul, add_mem' := .add, neg_mem' := .neg
      one_mem' := 𝒱.c.map_one ▸ regAt_map 1, zero_mem' := 𝒱.c.map_zero ▸ regAt_map 0 }
  let c : 𝒱.W →+* R := 𝒱.c.codRestrict R regAt_map
  obtain ⟨ξ, -, e⟩ := torus_inj (f := c.comp 𝒱.f) (g := R.subtype) (locPt 𝒜 𝒱.le) 𝒱.σ.deep Subtype.val_injective 𝒱.sends.torus
    fun w hw d a => ⟨⟨_, regularLocalRings_rt 𝒱 hU le free hw d a⟩, rfl⟩
  obtain ⟨r, hr⟩ := approx 𝒱.σ.stalk.etale R.subtype (p_mem_𝔱 𝒱) (𝒱.k.comp 𝒱.e.φ) ξ e (fun x => ⟨c (ext 𝒱 x), ext_𝔱 𝒱 x⟩) k x
  exact ⟨r, r.2, hr⟩

end ArtinAllFields.EisensteinContinuation₃.CollisionDescent
