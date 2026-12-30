import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies.Disc
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinAllFieldsProofs.DeepDilation
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFieldsProofs.CrystallinePath (IsMap)
variable {p : ℕ} [Fact p.Prime]

theorem enlarge {E E' : PField p} [FiniteDimensional ℚ_[p] E'] (le : E ≤ E') (B : Dom E) (b : B.Pt) (hb : ∀ a, b.f a ∈ E') :
    ∃ (B' : Dom E') (i : B →+* B') (b' : B'.Pt), Function.Injective i ∧
      (∀ a : IntegerSubring₂ E, i (algebraMap _ B a) = algebraMap (IntegerSubring₂ E') B' (Subring.inclusion (S := IntegerSubring₂ E) (T := IntegerSubring₂ E') (fun _ h => ⟨le h.1, h.2⟩) a)) ∧
      (∀ a, b'.f (i a) = b.f a) ∧ ∀ t, b'.f t ∈ E' := by
  have := B.fd
  let u : IntegerSubring₂ E →+* IntegerSubring₂ E' := Subring.inclusion fun _ h => ⟨le h.1, h.2⟩
  let _ := u.toAlgebra
  have : Module.Finite (IntegerSubring₂ E) (IntegerSubring₂ E') := RingHom.Finite.of_comp_finite (f := DomainFamilyAlgebra.zp E) (g := u) (DomainFamilyAlgebra.finite_padicInt_integers E')
  have : Module.IsTorsionFree (IntegerSubring₂ E) (IntegerSubring₂ E') := Module.isTorsionFree_iff_algebraMap_injective.2 (Subring.inclusion_injective _)
  have : Module.Free (IntegerSubring₂ E) (IntegerSubring₂ E') := Module.free_of_finite_type_torsion_free'
  obtain ⟨T, _, _, i, j, h, inj, fin, c, hi, hj, gen⟩ :=
    DomainFamilyAlgebra.exists_component (O := IntegerSubring₂ E) ⟨b.f, b.lin⟩ ⟨(IntegerSubring₂ E').subtype, fun _ => rfl⟩
  have := CA.isCNL_of_finite_of_isDomain i fin
  have loc := fin.to_isIntegral.isLocalHom inj
  have := DomainFamilyAlgebra.finite_res i fin
  have := (RingHom.charZero_iff inj).1 inferInstance
  let _ := j.toAlgebra
  have : IsLocalHom (algebraMap (IntegerSubring₂ E') T) := ⟨fun a => not_imp_not.1 fun m hu => by
    have hp : ¬ IsUnit (p : T) := fun h => B.p_nonunit (loc.map_nonunit _ (by rwa [map_natCast]))
    have hm := eq_maximalIdeal ((RingHom.ker_isPrime ((residue T).comp j)).isMaximal
      ((Submodule.ne_bot_iff _).2 ⟨p, by rw [RingHom.mem_ker, RingHom.comp_apply, map_natCast]; exact (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hp), NeZero.ne _⟩))
    exact ((residue_eq_zero_iff _).1 (hm.ge m : residue T (j a) = 0)) hu⟩
  refine ⟨⟨T⟩, i, Dom.ptOf _ ⟨h, hj⟩, inj, fun a => (c a).symm, hi, fun t => ?_⟩
  have key : i.range ⊔ j.range ≤ E'.toSubring.comap h := sup_le
    (fun _ ⟨a, e⟩ => by rw [← e]; show h (i a) ∈ E'; rw [hi]; exact hb a)
    (fun _ ⟨a, e⟩ => by rw [← e]; show h (j a) ∈ E'; rw [hj]; exact a.2.1)
  exact key (gen t)

def toI (E : PField p) : LocalLiftingRing.OE E →+* IntegerSubring₂ E :=
  (LocalLiftingRing.OE E).subtype.codRestrict (IntegerSubring₂ E) fun o => LocalLiftingRing.mem_coefficientRing_iff.1 o.2

theorem coe_toInts₂ {E : PField p} (o : LocalLiftingRing.OE E) : (toI E o).1 = o.1 := rfl

theorem exists_cnl_of_family {E : PField p} (B : Dom E) (b : B.Pt) (hb : ∀ t, b.f t ∈ E) :
    ∃ (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (e : B ≃+* A.R) (z : FramedDeformation.OPt A),
      (∀ o : LocalLiftingRing.OE E, algebraMap (LocalLiftingRing.OE E) A.R o = e (algebraMap (IntegerSubring₂ E) B (toI E o))) ∧
      ∀ t, (z (e t)).1 = b.f t := by
  let algA : Algebra (LocalLiftingRing.OE E) B.R := ((algebraMap (IntegerSubring₂ E) B).comp (toI E)).toAlgebra
  let v : B → LocalLiftingRing.OE E := fun t => ⟨b.f t, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hb t, b.le t⟩⟩
  have hal : ∀ o : LocalLiftingRing.OE E, @algebraMap (LocalLiftingRing.OE E) B.R _ _ algA o = algebraMap (IntegerSubring₂ E) B (toI E o) := fun _ => rfl
  let A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E :=
    { R := B
      alg := algA
      complete := inferInstance
      lam := fun o ho => map_nonunit (algebraMap (IntegerSubring₂ E) B) (toI E o) (IntegerSubring₂.not_isUnit.2 (show ‖(toI E o).1‖ < 1 from ho))
      res := fun r => ⟨v r, fun hu => by
        have h := hu.map b.f
        erw [map_sub, hal, b.lin, coe_toInts₂] at h
        simp [v] at h⟩ }
  let z : FramedDeformation.OPt A :=
    { toFun := fun (t : B) => v t
      map_one' := Subtype.ext (map_one b.f)
      map_mul' := fun x y => Subtype.ext (map_mul b.f x y)
      map_zero' := Subtype.ext (map_zero b.f)
      map_add' := fun x y => Subtype.ext (map_add b.f x y)
      commutes' := fun o => Subtype.ext (b.lin (toI E o)) }
  exact ⟨A, RingEquiv.refl _, z, fun o => rfl, fun t => rfl⟩

theorem dvd_pow_of_lt {E : PField p} {π K : IntegerSubring₂ E} (hπ : ‖π.1‖ < 1) (hK : K ≠ 0) : ∃ M : ℕ, K ∣ π ^ M := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 fun h => hK (Subtype.ext h)) hπ
  exact ⟨M, DomainFamilyAlgebra.dvd_iff.2 (le_of_lt (by rw [SubmonoidClass.coe_pow, norm_pow]; exact hM))⟩

theorem exists_dil {E : PField p} (N : Dom E) (n' : N.Pt) (K : IntegerSubring₂ E) (hK : K ≠ 0) :
    ∃ (B : Dom E) (h : N →+* B) (b' : B.Pt), Function.Injective h ∧ IsMap h ∧ b'.f.comp h = n'.f ∧
      ∀ (a : N) (v : IntegerSubring₂ E), n'.f a = v.1 → algebraMap (IntegerSubring₂ E) B K ∣ h a - algebraMap (IntegerSubring₂ E) B v := by
  have := N.fd
  obtain ⟨E', le, fd, hn⟩ := n'.finite
  obtain ⟨N', i, m', inj, hlin, hm, hm'⟩ := enlarge le N n' hn
  obtain ⟨A, e, z, hal, hz⟩ := exists_cnl_of_family N' m' hm'
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (IntegerSubring₂ E')
  let u : IntegerSubring₂ E →+* IntegerSubring₂ E' := Subring.inclusion fun _ h => ⟨le h.1, h.2⟩
  let o : IntegerSubring₂ E' →+* LocalLiftingRing.OE E' := (IntegerSubring₂ E').subtype.codRestrict (LocalLiftingRing.OE E') fun x => LocalLiftingRing.mem_coefficientRing_iff.2 x.2
  have hπ1 : ‖π.1‖ < 1 := IntegerSubring₂.not_isUnit.1 hπ.not_isUnit
  have hUnif : FramedDeformation.Unif (o π) := by
    refine ⟨hπ1, fun x hx => ?_⟩
    have hmem : toI E' x ∈ maximalIdeal (IntegerSubring₂ E') := IntegerSubring₂.not_isUnit.2 (show ‖(toI E' x).1‖ < 1 from hx)
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
    exact map_dvd o hmem
  obtain ⟨M, hM⟩ := dvd_pow_of_lt (K := u K) hπ1 fun h0 => hK (Subring.inclusion_injective _ (h0.trans (map_zero u).symm))
  have hA : IsDomain A.R := e.symm.toMulEquiv.isDomain
  have hl : (p : A.R) ∉ (⊥ : Ideal A.R) := fun h0 => by
    have h1 := congrArg e.symm (Ideal.mem_bot.1 h0)
    rw [map_natCast, map_zero] at h1
    exact NeZero.ne (p : N') h1
  obtain ⟨d, φ, -, -, hd, -⟩ := PolarisedDeformation.C.norm p E' A ⊥ fd Ideal.isPrime_bot hl
  obtain ⟨D, ι, z', hD, hzι, hι, -, hpw, -⟩ :=
    FramedDeformation.GlobalPatchedRing.dilInj_of FramedDeformation.dilate_holds FramedDeformation.fibDim_holds p E' (o π) A z d M fd hUnif hA hd.ge
  let h : N →+* D.R := ((ι : A.R →+* D.R).comp (e : N' →+* A.R)).comp i
  have hinj : Function.Injective h := (hι.comp e.injective).comp inj
  let _ : Algebra (IntegerSubring₂ E) D.R := ((algebraMap (LocalLiftingRing.OE E') D.R).comp (o.comp u)).toAlgebra
  have hal' : ∀ a : IntegerSubring₂ E, algebraMap (IntegerSubring₂ E) D.R a = algebraMap (LocalLiftingRing.OE E') D.R (o (u a)) := fun _ => rfl
  have hh : ∀ a : IntegerSubring₂ E, h (algebraMap (IntegerSubring₂ E) N a) = algebraMap (IntegerSubring₂ E) D.R a := fun a => by
    rw [hal', ← ι.commutes, hal]
    show ι (e (i (algebraMap (IntegerSubring₂ E) N a))) = _
    rw [hlin]
    rfl
  have hzh : ∀ a, (z' (h a)).1 = n'.f a := fun a => by
    show (z' (ι (e (i a)))).1 = _
    rw [← AlgHom.comp_apply, hzι, hz, hm]
  have := hD
  have : CharZero D.R := (RingHom.charZero_iff hinj).1 inferInstance
  have : CA.IsCNL D.R := { isAdicComplete := D.complete }
  have hloc : IsLocalHom h := ⟨fun a hu => by
    by_contra ha
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.1 (hu.map z')
    have h1 := congrArg (fun x : LocalLiftingRing.OE E' => ‖x.1‖) hc
    simp only [Subring.coe_mul, Subring.coe_one, norm_mul, norm_one, hzh] at h1
    have h2 := mul_le_of_le_one_right (norm_nonneg (n'.f a)) (LocalLiftingRing.mem_coefficientRing_iff.1 c.2).2
    exact (n'.lt a ha).not_ge (h1.ge.trans h2)⟩
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) D.R) := by
    rw [show algebraMap (IntegerSubring₂ E) D.R = h.comp (algebraMap (IntegerSubring₂ E) N) from RingHom.ext fun a => (hh a).symm]
    exact RingHom.isLocalHom_comp h _
  have : IsLocalHom (algebraMap (LocalLiftingRing.OE E') D.R) := ⟨fun x hu => by
    by_contra hx
    have hx' : ¬ IsUnit (toI E' x) := fun h0 => hx (h0.map o)
    exact (mem_maximalIdeal _).1 (D.lam x (IntegerSubring₂.not_isUnit.1 hx')) hu⟩
  have : Finite (ResidueField D.R) := by
    let f : IntegerSubring₂ E' →+* ResidueField D.R := (residue D.R).comp ((algebraMap (LocalLiftingRing.OE E') D.R).comp o)
    have hf : Function.Surjective f := fun y => by
      obtain ⟨r, rfl⟩ := residue_surjective y
      obtain ⟨x, hx⟩ := D.res r
      refine ⟨toI E' x, ?_⟩
      have h0 := (residue_eq_zero_iff _).2 hx
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    have hker : ∀ a ∈ maximalIdeal (IntegerSubring₂ E'), f a = 0 := fun a ha =>
      (residue_eq_zero_iff _).2 (D.lam (o a) (IntegerSubring₂.not_isUnit.1 ha))
    have : Finite (IntegerSubring₂ E' ⧸ maximalIdeal (IntegerSubring₂ E')) := inferInstanceAs (Finite (ResidueField (IntegerSubring₂ E')))
    refine Finite.of_surjective (Ideal.Quotient.lift (maximalIdeal (IntegerSubring₂ E')) f hker) fun y => ?_
    obtain ⟨a, rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.lift_mk _ _ _⟩
  let B : Dom E := ⟨D.R⟩
  let g : B →ₐ[IntegerSubring₂ E] PadicAlgCl p :=
    { toRingHom := (LocalLiftingRing.OE E').subtype.comp (z' : D.R →+* LocalLiftingRing.OE E')
      commutes' := fun a => by
        show (z' (algebraMap (IntegerSubring₂ E) D.R a)).1 = a.1
        rw [hal', z'.commutes]
        rfl }
  refine ⟨B, h, B.ptOf g, hinj, ⟨hh, hloc⟩, RingHom.ext hzh, fun a v hv => ?_⟩
  have h0 : z (e (i a - i (algebraMap (IntegerSubring₂ E) N v))) = 0 := Subtype.ext <| by
    rw [hz, map_sub, hm, hm, hv, n'.lin, sub_self]
    rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hpw _ h0)
  obtain ⟨q, hq⟩ := hM
  refine ⟨algebraMap (LocalLiftingRing.OE E') D.R (o q) * c, ?_⟩
  show h a - algebraMap (IntegerSubring₂ E) D.R v = algebraMap (LocalLiftingRing.OE E') D.R (o (u K)) * (algebraMap (LocalLiftingRing.OE E') D.R (o q) * c)
  rw [← hh, ← mul_assoc, ← map_mul, ← map_mul o, ← hq, map_pow, map_pow]
  show ι (e (i a)) - ι (e (i (algebraMap (IntegerSubring₂ E) N v))) = _
  rw [← map_sub, ← map_sub]
  exact hc

theorem mem_uniformizer_mul_maximalIdeal_of_prime_dvd {E : PField p} {ϖ : IntegerSubring₂ E} (hϖ : ‖ϖ.1‖ < 1) (h3 : ϖ ^ 3 ∣ (p : IntegerSubring₂ E)) {B : Dom E} {x : B}
    (hx : (p : B) ∣ x) : x ∈ ArtinAllFieldsProofs.CrystallinePath.piM ϖ B := by
  obtain ⟨c, hc⟩ := h3
  obtain ⟨y, rfl⟩ := hx
  have hp : (p : B) = algebraMap (IntegerSubring₂ E) B ϖ * algebraMap (IntegerSubring₂ E) B (ϖ ^ 2 * c) := by
    rw [← map_mul, ← map_natCast (algebraMap (IntegerSubring₂ E) B), hc]
    congr 1
    ring
  rw [hp, mul_assoc]
  refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_right _ _ ?_)
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (map_nonunit _ ϖ (IntegerSubring₂.not_isUnit.2 hϖ)) 2 two_pos)

end ArtinAllFieldsProofs.DeepDilation
