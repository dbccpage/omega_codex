import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YUnit
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {v : F.Prime}

abbrev rep (v : F.Prime) (g : ↥v.D) : F.G := Subgroup.inclusion inf_le_right g

theorem universalPoint_x_eq_one (hd : Deep v) {g : ↥v.D} (hg : g ∈ clKer v.D Set.univ) : (upt n b S).x (rep v g) = 1 := by
  have key (k : ℕ) : ((upt n b S).map (Ideal.Quotient.mk (maximalIdeal (Y n b S) ^ k))).x (rep v g) = 1 := by
    have hP := Univ.nil_of_loc (isLocPt_universalPoint n b S) (Ideal.Quotient.mk (maximalIdeal (Y n b S) ^ k)) Ideal.mk_ker.ge
    set N := (Univ.hom hP.1.1).ker.map F.G.subtype with hN
    have e := Univ.galPExt hP
    obtain ⟨a, ha⟩ := e.pow_mem
    have : clKer v.D Set.univ ≤ N.subgroupOf v.D := sInf_le ⟨e.isOpen.preimage continuous_subtype_val,
      Subgroup.commutator_le.2 fun x _ y _ => by
        rw [commutatorElement_eq_one_iff_commute.2 (Subtype.ext (Place.IsDeep.commute hd x.2 y.2).eq : Commute x y)]
        exact one_mem _,
      ⟨a, fun x => Subgroup.mem_subgroupOf.2 (by rw [SubgroupClass.coe_pow]; exact ha x.1 x.2.2)⟩,
      fun w h => (h (Set.mem_univ w)).elim⟩
    obtain ⟨c, hc, e'⟩ := this hg
    rw [show rep v g = c from Subtype.ext e'.symm]
    exact (Univ.mem_ker _).1 hc
  have kd {a c : Y n b S} (h : ∀ k, Ideal.Quotient.mk (maximalIdeal (Y n b S) ^ k) a = Ideal.Quotient.mk (maximalIdeal (Y n b S) ^ k) c) : a = c :=
    sub_eq_zero.1 (IsHausdorff.haus (I := maximalIdeal (Y n b S)) inferInstance _ fun k => by
      simpa [SModEq.zero, Ideal.Quotient.eq] using h k)
  refine El.ext (Matrix.ext fun i l => kd fun k => ?_) (funext fun j => kd fun k => ?_)
  · have := congrFun₂ (congrArg El.y (key k)) i l
    simpa [GPt.map, Matrix.one_apply, apply_ite] using this
  · simpa [GPt.map] using congrFun (congrArg El.e (key k)) j

theorem pt_x_eq_one (hd : Deep v) {g : ↥v.D} (hg : g ∈ clKer v.D Set.univ) : z.pt.x (rep v g) = 1 := by
  show ((upt n b S).x (rep v g)).map z.f = 1
  rw [universalPoint_x_eq_one hd hg, El.map_one]

theorem pt_x_eq_of_cl (hd : Deep v) {g g' : ↥v.D} (h : toCl v.D Set.univ g = toCl v.D Set.univ g') :
    z.pt.x (rep v g) = z.pt.x (rep v g') := by
  have m : g⁻¹ * g' ∈ clKer v.D Set.univ := QuotientGroup.eq.1 h
  rw [show rep v g' = rep v g * rep v (g⁻¹ * g') by simp [rep, ← map_mul], (Point.isPt z).mul, pt_x_eq_one hd m, groupMul_one]

theorem locRep_spec (a : S.H) (v : S.primes) :
    ∃ g : ↥v.1.D, locRep S a v = rep v.1 g ∧ toCl v.1.D Set.univ g = S.proj v a :=
  ⟨_, rfl, Function.surjInv_eq _ _⟩

open Classical in
def trm {k : Type} [Field k] (P : GPt F n k) (j : Fin n) (v : F.Prime) (g : F.G) : k :=
  let y := P.loc v g
  y.e j / minor 0 j y.y - if Wild v then 0 else
    y.y j.succ j.castSucc / y.y j.succ j.succ * P.entry j.castSucc j.succ (frob v) / (P.ratio j.castSucc j.succ (frob v) - 1)

theorem tripleAt_eq {k : Type} [Field k] (P : GPt F n k) (j : Fin n) (a : S.H) :
    P.tripleAt S j a = ∑ v : S.primes, trm P j v (locRep S a v) := Finset.sum_congr rfl fun v _ => by
  rfl

theorem localTerm_eq_zero {j : Fin n} (hw : ¬ Wild v) {g : F.G} (h : z.pt.x g = 1) : trm z.pt j v g = 0 := by
  have : z.pt.loc v g = 1 := by rw [GPt.loc, (Point.isPt z).k_tame v hw, one_unipotentConj, h]
  simp [trm, this, j.castSucc_lt_succ.ne']

theorem pt_t (h0 : I0 n b S ≤ z.ker) : z.pt.t = 0 := (I0_le_iff.1 h0).2

theorem loc_mul (z : Point (Y n b S)) (v : F.Prime) (g h : F.G) :
    z.pt.loc v (g * h) = groupLaw₂ z.pt.t (z.pt.loc v g) (z.pt.loc v h) := by
  rw [GPt.loc, (Point.isPt z).mul, ((Point.isPt z).uni v).uconj_gmul_distrib]; rfl

theorem loc_one (z : Point (Y n b S)) (v : F.Prime) : z.pt.loc v 1 = 1 := by
  rw [GPt.loc, (Point.isPt z).one, ((Point.isPt z).uni v).uconj_one]

theorem minor_loc_ne (h0 : I0 n b S ≤ z.ker) (v : F.Prime) (g : F.G) (j : Fin n) :
    minor 0 j (z.pt.loc v g).y ≠ 0 ∧ (z.pt.loc v g).y j.succ j.succ ≠ 0 := by
  have e : minor 0 j (z.pt.loc v g).y * minor 0 j (z.pt.loc v g⁻¹).y = 1 := by
    have := congrArg (fun x : El n z.k => minor 0 j x.y) (loc_mul z v g g⁻¹)
    simp only [mul_inv_cancel, loc_one, El.one_y, minor_one, groupMul_y_eq_algebraMul, pt_t h0, minor_algebraMul_eq_mul_add_defect, Pi.zero_apply, zero_mul, add_zero] at this
    exact this.symm
  refine ⟨left_ne_zero_of_mul_eq_one e, fun h => left_ne_zero_of_mul_eq_one e ?_⟩
  rw [minor_zero]
  exact Finset.prod_eq_zero (by simp) h

theorem χ_mul_inv (h0 : I0 n b S ≤ z.ker) (i : Fin (n + 1)) (g : F.G) : z.pt.χ i g * z.pt.χ i g⁻¹ = 1 := by
  have := congrArg (fun x : El n z.k => x.y i i) ((Point.isPt z).mul g g⁻¹)
  simp only [mul_inv_cancel, (Point.isPt z).one, El.one_y, Matrix.one_apply_eq, groupMul_y_eq_algebraMul, pt_t h0, triangularAlgebraMul_zero_diag] at this
  exact this.symm

theorem ratio_ne_one (h0 : I0 n b S ≤ z.ker) (hd : Deep v) (hA : z.pt.Apart v) (j : Fin n) :
    z.pt.ratio j.castSucc j.succ (frob v) - 1 ≠ 0 := by
  refine sub_ne_zero.2 fun e => j.castSucc_lt_succ.ne (Finset.singleton_injective (hA {j.castSucc} {j.succ} rfl fun g hg _ => ?_))
  have h : z.pt.χ j.castSucc (frob v) = z.pt.χ j.succ (frob v) := by
    simp only [GPt.ratio] at e
    linear_combination z.pt.χ j.succ (frob v) * e - z.pt.χ j.castSucc (frob v) * χ_mul_inv h0 j.succ (frob v)
  simp only [Finset.prod_singleton, δ_eq_χ h0]
  exact collides_of_frob h0 hd h g hg

open Classical in
def num {R : Type} [CommRing R] (P : GPt F n R) (j : Fin n) (v : F.Prime) (g : F.G) : R :=
  let y := P.loc v g
  if Wild v then y.e j else y.e j * (y.y j.succ j.succ * (P.ratio j.castSucc j.succ (frob v) - 1)) -
    minor P.t j y.y * (y.y j.succ j.castSucc * P.entry j.castSucc j.succ (frob v))

open Classical in
def den {R : Type} [CommRing R] (P : GPt F n R) (j : Fin n) (v : F.Prime) (g : F.G) : R :=
  let y := P.loc v g
  if Wild v then minor P.t j y.y else minor P.t j y.y * (y.y j.succ j.succ * (P.ratio j.castSucc j.succ (frob v) - 1))

theorem map_num {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P : GPt F n R) (j : Fin n) (v : F.Prime) (g : F.G) :
    num (P.map f) j v g = f (num P j v g) := by
  unfold num; simp only [GPt.loc_map]
  split <;> simp [GPt.ratio, GPt.entry, GPt.χ, map_minor, El.map, GPt.map, Matrix.map_apply]

theorem map_den {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P : GPt F n R) (j : Fin n) (v : F.Prime) (g : F.G) :
    den (P.map f) j v g = f (den P j v g) := by
  unfold den; simp only [GPt.loc_map]
  split <;> simp [GPt.ratio, GPt.χ, map_minor, El.map, GPt.map, Matrix.map_apply]

theorem localTerm_eq_div (h0 : I0 n b S ≤ z.ker) {j : Fin n} {g : F.G}
    (h : den z.pt j v g ≠ 0) : trm z.pt j v g = num z.pt j v g / den z.pt j v g := by
  simp only [trm, num, den, pt_t h0] at h ⊢
  split <;> rename_i hw
  · simp
  · rw [if_neg hw] at h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h2
    field_simp

theorem den_ne (h0 : I0 n b S ≤ z.ker) {j : Fin n} (g : F.G)
    (hA : ¬ Wild v → z.pt.ratio j.castSucc j.succ (frob v) - 1 ≠ 0) : den z.pt j v g ≠ 0 := by
  have := minor_loc_ne h0 v g j
  simp only [den, pt_t h0]
  split <;> rename_i hw
  · exact this.1
  · exact mul_ne_zero this.1 (mul_ne_zero this.2 (hA hw))

theorem sum_div_ne {ι R : Type} [CommRing R] {y z : Point R} (l : y.ker ≤ z.ker) (s : Finset ι) (N D : ι → R)
    (hD : ∀ i ∈ s, z.f (D i) ≠ 0) (h : ∑ i ∈ s, z.f (N i) / z.f (D i) ≠ 0) : ∑ i ∈ s, y.f (N i) / y.f (D i) ≠ 0 := by
  classical
  have hy : ∀ i ∈ s, y.f (D i) ≠ 0 := fun i hi e => hD i hi (l e)
  let M : R := ∑ i ∈ s, N i * ∏ l ∈ s.erase i, D l
  have key : ∀ x : Point R, (∀ i ∈ s, x.f (D i) ≠ 0) → x.f M = (∑ i ∈ s, x.f (N i) / x.f (D i)) * ∏ i ∈ s, x.f (D i) := fun x hx => by
    simp only [M, map_sum, map_mul, map_prod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_prod_erase s (fun i => x.f (D i)) hi, ← mul_assoc, div_mul_cancel₀ _ (hx i hi)]
  intro e
  refine mul_ne_zero h (Finset.prod_ne_zero_iff.2 hD) ?_
  rw [← key z hD]
  exact l (show y.f M = 0 by rw [key y hy, e, zero_mul])

end ArtinAllFieldsProofs.YUnit
