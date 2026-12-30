import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Bracket
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter

noncomputable section
namespace ArtinSoluble.C.Zeta.CyclicExtensions
open WeilDeligneTheory WeilDeligneTheory.F TateFactors MeasureTheory
open Finset (range)

section group
variable {W : Type} [Group W] {φ : W →* ℂˣ}

theorem exists_gen (h : 0 < orderOf φ) : ∃ w, IsPrimitiveRoot (φ w) (orderOf φ) := by
  have one (g) : φ g ^ orderOf φ = 1 := DFunLike.congr_fun (pow_orderOf_eq_one φ) g
  obtain ⟨⟨_, g, rfl⟩, e⟩ := Monoid.exists_orderOf_eq_exponent (G := φ.range) ⟨_, h, by rintro ⟨_, g, rfl⟩; exact Subtype.ext (one g)⟩
  replace e : orderOf (φ g) = _ := (Subgroup.orderOf_coe _).trans e
  exact ⟨g, IsPrimitiveRoot.iff_orderOf.2 ((orderOf_dvd_of_pow_eq_one (one g)).antisymm (e ▸ orderOf_dvd_of_pow_eq_one
    (MonoidHom.ext fun x => congrArg Subtype.val (Monoid.pow_exponent_eq_one (φ.rangeRestrict x)))))⟩

theorem card_range (h : 0 < orderOf φ) : Nat.card φ.range = orderOf φ := by
  have := NeZero.of_pos h
  obtain ⟨w, hw⟩ := exists_gen h
  rw [show φ.range = .zpowers (φ w) from le_antisymm (by
    rw [hw.zpowers_eq]; rintro _ ⟨g, rfl⟩; exact DFunLike.congr_fun (pow_orderOf_eq_one φ) g) (Subgroup.zpowers_le.2 ⟨w, rfl⟩),
    Nat.card_zpowers, ← hw.eq_orderOf]

theorem exists_pow (h : 0 < orderOf φ) (ψ : W →* ℂˣ) (k : ∀ w, φ w = 1 → ψ w = 1) : ∃ i < orderOf φ, ∀ w, φ w ^ i = ψ w := by
  have := NeZero.of_pos h
  obtain ⟨w, hw⟩ := exists_gen h
  obtain ⟨i, lt, e⟩ := hw.eq_pow_of_mem_rootsOfUnity (ξ := ψ w) ((map_pow _ _ _).symm.trans (k _ ((map_pow _ _ _).trans hw.1)))
  refine ⟨i, lt, fun g => ?_⟩
  obtain ⟨j, -, hj⟩ := hw.eq_pow_of_mem_rootsOfUnity (ξ := φ g) (DFunLike.congr_fun (pow_orderOf_eq_one φ) g)
  have := k (w ^ j / g)
  simp only [map_div, map_pow, div_eq_one] at this
  rw [← this hj, ← hj, ← e, pow_right_comm]

end group

variable {x y : Pt} {δ χ : x.Kˣ →* ℂˣ} {χ' : y.Kˣ →* ℂˣ}

theorem rc : WeilDeligneTheory.T.Rec := LocalCoefficients.Loc.WeilGroupRankOne.rc

theorem del : DeligneEpsilonExistsUnique₂ := ClassFieldsTheory.deligne41

theorem orderOf_rec (δ : x.Kˣ →* ℂˣ) : orderOf (δ.comp (weilReciprocityMap x)) = orderOf δ :=
  orderOf_eq_orderOf_iff.2 fun n => MonoidHom.cancel_right (g₁ := δ ^ n) (g₂ := 1) (rc.surj x)

theorem q_pos (x : Pt) : 0 < x.q := one_pos.trans (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi x).2.2.1

theorem ord_localReciprocity (w : x.W) : od (weilReciprocityMap x w) = -deg x.k x.P w := by simp [od, rc.val x w]

def unr (x : Pt) (z : ℂˣ) : x.Kˣ →* ℂˣ := .mk' (fun u => z ^ od u) fun a b => by rw [completion_ord_mul, zpow_add]

theorem sat_eq_iff (hχ : Continuous χ) (z : ℂˣ) : sat x χ = z ↔ ∀ u, χ u = z ^ od u := by
  have c : WeilDeligneTheory.cond x χ = 0 ↔ ∀ u, od u = 0 → χ u = 1 := by simp only [ClassFieldsTheory.H.cond_zero hχ, mem_completionUnits_iff_ord]
  refine ⟨fun h u => ?_, fun h => by rw [sat, if_pos (c.2 fun u e => by rw [h, e, zpow_zero]), h, TateFactors.ord_uniformizer₂, zpow_one]⟩
  unfold sat at h
  split_ifs at h with k
  · have := c.1 k (u * SymplecticTransfer.unif x.v ^ (-od u)) (by rw [completion_ord_mul, completion_ord_zpow, TateFactors.ord_uniformizer₂]; ring)
    rwa [map_mul, map_zpow, Units.ext h, zpow_neg, mul_inv_eq_one] at this
  · exact (z.ne_zero h.symm).elim

theorem epsilonFactor_eq_eps0 (hχ : Continuous χ) (s : ℂ) : tateEpsilonFactor x χ s = deligneEpsilon x (WeilDeligneTheory.psi x) (dx x) (chQ x (χ * E.om x s)) := by
  rw [(E.isEps del).one x _ _ (χ * E.om x s) (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2 inferInstance (hχ.mul (E.continuous_normQuasicharacter s)), E.tate_mul_normQuasicharacter, tateEpsilonFactor, ← Real.rpow_intCast,
    ← Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]
  push_cast; rw [neg_mul]

theorem epsilonFactor_half (χ) : tateEpsilonFactor x χ (1 / 2) = tate x χ (WeilDeligneTheory.psi x) (dx x) / (√((x.q : ℝ) ^ (WeilDeligneTheory.cond x χ + dif x : ℤ)) : ℝ) := by
  rw [tateEpsilonFactor, Complex.cpow_neg, Real.sqrt_eq_rpow, ← Real.rpow_intCast_mul (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast; rfl

theorem epsilonFactor_half_of_unramified (hχ : Continuous χ) (h : WeilDeligneTheory.cond x χ = 0) : tateEpsilonFactor x χ (1 / 2) = χ (SymplecticTransfer.unif x.v ^ dif x) := by
  rw [epsilonFactor_half, ClassFieldsTheory.H.tate_unr hχ h (γ := SymplecticTransfer.unif x.v ^ dif x) (by rw [completion_ord_zpow, TateFactors.ord_uniformizer₂]; ring), h, Nat.cast_zero, zero_add,
    div_eq_mul_inv, ← Complex.ofReal_inv, ← TateFactors.vol_O]
  linear_combination (χ (SymplecticTransfer.unif x.v ^ dif x) : ℂ) * vol_sq x

theorem epsilonFactor_half_one : tateEpsilonFactor x 1 (1 / 2) = 1 := epsilonFactor_half_of_unramified (χ := 1) continuous_const ((ClassFieldsTheory.H.cond_zero (χ := 1) continuous_const).2 fun _ _ => rfl)

theorem epsilonFactor_half_mul_inv (hχ : Continuous χ) (e : χ (-1) = 1) : tateEpsilonFactor x χ (1 / 2) * tateEpsilonFactor x χ⁻¹ (1 / 2) = 1 := by
  by_cases h : WeilDeligneTheory.cond x χ = 0
  · rw [epsilonFactor_half_of_unramified hχ h, epsilonFactor_half_of_unramified (χ := χ⁻¹) hχ.inv (ClassFieldsTheory.H.cond_inv.trans h)]; exact Units.mul_inv _
  have g := gauss_ram hχ h (-(WeilDeligneTheory.cond x χ + dif x))
  have ev (n z) : ClassFieldsTheory.H.sh χ⁻¹ n (-z) = ClassFieldsTheory.H.sh χ⁻¹ n z := by
    have ev (h k) : χ (Units.mk0 (-z) h) = χ (Units.mk0 z k) := by
      rw [show Units.mk0 (-z) h = -1 * Units.mk0 z k from Units.ext (by simp), map_mul, e, one_mul]
    by_cases z0 : z = 0
    · rw [z0, neg_zero]
    · simp [ClassFieldsTheory.H.sh, ClassFieldsTheory.H.cz, z0, ev _ z0]
  rw [if_pos rfl, TateFactors.gauss_eq hχ, ← integral_neg_eq_self] at g
  simp only [ev, neg_neg] at g
  have t := ClassFieldsTheory.H.tate_ram (χ := χ⁻¹) (ψ := WeilDeligneTheory.psi x) (dx := dx x) (by rwa [ClassFieldsTheory.H.cond_inv])
  rw [ClassFieldsTheory.H.cond_inv] at t
  rw [epsilonFactor_half, epsilonFactor_half, ClassFieldsTheory.H.cond_inv, div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
    ← mul_inv_cancel₀ (TateFactors.tate_ne hχ), ← g, t, zpow_neg]
  push_cast; ring

theorem prod_epsilonFactor_pow_half (hδ : Continuous δ) (odd : Odd (orderOf δ)) : ∏ i ∈ range (orderOf δ), tateEpsilonFactor x (δ ^ i) (1 / 2) = 1 := by
  have one := pow_orderOf_eq_one δ
  have e : δ (-1) = 1 := by rw [← odd.neg_one_pow, map_pow]; exact DFunLike.congr_fun one _
  obtain ⟨k, hk⟩ := odd
  rw [hk, Finset.prod_range_succ', pow_zero, epsilonFactor_half_one, mul_one, two_mul, Finset.prod_range_add, ← Finset.prod_range_reflect,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i hi => ?_
  rw [show δ ^ (k + i + 1) = (δ ^ (k - 1 - i + 1))⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← pow_add, ← one]; congr 1; grind)]
  exact epsilonFactor_half_mul_inv (χ := δ ^ _) (hδ.pow _) (by rw [MonoidHom.pow_apply, e, one_pow])

variable (x y δ) in
structure Cuts : Prop where
  le : x.IsLocalExtension y
  cont : Continuous δ
  pos : 0 < orderOf δ
  ker : ∀ w : x.W, w.1 ∈ y.W ↔ δ (weilReciprocityMap x w) = 1

variable (x y χ χ') in
structure Res : Prop where
  cont : Continuous χ
  cont' : Continuous χ'
  eq : ∀ (w : x.W) (h : w.1 ∈ y.W), χ' (weilReciprocityMap y ⟨w, h⟩) = χ (weilReciprocityMap x w)

theorem Res.inv (r : Res x y χ χ') : Res x y χ⁻¹ χ'⁻¹ := ⟨r.1.inv, r.2.inv, fun w h => congrArg (·⁻¹) (r.3 w h)⟩

theorem Res.om (r : Res x y χ χ') (le : x.IsLocalExtension y) (s) : Res x y (χ * E.om x s) (χ' * E.om y s) := by
  refine ⟨r.1.mul (E.continuous_normQuasicharacter s), r.2.mul (E.continuous_normQuasicharacter s), fun w h => Units.ext ?_⟩
  obtain ⟨-, f, -, q, d, -⟩ := LocalCoefficients.Loc.WeilGroupRankOne.weil.sub x y le
  rw [← DefiniteUnitaryGroup.weilCharacter_apply, ← DefiniteUnitaryGroup.weilCharacter_apply, E.character_mul_normQuasicharacter rc, E.character_mul_normQuasicharacter rc, Pi.mul_apply, Pi.mul_apply, DefiniteUnitaryGroup.weilCharacter_apply, DefiniteUnitaryGroup.weilCharacter_apply, r.eq]
  change _ * (y.q : ℂ) ^ (deg y.k y.P w * s) = _ * (x.q : ℂ) ^ (deg x.k x.P w * s)
  rw [q, d _ h]; push_cast
  rw [mul_assoc, Complex.natCast_cpow_natCast_mul]

namespace Cuts
variable (c : Cuts x y δ) (r : Res x y χ χ')
include c r

theorem euler (s : ℂ) : 1 - sat y χ' * (y.q : ℂ) ^ s = ∏ i ∈ range (orderOf δ), (1 - sat x (χ * δ ^ i) * (x.q : ℂ) ^ s) := by
  obtain ⟨hW, f, f0, q, d, -⟩ := LocalCoefficients.Loc.WeilGroupRankOne.weil.sub x y c.le
  rw [q, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  generalize (x.q : ℂ) ^ s = T
  have S (i : ℕ) := sat_eq_iff (χ := χ * δ ^ i) (r.1.mul (c.cont.pow i))
  have key (z : ℂ) (z0 : z ≠ 0) : sat y χ' = z ^ f ↔ ∃ i < orderOf δ, sat x (χ * δ ^ i) = z := by
    lift z to ℂˣ using z0.isUnit
    have o (w : x.W) (h) : (z ^ f) ^ od (weilReciprocityMap y ⟨w, h⟩) = z ^ od (weilReciprocityMap x w) := by
      rw [ord_localReciprocity, ord_localReciprocity, d _ h, ← mul_neg, zpow_mul, zpow_natCast]
    simp only [← Units.val_pow_eq_pow_val, sat_eq_iff r.2, S]
    refine ⟨fun h => ?_, fun ⟨i, _, h⟩ => (rc.surj y).forall.2 fun ⟨w, m⟩ => ?_⟩
    · obtain ⟨i, lt, e⟩ := exists_pow (φ := δ.comp (weilReciprocityMap x)) (orderOf_rec δ ▸ c.pos) ((χ⁻¹ * unr x z).comp (weilReciprocityMap x))
        fun w e => inv_mul_eq_one.2 ((r.eq w ((c.ker w).2 e)).symm.trans ((h _).trans (o _ _)))
      exact ⟨i, orderOf_rec δ ▸ lt, (rc.surj x).forall.2 fun w => mul_eq_of_eq_inv_mul (e w)⟩
    · lift w to x.W using (hW.le m).1
      rw [o, r.eq, ← h]; simp [(c.ker w).1 m]
  have nz {a : ℂ} (h : 1 - a * T ≠ 1) : a ≠ 0 := by rintro rfl; simp at h
  have rt (i) (hi : i ∈ range (orderOf δ)) (h) := (key _ (nz h)).2 ⟨i, Finset.mem_range.1 hi, rfl⟩
  by_cases a0 : sat y χ' = 0
  · rw [Finset.prod_eq_one fun i hi => by_contra fun h => pow_ne_zero f (nz h) ((rt i hi h).symm.trans a0), a0]; ring
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (sat y χ') f0
  have b0 : b ≠ 0 := ne_zero_pow f0.ne' (hb ▸ a0)
  have := (Complex.isPrimitiveRoot_exp f f0.ne').pow_sub_pow_eq_prod_sub_mul 1 (b * T) f0
  rw [one_pow, mul_pow, hb] at this
  refine this.trans (Finset.prod_bij_ne_one (fun i _ _ => sat x (χ * δ ^ i) / b) (fun i hi h => ?_) (fun i hi h j hj _ e => ?_)
    (fun z hz h => ?_) fun i _ _ => by field_simp).symm
  · rw [Polynomial.mem_nthRootsFinset f0, div_pow, ← rt i hi h, hb, div_self a0]
  · exact pow_injOn_Iio_orderOf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) (mul_left_cancel (a := χ) (MonoidHom.ext fun u =>
      ((S i (.mk0 _ (nz h))).1 rfl u).trans ((S j (.mk0 _ (nz h))).1 ((div_left_inj' b0).1 e).symm u).symm))
  · rw [← mul_assoc] at h
    obtain ⟨i, lt, e⟩ := (key _ (nz h)).1 (by rw [mul_pow, (Polynomial.mem_nthRootsFinset f0 _).1 hz, one_mul, hb])
    exact ⟨i, Finset.mem_range.2 lt, e ▸ h, by rw [e, mul_div_cancel_right₀ _ b0]⟩

theorem inducedCharacter_eq_sum : induceCharacter x.W y.W (chQ y χ') = ∑ i ∈ range (orderOf δ), chQ x (χ * δ ^ i) := funext fun g => by
  by_cases m : g ∈ x.W
  swap; · simp [induceCharacter, chQ, subgroupExtendByZero₃, m]
  lift g to x.W using m
  have e (w : x.W) : chQ y χ' w = if δ (weilReciprocityMap x w) = 1 then (χ (weilReciprocityMap x w) : ℂ) else 0 := by
    split_ifs with h
    · rw [← r.eq w ((c.ker w).2 h), ← DefiniteUnitaryGroup.weilCharacter_apply]
    · simp [chQ, subgroupExtendByZero₃, mt (c.ker w).1 h]
  have n : (y.W.subgroupOf x.W).index = orderOf δ := by
    rw [show y.W.subgroupOf x.W = (δ.comp (weilReciprocityMap x)).ker from Subgroup.ext c.ker, Subgroup.index_ker,
      card_range (orderOf_rec δ ▸ c.pos), orderOf_rec]
  have := Subgroup.fintypeOfIndexNeZero (n ▸ c.pos.ne')
  rw [induceCharacter, subgroupExtendByZero₃, dif_pos g.2]
  simp only [e, map_mul, map_inv, inv_mul_cancel_comm, Subtype.coe_eta, Finset.sum_apply, DefiniteUnitaryGroup.weilCharacter_apply, MonoidHom.mul_apply, MonoidHom.pow_apply,
    Units.val_mul, Units.val_pow_eq_pow_val]
  split_ifs with h
  · simp [h, finsum_eq_sum_of_fintype, ← n, Subgroup.index]
  · rw [← Finset.mul_sum, geom_sum_eq (by simpa using h), ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one]; simp

theorem eps_inducedCharacter_eq_prod (s) : deligneEpsilon x (WeilDeligneTheory.psi x) (dx x) (induceCharacter x.W y.W (chQ y (χ' * E.om y s))) = ∏ i ∈ range (orderOf δ), tateEpsilonFactor x (χ * δ ^ i) s := by
  rw [c.inducedCharacter_eq_sum (r.om c.le s), E.e_sum del (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2 inferInstance _ fun i _ =>
    ⟨1, (rc.ch1 _ _).2 ⟨χ * E.om x s * δ ^ i, (r.om c.le s).1.mul (c.cont.pow i), rfl⟩⟩]
  exact Finset.prod_congr rfl fun i _ => by rw [epsilonFactor_eq_eps0 (χ := χ * δ ^ i) (r.1.mul (c.cont.pow i)), mul_right_comm χ]

theorem eps (odd : Odd (orderOf δ)) (s) : tateEpsilonFactor y χ' s = ∏ i ∈ range (orderOf δ), tateEpsilonFactor x (χ * δ ^ i) s := by
  have o : Res x y 1 1 := ⟨continuous_const, continuous_const, fun _ _ => rfl⟩
  have := (E.isEps del).ind x y _ _ (dx x) (dx y) 1 _ _ c.le (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2 (psi_tr c.le) inferInstance inferInstance
    ((rc.ch1 _ _).2 ⟨_, (r.om c.le s).2, rfl⟩) ((rc.ch1 _ _).2 ⟨_, (o.om c.le (1 / 2)).2, rfl⟩)
  rw [c.eps_inducedCharacter_eq_prod r, c.eps_inducedCharacter_eq_prod o, ← epsilonFactor_eq_eps0 r.2, ← epsilonFactor_eq_eps0 o.2, epsilonFactor_half_one] at this
  simpa only [one_mul, mul_one, prod_epsilonFactor_pow_half c.cont odd] using this.symm

theorem gam_eq (odd : Odd (orderOf δ)) (s) : gam y χ' s = ∏ i ∈ range (orderOf δ), gam x (χ * δ ^ i) s := by
  have i : Cuts x y δ⁻¹ := ⟨c.le, c.cont.inv, by rw [orderOf_inv]; exact c.pos, fun w => (c.ker w).trans inv_eq_one.symm⟩
  simp only [gam, c.eps r odd, c.euler r, i.euler r.inv, Finset.prod_div_distrib, Finset.prod_mul_distrib, orderOf_inv, mul_inv, inv_pow]

end Cuts
end ArtinSoluble.C.Zeta.CyclicExtensions
