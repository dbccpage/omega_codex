import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.CyclicExtensions.Local
noncomputable section
open scoped Classical
namespace ArtinAllFields.RankOneForms.Tate
open WeilDeligneTheory WeilDeligneTheory.F ArtinSoluble.C.Zeta ArtinSoluble.C.Zeta.TateFactors ArtinSoluble.C.Zeta.CyclicExtensions MeasureTheory
variable {x y : WeilDeligneTheory.Pt} {χ : x.Kˣ →* ℂˣ} {χ' : y.Kˣ →* ℂˣ} {H : Subgroup x.Kˣ} {B : Finset (x.Kˣ →* ℂˣ)}

theorem exists_dual {A : Type} [CommGroup A] (H : Subgroup A) [H.FiniteIndex] : ∃ B : Finset (A →* ℂˣ),
    (∀ β, β ∈ B ↔ ∀ u ∈ H, β u = 1) ∧ ∀ u, ∑ β ∈ B, (β u : ℂ) = if u ∈ H then (H.index : ℂ) else 0 := by
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (A ⧸ H) ℂ
  have := Finite.of_equiv _ e.symm.toEquiv
  have := Fintype.ofFinite (A ⧸ H →* ℂˣ)
  refine ⟨Finset.univ.image (MonoidHom.comp · (QuotientGroup.mk' H)), fun β => Finset.mem_image.trans
    ⟨?_, fun h => ⟨QuotientGroup.lift H β h, Finset.mem_univ _, rfl⟩⟩, fun u => ?_⟩
  · rintro ⟨β, -, rfl⟩ u m; simp [(QuotientGroup.eq_one_iff u).2 m]
  rw [Finset.sum_image fun _ _ _ _ => (MonoidHom.cancel_right (QuotientGroup.mk'_surjective H)).1]
  split_ifs with m
  · simp [(QuotientGroup.eq_one_iff u).2 m, Subgroup.index, ← Nat.card_congr e.toEquiv]
  obtain ⟨β, ne⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (A ⧸ H) ℂ (mt (QuotientGroup.eq_one_iff u).1 m)
  exact sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (MonoidHom.eval (u : A ⧸ H))) fun h => ne (Units.ext (DFunLike.congr_fun h β))

theorem tateEpsilon_mul_inv₂ (hχ : Continuous χ) : χ (-1) * (tateEpsilonFactor x χ (1 / 2) * tateEpsilonFactor x χ⁻¹ (1 / 2)) = 1 := by
  by_cases h : WeilDeligneTheory.cond x χ = 0
  · have e : χ (-1) = 1 := (ClassFieldsTheory.H.cond_zero hχ).1 h _ (by simp [mem_completionUnits_iff_ord, od])
    rw [epsilonFactor_half_mul_inv hχ e, e]; simp
  have g := gauss_ram hχ h (-(WeilDeligneTheory.cond x χ + dif x))
  have ev (n z) : ClassFieldsTheory.H.sh χ⁻¹ n (-z) = χ (-1) * ClassFieldsTheory.H.sh χ⁻¹ n z := by
    have ev (h k) : χ (Units.mk0 (-z) h) = χ (-1) * χ (Units.mk0 z k) := by
      rw [show Units.mk0 (-z) h = -1 * Units.mk0 z k from Units.ext (by simp), map_mul]
    by_cases z0 : z = 0
    · simp [ClassFieldsTheory.H.sh, ClassFieldsTheory.H.cz, z0]
    · simp [ClassFieldsTheory.H.sh, ClassFieldsTheory.H.cz, z0, ev _ z0]
  rw [if_pos rfl, TateFactors.gauss_eq hχ, ← integral_neg_eq_self] at g
  simp only [ev, neg_neg, mul_assoc, integral_const_mul] at g
  have t := ClassFieldsTheory.H.tate_ram (χ := χ⁻¹) (ψ := WeilDeligneTheory.psi x) (dx := dx x) (by rwa [ClassFieldsTheory.H.cond_inv])
  rw [ClassFieldsTheory.H.cond_inv] at t
  rw [epsilonFactor_half, epsilonFactor_half, ClassFieldsTheory.H.cond_inv, div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
    ← mul_inv_cancel₀ (TateFactors.tate_ne hχ), ← g, t, zpow_neg]
  push_cast; ring

variable (x y H B) in
structure Class : Prop where
  le : x.IsLocalExtension y
  ker : ∀ w : x.W, w.1 ∈ y.W ↔ weilReciprocityMap x w ∈ H
  cont : ∀ β ∈ B, Continuous β
  mem : ∀ β, β ∈ B ↔ ∀ u ∈ H, β u = 1
  sum : ∀ u, ∑ β ∈ B, (β u : ℂ) = if u ∈ H then (H.index : ℂ) else 0

variable (B) in
def lam : ℂ := ∏ β ∈ B, tateEpsilonFactor x β (1 / 2)

namespace Class
variable (c : Class x y H B) (r : CyclicExtensions.Res x y χ χ')
include c

theorem prod_inv (f : (x.Kˣ →* ℂˣ) → ℂ) : ∏ β ∈ B, f β⁻¹ = ∏ β ∈ B, f β :=
  Finset.prod_equiv (Equiv.inv _) (by simp [c.mem]) fun _ _ => rfl

theorem lam_pow : lam B ^ 4 = 1 := by
  rw [show lam B ^ 4 = (lam B * ∏ β ∈ B, tateEpsilonFactor x β⁻¹ (1 / 2)) ^ 2 by rw [c.prod_inv (tateEpsilonFactor x · (1 / 2)), lam]; ring,
    lam, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun β m => ?_
  rw [eq_inv_of_mul_eq_one_right (tateEpsilon_mul_inv₂ (c.cont β m)), inv_pow, ← Units.val_pow_eq_pow_val, ← map_pow]; simp

include r

theorem euler (s : ℂ) : 1 - sat y χ' * (y.q : ℂ) ^ s = ∏ β ∈ B, (1 - sat x (χ * β) * (x.q : ℂ) ^ s) := by
  obtain ⟨hW, f, f0, q, d, -⟩ := LocalCoefficients.Loc.WeilGroupRankOne.weil.sub x y c.le
  rw [q, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  generalize (x.q : ℂ) ^ s = T
  have S {β} (m) := sat_eq_iff (χ := χ * β) (r.1.mul (c.cont β m))
  have key (z : ℂ) (z0 : z ≠ 0) : sat y χ' = z ^ f ↔ ∃ β ∈ B, sat x (χ * β) = z := by
    lift z to ℂˣ using z0.isUnit
    have o (w : x.W) (h) : (z ^ f) ^ od (weilReciprocityMap y ⟨w, h⟩) = z ^ od (weilReciprocityMap x w) := by
      rw [CyclicExtensions.ord_localReciprocity, CyclicExtensions.ord_localReciprocity, d _ h, ← mul_neg, zpow_mul, zpow_natCast]
    rw [← Units.val_pow_eq_pow_val, sat_eq_iff r.2]
    refine ⟨fun h => ?_, fun ⟨β, hβ, h⟩ => (rc.surj y).forall.2 fun ⟨w, m⟩ => ?_⟩
    · have m := (c.mem (χ⁻¹ * CyclicExtensions.unr x z)).2 ((rc.surj x).forall.2
        fun w e => inv_mul_eq_one.2 ((r.eq w ((c.ker w).2 e)).symm.trans ((h _).trans (o _ _))))
      exact ⟨_, m, (S m z).2 fun u => mul_inv_cancel_left _ _⟩
    · lift w to x.W using (hW.le m).1
      rw [o, r.eq, ← (S hβ z).1 h]; simp [(c.mem β).1 hβ _ ((c.ker w).1 m)]
  have nz {a : ℂ} (h : 1 - a * T ≠ 1) : a ≠ 0 := by rintro rfl; simp at h
  have rt (i) (hi : i ∈ B) (h) := (key _ (nz h)).2 ⟨i, hi, rfl⟩
  by_cases a0 : sat y χ' = 0
  · rw [Finset.prod_eq_one fun i hi => by_contra fun h => pow_ne_zero f (nz h) ((rt i hi h).symm.trans a0), a0]; ring
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (sat y χ') f0
  have b0 : b ≠ 0 := ne_zero_pow f0.ne' (hb ▸ a0)
  have := (Complex.isPrimitiveRoot_exp f f0.ne').pow_sub_pow_eq_prod_sub_mul 1 (b * T) f0
  rw [one_pow, mul_pow, hb] at this
  refine this.trans (Finset.prod_bij_ne_one (fun i _ _ => sat x (χ * i) / b) (fun i hi h => ?_) (fun i hi h j hj _ e => ?_)
    (fun z hz h => ?_) fun i _ _ => by field_simp).symm
  · rw [Polynomial.mem_nthRootsFinset f0, div_pow, ← rt i hi h, hb, div_self a0]
  · exact mul_left_cancel (a := χ) (MonoidHom.ext fun u =>
      ((S hi (.mk0 _ (nz h))).1 rfl u).trans ((S hj (.mk0 _ (nz h))).1 ((div_left_inj' b0).1 e).symm u).symm)
  · rw [← mul_assoc] at h
    obtain ⟨i, m, e⟩ := (key _ (nz h)).1 (by rw [mul_pow, (Polynomial.mem_nthRootsFinset f0 _).1 hz, one_mul, hb])
    exact ⟨i, m, e ▸ h, by rw [e, mul_div_cancel_right₀ _ b0]⟩

theorem inducedCharacter_eq_sum₃ : induceCharacter x.W y.W (chQ y χ') = ∑ β ∈ B, chQ x (χ * β) := funext fun g => by
  by_cases m : g ∈ x.W
  swap; · simp [induceCharacter, chQ, subgroupExtendByZero₃, m]
  lift g to x.W using m
  have e (w : x.W) : chQ y χ' w = if weilReciprocityMap x w ∈ H then (χ (weilReciprocityMap x w) : ℂ) else 0 := by
    split_ifs with h
    · rw [← r.eq w ((c.ker w).2 h), ← DefiniteUnitaryGroup.weilCharacter_apply]
    · simp [chQ, subgroupExtendByZero₃, mt (c.ker w).1 h]
  have n : (y.W.subgroupOf x.W).index = H.index := by
    rw [show y.W.subgroupOf x.W = H.comap (weilReciprocityMap x) from Subgroup.ext c.ker, H.index_comap_of_surjective (rc.surj x)]
  have := ClassFieldsTheory.D.weilGroup_subgroupOf_finiteIndex c.le
  have := Fintype.ofFinite (x.W ⧸ y.W.subgroupOf x.W)
  rw [induceCharacter, subgroupExtendByZero₃, dif_pos g.2]
  simp only [e, map_mul, map_inv, inv_mul_cancel_comm, Subtype.coe_eta, Finset.sum_apply, DefiniteUnitaryGroup.weilCharacter_apply, MonoidHom.mul_apply, Units.val_mul,
    ← Finset.mul_sum, c.sum, ← n]
  split_ifs <;> simp [finsum_eq_sum_of_fintype, Subgroup.index, mul_comm]

theorem epsilon_induced_eq_prod_tateEpsilon (s) : deligneEpsilon x (WeilDeligneTheory.psi x) (dx x) (induceCharacter x.W y.W (chQ y (χ' * E.om y s))) = ∏ β ∈ B, tateEpsilonFactor x (χ * β) s := by
  rw [c.inducedCharacter_eq_sum₃ (r.om c.le s), E.e_sum del (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2 inferInstance _ fun β m =>
    ⟨1, (rc.ch1 _ _).2 ⟨χ * E.om x s * β, (r.om c.le s).1.mul (c.cont β m), rfl⟩⟩]
  exact Finset.prod_congr rfl fun β m => by rw [epsilonFactor_eq_eps0 (χ := χ * β) (r.1.mul (c.cont β m)), mul_right_comm χ]

theorem eps (s) : ∏ β ∈ B, tateEpsilonFactor x (χ * β) s = lam B * tateEpsilonFactor y χ' s := by
  have o : CyclicExtensions.Res x y 1 1 := ⟨continuous_const, continuous_const, fun _ _ => rfl⟩
  have := (E.isEps del).ind x y _ _ (dx x) (dx y) 1 _ _ c.le (LocalCoefficients.Loc.WeilGroupRankOne.psi.std x).2 (psi_tr c.le) inferInstance inferInstance
    ((rc.ch1 _ _).2 ⟨_, (r.om c.le s).2, rfl⟩) ((rc.ch1 _ _).2 ⟨_, (o.om c.le (1 / 2)).2, rfl⟩)
  rw [c.epsilon_induced_eq_prod_tateEpsilon r, c.epsilon_induced_eq_prod_tateEpsilon o, ← epsilonFactor_eq_eps0 r.2, ← epsilonFactor_eq_eps0 o.2, epsilonFactor_half_one] at this
  simpa only [one_mul, mul_one, lam] using this

theorem gam_eq (s) : ∏ β ∈ B, gam x (χ * β) s = lam B * gam y χ' s := by
  rw [gam, c.euler r.inv, ← c.prod_inv fun β => 1 - sat x (χ⁻¹ * β) * (x.q : ℂ) ^ (-(1 - s))]
  simp only [gam, c.eps r, c.euler r, Finset.prod_div_distrib, Finset.prod_mul_distrib, mul_inv]
  ring

end Class
end ArtinAllFields.RankOneForms.Tate
