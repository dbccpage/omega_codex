import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.BranchPointRepresentatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.TowerAction


section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.LA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {T : Pre0AtEveryPrime A}

theorem lb_inv_atEveryPrime {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d⁻¹ (T.a d z) = z := by
  rw [← decomposition_act_mul_atEveryPrime T (inv_mem hd) hd, inv_mul_cancel, decomposition_act_one_atEveryPrime]

theorem lb_inv2_atEveryPrime {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d (T.a d⁻¹ z) = z := by
  rw [← decomposition_act_mul_atEveryPrime T hd (inv_mem hd), mul_inv_cancel, decomposition_act_one_atEveryPrime]

theorem lb_ex_atEveryPrime {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) : ∃ O', T.GaussTowerMapsPlace d O O' := by
  have hm : ∀ z, z ∈ O.1.comap (towerActRingEquivAtEveryPrime T (inv_mem hd)).toRingHom ↔ T.a d⁻¹ z ∈ O.1 := fun z => by
    rw [← towerActRingEquiv_apply_atEveryPrime T (inv_mem hd)]; rfl
  refine ⟨⟨O.1.comap (towerActRingEquivAtEveryPrime T (inv_mem hd)).toRingHom, fun c => ?_, fun h => O.2.2 (eq_top_iff.2 fun z _ => ?_)⟩,
    hd, fun z => ?_⟩
  · rw [hm, decomposition_act_algebraMap_const_atEveryPrime T (inv_mem hd)]; exact O.2.1 c
  · rw [← lb_inv_atEveryPrime hd z, ← hm, h]; exact ValuationSubring.mem_top _
  · rw [hm, lb_inv_atEveryPrime hd]
variable {O O' O'' : Place (Qb p) T.KK} {d d' : X.F}

theorem lb_mv_inv_atEveryPrime (h : T.GaussTowerMapsPlace d O O') : T.GaussTowerMapsPlace d⁻¹ O' O := ⟨inv_mem h.1, fun z => by rw [h.2, lb_inv2_atEveryPrime h.1]⟩

theorem lb_mv_mul_atEveryPrime (h : T.GaussTowerMapsPlace d O O') (h' : T.GaussTowerMapsPlace d' O' O'') : T.GaussTowerMapsPlace (d' * d) O O'' :=
  ⟨mul_mem h'.1 h.1, fun z => by rw [h.2, h'.2, decomposition_act_mul_atEveryPrime T h'.1 h.1]⟩

theorem lb_mv_one_atEveryPrime (O : Place (Qb p) T.KK) : T.GaussTowerMapsPlace 1 O O := ⟨one_mem _, fun z => by rw [decomposition_act_one_atEveryPrime]⟩

theorem lb_comap_atEveryPrime (h : T.GaussTowerMapsPlace d O O') : O'.1.comap (towerActRingEquivAtEveryPrime T h.1).toRingHom = O.1 :=
  SetLike.ext fun z => by rw [h.2, ← towerActRingEquiv_apply_atEveryPrime T h.1]; rfl

theorem lb_lt_atEveryPrime (h : T.GaussTowerMapsPlace d O O') (z : T.KK) : O.1.valuation z < 1 ↔ O'.1.valuation (T.a d z) < 1 := by
  rw [← lb_comap_atEveryPrime h, comap_valuation_lt_one_iff₆, ← towerActRingEquiv_apply_atEveryPrime T h.1]; rfl

theorem lb_le_atEveryPrime (h : T.GaussTowerMapsPlace d O O') (z : T.KK) {t : T.KK} (ht : t ≠ 0) :
    O.1.valuation z ≤ O.1.valuation t ↔ O'.1.valuation (T.a d z) ≤ O'.1.valuation (T.a d t) := by
  rw [← lb_comap_atEveryPrime h, comap_valuation_le_iff₅ _ _ ht, ← towerActRingEquiv_apply_atEveryPrime T h.1, ← towerActRingEquiv_apply_atEveryPrime T h.1]; rfl

theorem lb_gen_atEveryPrime {V : Subgroup X.F} {ν : X.F} (h : T.GaussTowerMapsPlace d O O') (hd : d ∈ V) (hν : T.Gen V O ν) :
    T.Gen V O' (d * ν * d⁻¹) := by
  have hνD : ν ∈ T.D := ((hν.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))).2.1
  refine ⟨fun g => ?_, fun t s k ht hs => ?_⟩
  · rw [AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cyc_conj_iff_conj_mem, hν.1]
    refine ⟨fun h1 => ⟨?_, ?_⟩, fun h1 => ⟨mul_mem (mul_mem (inv_mem hd) h1.1) hd, ?_⟩⟩
    · simpa [mul_assoc] using mul_mem (mul_mem hd h1.1) (inv_mem hd)
    · simpa [mul_assoc] using lb_mv_mul_atEveryPrime (lb_mv_mul_atEveryPrime (lb_mv_inv_atEveryPrime h) h1.2) h
    · simpa [mul_assoc] using lb_mv_mul_atEveryPrime (lb_mv_mul_atEveryPrime h h1.2) (lb_mv_inv_atEveryPrime h)
  · have hfix : ∀ z ∈ T.M V, T.a d z = z := fun z hz => hz d ⟨h.1, hd⟩
    have ht' : T.Par V O t := ⟨ht.1, ht.2.1, by rw [lb_lt_atEveryPrime h, hfix t ht.1]; exact ht.2.2.1, fun z hz h1 => by
      rw [lb_lt_atEveryPrime h, hfix z hz] at h1
      rw [lb_le_atEveryPrime h _ ht.2.1, hfix z hz, hfix t ht.1]
      exact ht.2.2.2 z hz h1⟩
    have hs0 : s ^ p ^ k ≠ 0 := fun h0 => by
      rw [← map_pow, h0, map_zero] at hs
      exact ht.2.1 ((Valuation.zero_iff _).1 hs.symm)
    have hp : T.a d (T.a d⁻¹ s ^ p ^ k) = s ^ p ^ k := by
      rw [← towerActRingEquiv_apply_atEveryPrime T h.1, map_pow, towerActRingEquiv_apply_atEveryPrime, lb_inv2_atEveryPrime h.1]
    have h0 : T.a d⁻¹ s ^ p ^ k ≠ 0 := fun h0 => hs0 (by rw [← hp, h0, ← towerActRingEquiv_apply_atEveryPrime T h.1, map_zero])
    have h1 := hν.2 t (T.a d⁻¹ s) k ht' (by
      rw [← map_pow] at hs ⊢
      refine le_antisymm ?_ ?_
      · rw [lb_le_atEveryPrime h _ ht.2.1, hp, hfix t ht.1, hs]
      · rw [lb_le_atEveryPrime h _ h0, hp, hfix t ht.1, hs])
    rw [lb_lt_atEveryPrime h, ← towerActRingEquiv_apply_atEveryPrime T h.1, map_sub, map_div₀, towerActRingEquiv_apply_atEveryPrime, towerActRingEquiv_apply_atEveryPrime, towerActRingEquiv_apply_atEveryPrime, lb_inv2_atEveryPrime h.1,
      decomposition_act_algebraMap_const_atEveryPrime T h.1] at h1
    rwa [decomposition_act_mul_atEveryPrime T (mul_mem h.1 hνD) (inv_mem h.1), decomposition_act_mul_atEveryPrime T h.1 hνD]

theorem lb_normal_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F))
    [V'.Normal] : IsGalois (T.M V) (fixedIntermediateField₅AtEveryPrime T h) := by
  haveI := isGalois_tower_over_fixedField₂_atEveryPrime T V
  rw [← InfiniteGalois.normal_iff_isGalois]
  refine ⟨fun σ hσ τ => ?_⟩
  obtain ⟨a, rfl⟩ := infToTowerGaloisGroup_surjective_atEveryPrime T V hV σ
  obtain ⟨b, rfl⟩ := infToTowerGaloisGroup_surjective_atEveryPrime T V hV τ
  rw [← map_inv, ← map_mul, ← map_mul, infToTowerGaloisGroup_mem_fixingSubgroup_iff_atEveryPrime T h hV']
  exact Subgroup.Normal.conj_mem inferInstance _ ((infToTowerGaloisGroup_mem_fixingSubgroup_iff_atEveryPrime T h hV' a).1 hσ) _

theorem lb_pow_atEveryPrime {V V' : Subgroup X.F} (h : V' ≤ V) (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F))
    [V'.Normal] {e : Multiplicative ℤ_[p] →* X.F} (he : Continuous e)
    (hν : T.Gen V O (e (Multiplicative.ofAdd 1))) :
    T.Gen V' O (e (Multiplicative.ofAdd 1) ^ V'.relIndex (Cyc (e (Multiplicative.ofAdd 1)))) := by
  have hp : p.Prime := Fact.out
  haveI := isGalois_tower_over_fixedField₂_atEveryPrime T V
  haveI := lb_normal_atEveryPrime (T := T) h hV hV'
  haveI := finiteDimensional_ratFunc_fixedField₂_atEveryPrime T hV
  haveI : Finite (X.F ⧸ V') := V'.quotient_finite_of_isOpen hV'
  haveI : V'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : FiniteDimensional (T.M V) (fixedIntermediateField₅AtEveryPrime T h) := Module.finite_of_finrank_pos (by
    rw [finrank_fixedIntermediateField_eq_relIndex₂_atEveryPrime T h hV hV']; exact Nat.pos_of_ne_zero (relIndex_inf_ne_zero_of_isOpen₂_atEveryPrime T h hV'))
  obtain ⟨k, k1, k2, k3⟩ := exists_procyclic_pow_eq_inf_open he (V := V')
  set ν := e (Multiplicative.ofAdd 1) with hνe
  obtain ⟨t, ht, ht'⟩ := exists_uniformizer_isParameter_atEveryPrime T V hV O
  obtain ⟨s, r, s1, s2, s3, s4, s5, s6, -, -, s9, -⟩ := stabiliser_action_finite_level (placeBelowInFixedField_val_atEveryPrime T V O).symm ht (fixedIntermediateField₅AtEveryPrime T h)
  obtain ⟨j, rfl⟩ : ∃ j, r = p ^ j := by
    obtain ⟨n, hn⟩ := ga_proPGroup_atEveryPrime (X := X) V' hV' inferInstance
    rw [finrank_fixedIntermediateField_eq_relIndex₂_atEveryPrime T h hV hV', inf_comm T.D V', ← Subgroup.inf_relIndex_right, inf_assoc, ← inf_assoc T.D, inf_idem,
      Subgroup.inf_relIndex_right] at s4
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (s4.trans (hn ▸ V'.relIndex_dvd_index_of_normal _))
    exact ⟨j, hj⟩
  have hν1 := (hν.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  let ν0 : ↥(T.D ⊓ V) := ⟨ν, hν1.2.1, hν1.1⟩
  have hst : stabilisesValuationRing O.1 (infToTowerGaloisGroupAtEveryPrime T V ν0) := fun z => by rw [infToTowerGaloisGroup_apply_atEveryPrime]; exact hν1.2.2 z
  have hact : ∀ (s' : T.KK) (m : ℕ), O.1.valuation s' ^ p ^ m = O.1.valuation (t : T.KK) → ∀ n : ℕ,
      actsByConstant O.1 (infToTowerGaloisGroupAtEveryPrime T V (ν0 ^ n)) s' (algClosureRootOfUnity p m ^ n) := fun s' m h1 n => by
    have h0 : s' ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)] at h1
      exact ht'.2.1 ((Valuation.zero_iff _).1 h1.symm)
    rw [map_pow]
    refine acts_npow O.2.1 hst h0 ?_ n
    unfold actsByConstant congruentToConstant
    rw [infToTowerGaloisGroup_apply_atEveryPrime]
    exact hν.2 t s' m ht' h1
  have hkj : k = j := by
    have h1 := hact s j s5.symm
    have h2 : ν ^ p ^ j ∈ V' := by
      refine (infToTowerGaloisGroup_mem_fixingSubgroup_iff_atEveryPrime T h hV' (ν0 ^ p ^ j)).1 ((IntermediateField.mem_fixingSubgroup_iff _ _).2
        (s9 _ ?_ ?_))
      · rw [map_pow]; exact (valuationRingStabiliser O.1).pow_mem hst _
      · rw [← (epsK_isPrimitiveRoot p j).pow_eq_one]; exact h1 _
    have h3 : (ν0 ^ p ^ k : ↥(T.D ⊓ V)).1 ∈ V' :=
      ((k3 _).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))).1
    have h4 := h1 (p ^ k)
    unfold actsByConstant at h4
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 ((infToTowerGaloisGroup_mem_fixingSubgroup_iff_atEveryPrime T h hV' _).2 h3) s s1, div_self s2,
      ← map_one (algebraMap (Qb p) T.KK)] at h4
    have h5 := (epsK_isPrimitiveRoot p j).dvd_of_pow_eq_one _ (eq_of_congruentToConstant_algebraMap O.2.1 h4).symm
    rw [hνe, ← padicHom_natCast, k2, Nat.cast_pow, pow_dvd_pow_iff (Nat.cast_ne_zero.2 hp.ne_zero)
      PadicInt.prime_p.not_unit] at h2
    exact le_antisymm h2 ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h5)
  subst hkj
  rw [k1]
  refine ⟨fun g => ?_, fun t' s' m h1 h2 => ?_⟩
  · rw [k3, hν.1]
    exact ⟨fun h1 => ⟨h1.1, h1.2.2⟩, fun h1 => ⟨h1.1, h h1.1, h1.2⟩⟩
  have hs1 : O.1.valuation s < 1 := by
    by_contra hn
    exact absurd ht'.2.2.1 (not_lt.2 (by
      rw [show O.1.valuation (t : T.KK) = _ from s5]; exact one_le_pow₀ (not_lt.1 hn)))
  have hs0 : 0 < O.1.valuation s := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 s2)
  have h3 : O.1.valuation t' = O.1.valuation s := by
    refine le_antisymm ?_ (h1.2.2.2 s s1 hs1)
    obtain ⟨i, hi⟩ := s6 t' h1.1 h1.2.1
    have h4 := h1.2.2.1
    rw [hi] at h4 ⊢
    have h5 := (zpow_lt_one_iff_right_of_lt_one₀ hs0 hs1).1 h4
    exact (zpow_le_zpow_right_of_le_one₀ hs0 hs1.le (show (1 : ℤ) ≤ i by omega)).trans_eq (zpow_one _)
  have h6 := hact s' (m + k) (by rw [pow_add, pow_mul, h2, h3]; exact s5.symm) (p ^ k)
  rw [compatible_roots_pow_pow p (algClosureRootOfUnity p) (epsK_succ_pow p)] at h6
  unfold actsByConstant congruentToConstant at h6
  rwa [infToTowerGaloisGroup_apply_atEveryPrime] at h6

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.LA

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.LA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def ConjugateCuspPowerHomAtEveryPrime (A : ArithAtEveryPrime X) (c : Fin X.n) (t : X.F) : Multiplicative ℤ_[p] →* X.F :=
  (MulAut.conj t).toMonoidHom.comp (A.marked c).choose

theorem continuous_conjCuspPower_atEveryPrime (c : Fin X.n) (t : X.F) : Continuous (ConjugateCuspPowerHomAtEveryPrime A c t) :=
  (continuous_const.mul (A.marked c).choose_spec.1).mul continuous_const

theorem conjCuspPower_one_atEveryPrime (c : Fin X.n) (t : X.F) : ConjugateCuspPowerHomAtEveryPrime A c t (Multiplicative.ofAdd 1) = t * X.x c * t⁻¹ := by
  rw [← (A.marked c).choose_spec.2.1]; rfl

theorem conjCuspPower_injective_atEveryPrime (c : Fin X.n) (t : X.F) : Function.Injective (ConjugateCuspPowerHomAtEveryPrime A c t) :=
  (MulAut.conj t).injective.comp (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_inj p X.hyp.2.1 c _ (A.marked c).choose_spec.1
    (A.marked c).choose_spec.2.1)

theorem range_conjCuspPower_atEveryPrime (c : Fin X.n) (t : X.F) : (ConjugateCuspPowerHomAtEveryPrime A c t).range = Cyc (t * X.x c * t⁻¹) := by
  rw [range_padicHom_eq_procyclic (continuous_conjCuspPower_atEveryPrime c t), conjCuspPower_one_atEveryPrime]

theorem conjCuspPower_mul_mul_atEveryPrime (c : Fin X.n) (v t : X.F) {s : X.F} (hs : s ∈ Cyc (X.x c)) (a : Multiplicative ℤ_[p]) :
    ConjugateCuspPowerHomAtEveryPrime A c (v * t * s) a = v * ConjugateCuspPowerHomAtEveryPrime A c t a * v⁻¹ := by
  rw [← (A.marked c).choose_spec.2.1, ← range_padicHom_eq_procyclic (A.marked c).choose_spec.1] at hs
  obtain ⟨b, rfl⟩ := hs
  show v * t * _ * _ * _ = v * (t * _ * t⁻¹) * v⁻¹
  rw [mul_assoc (v * t), ← map_mul, mul_comm b a, map_mul]
  group
variable (T : PreAtEveryPrime A)

def gnAtEveryPrime (V : Subgroup X.F) (O : Place (Qb p) T.KK) : X.F := Classical.epsilon (T.Gen V O)

def cuAtEveryPrime (O : Place (Qb p) T.KK) : Fin X.n := (T.cusp O).choose

def tuAtEveryPrime (O : Place (Qb p) T.KK) : X.F := (T.cusp O).choose_spec.choose

def hhAtEveryPrime (V : Subgroup X.F) (O : Place (Qb p) T.KK) : ℤ_[p] :=
  Classical.epsilon fun h => ConjugateCuspPowerHomAtEveryPrime A (cuAtEveryPrime T O) (tuAtEveryPrime T O) (Multiplicative.ofAdd h) = gnAtEveryPrime T V O

def placesConjugateUnderAtEveryPrime (V : Subgroup X.F) (O O' : Place (Qb p) T.KK) : Prop := ∃ d ∈ V, T.GaussTowerMapsPlace d O O'

def IsBranchPlaceOverCuspAtEveryPrime (V : Subgroup X.F) (c : Fin X.n) (t : X.F) (O : Place (Qb p) T.KK) : Prop :=
  gnAtEveryPrime T V O ≠ 1 ∧ cuAtEveryPrime T O = c ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c), tuAtEveryPrime T O = v * t * s

theorem place_orbit_rel_equivalence_atEveryPrime (V : Subgroup X.F) : Equivalence (placesConjugateUnderAtEveryPrime T V) :=
  ⟨fun O => ⟨1, one_mem _, lb_mv_one_atEveryPrime O⟩, fun ⟨_, h1, h2⟩ => ⟨_, inv_mem h1, lb_mv_inv_atEveryPrime h2⟩,
    fun ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ => ⟨_, mul_mem h3 h1, lb_mv_mul_atEveryPrime h2 h4⟩⟩
variable {T} {V : Subgroup X.F} (hG : GaloisTheoryStatementAtEveryPrime p) (hV : IsOpen (V : Set X.F))
include hG hV

theorem stabiliserGenerator_spec_atEveryPrime (O : Place (Qb p) T.KK) : T.Gen V O (gnAtEveryPrime T V O) :=
  Classical.epsilon_spec ((hG X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2.exists

theorem stabiliserGenerator_eq_atEveryPrime {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) : gnAtEveryPrime T V O = ν :=
  ((hG X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2.unique (stabiliserGenerator_spec_atEveryPrime hG hV O) h

theorem stabiliserGenerator_mem_and_fixes_atEveryPrime (O : Place (Qb p) T.KK) : gnAtEveryPrime T V O ∈ V ∧ T.GaussTowerMapsPlace (gnAtEveryPrime T V O) O O :=
  ((stabiliserGenerator_spec_atEveryPrime hG hV O).1 _).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))

theorem conjCuspPower_exponent_eq_generator_atEveryPrime (O : Place (Qb p) T.KK) : ConjugateCuspPowerHomAtEveryPrime A (cuAtEveryPrime T O) (tuAtEveryPrime T O) (Multiplicative.ofAdd (hhAtEveryPrime T V O)) = gnAtEveryPrime T V O := by
  have h := (stabiliserGenerator_mem_and_fixes_atEveryPrime hG hV O).2
  have h1 : gnAtEveryPrime T V O ∈ Cyc (tuAtEveryPrime T O * X.x (cuAtEveryPrime T O) * (tuAtEveryPrime T O)⁻¹) :=
    (T.cusp O).choose_spec.choose_spec ⟨_, h.1⟩ rfl fun z => by rw [h.2, decomposition_act_eq_act_atEveryPrime T.toPre0AtEveryPrime h.1]
  rw [← range_conjCuspPower_atEveryPrime (A := A)] at h1
  exact Classical.epsilon_spec (p := fun h => ConjugateCuspPowerHomAtEveryPrime A (cuAtEveryPrime T O) (tuAtEveryPrime T O) (Multiplicative.ofAdd h) = gnAtEveryPrime T V O) h1
variable (hC : Cus_Cut_atEveryPrime p)
include hC

theorem cusp_and_exponent_eq_of_conjCuspPower_eq_atEveryPrime {O : Place (Qb p) T.KK} {c : Fin X.n} {t : X.F} {h : ℤ_[p]} (h0 : gnAtEveryPrime T V O ≠ 1)
    (h1 : ConjugateCuspPowerHomAtEveryPrime A c t (Multiplicative.ofAdd h) = gnAtEveryPrime T V O) :
    cuAtEveryPrime T O = c ∧ (∃ s ∈ Cyc (X.x c), tuAtEveryPrime T O = t * s) ∧ hhAtEveryPrime T V O = h := by
  have h2 := conjCuspPower_exponent_eq_generator_atEveryPrime hG hV O
  obtain ⟨h3, h4⟩ := (hC X A V hV).1 c (cuAtEveryPrime T O) t (tuAtEveryPrime T O) _ h0 (range_conjCuspPower_atEveryPrime (A := A) c t ▸ ⟨_, h1⟩)
    (range_conjCuspPower_atEveryPrime (A := A) _ _ ▸ ⟨_, h2⟩)
  subst h3
  refine ⟨rfl, ⟨_, h4, by group⟩, ?_⟩
  have h5 := conjCuspPower_mul_mul_atEveryPrime (A := A) (cuAtEveryPrime T O) 1 t h4 (Multiplicative.ofAdd (hhAtEveryPrime T V O))
  rw [one_mul, mul_inv_cancel_left, h2, one_mul, inv_one, mul_one, ← h1] at h5
  exact (Multiplicative.ofAdd.injective (conjCuspPower_injective_atEveryPrime _ _ h5)).symm

theorem generator_cusp_exponent_of_moves_atEveryPrime {O O' : Place (Qb p) T.KK} {d : X.F} (hd : d ∈ V) (h : T.GaussTowerMapsPlace d O O') (h0 : gnAtEveryPrime T V O ≠ 1) :
    gnAtEveryPrime T V O' = d * gnAtEveryPrime T V O * d⁻¹ ∧ gnAtEveryPrime T V O' ≠ 1 ∧ cuAtEveryPrime T O' = cuAtEveryPrime T O ∧
      (∃ s ∈ Cyc (X.x (cuAtEveryPrime T O)), tuAtEveryPrime T O' = d * tuAtEveryPrime T O * s) ∧ hhAtEveryPrime T V O' = hhAtEveryPrime T V O := by
  have h1 := stabiliserGenerator_eq_atEveryPrime hG hV (lb_gen_atEveryPrime h hd (stabiliserGenerator_spec_atEveryPrime hG hV O))
  have h2 : gnAtEveryPrime T V O' ≠ 1 := by rw [h1]; simpa using h0
  refine ⟨h1, h2, cusp_and_exponent_eq_of_conjCuspPower_eq_atEveryPrime hG hV hC h2 ?_⟩
  rw [h1, ← conjCuspPower_exponent_eq_generator_atEveryPrime hG hV O, ← conjCuspPower_mul_mul_atEveryPrime _ _ _ (one_mem _), mul_one]

theorem RC_mv_atEveryPrime {c : Fin X.n} {t : X.F} (O O' : Place (Qb p) T.KK) (h : IsBranchPlaceOverCuspAtEveryPrime T V c t O) (h' : placesConjugateUnderAtEveryPrime T V O O') :
    IsBranchPlaceOverCuspAtEveryPrime T V c t O' := by
  obtain ⟨d, hd, h1⟩ := h'
  obtain ⟨h2, rfl, v, hv, s, hs, h3⟩ := h
  obtain ⟨-, h4, h5, ⟨s', hs', h6⟩, -⟩ := generator_cusp_exponent_of_moves_atEveryPrime hG hV hC hd h1 h2
  exact ⟨h4, h5, d * v, mul_mem hd hv, s * s', mul_mem hs hs', by rw [h6, h3]; group⟩

theorem representsBranchPointsOverCusp_iff_atEveryPrime {c : Fin X.n} {t : X.F} (B : Finset (Place (Qb p) T.KK)) (h : Place (Qb p) T.KK → ℤ_[p]) :
    T.RepresentsBranchPointsOverCusp V (t * X.x c * t⁻¹) B h ↔ Reps (placesConjugateUnderAtEveryPrime T V) (IsBranchPlaceOverCuspAtEveryPrime T V c t) B ∧ ∀ O ∈ B, hhAtEveryPrime T V O = h O := by
  have e1 : ∀ v : X.F, v * (t * X.x c * t⁻¹) * v⁻¹ = v * t * X.x c * (v * t)⁻¹ := fun v => by group
  have k1 : ∀ O, IsBranchPlaceOverCuspAtEveryPrime T V c t O → ∃ v ∈ V, ConjugateCuspPowerHomAtEveryPrime A c (v * t) (Multiplicative.ofAdd (hhAtEveryPrime T V O)) = gnAtEveryPrime T V O := by
    rintro O ⟨-, rfl, v, hv, s, hs, h3⟩
    refine ⟨v, hv, ?_⟩
    rw [← conjCuspPower_exponent_eq_generator_atEveryPrime hG hV O, h3, conjCuspPower_mul_mul_atEveryPrime _ _ _ hs, ← conjCuspPower_mul_mul_atEveryPrime _ _ _ (one_mem _), mul_one]
  have k2 : ∀ O a, ∀ v ∈ V, gnAtEveryPrime T V O ≠ 1 → ConjugateCuspPowerHomAtEveryPrime A c (v * t) (Multiplicative.ofAdd a) = gnAtEveryPrime T V O →
      IsBranchPlaceOverCuspAtEveryPrime T V c t O ∧ hhAtEveryPrime T V O = a := fun O a v hv h0 h1 => by
    obtain ⟨h2, ⟨s, hs, h3⟩, h4⟩ := cusp_and_exponent_eq_of_conjCuspPower_eq_atEveryPrime hG hV hC h0 h1
    exact ⟨⟨h0, h2, v, hv, s, hs, h3⟩, h4⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    have k3 : ∀ O ∈ B, IsBranchPlaceOverCuspAtEveryPrime T V c t O ∧ hhAtEveryPrime T V O = h O := fun O hO => by
      obtain ⟨ν, v, hv, g1, g2, e, g3, g4, g5⟩ := h1 O hO
      obtain rfl := stabiliserGenerator_eq_atEveryPrime hG hV g1
      exact k2 O _ v hv g2 (by rw [← g5]; exact continuous_padicHom_ext (continuous_conjCuspPower_atEveryPrime _ _) g3 (by rw [conjCuspPower_one_atEveryPrime, g4, e1]) _)
    refine ⟨⟨fun O hO => (k3 O hO).1, fun O hO O' hO' ⟨d, hd, hm⟩ => h2 O hO O' hO' d hd hm, fun O hO => ?_⟩,
      fun O hO => (k3 O hO).2⟩
    obtain ⟨v, hv, h4⟩ := k1 O hO
    exact h3 O _ v hv (stabiliserGenerator_spec_atEveryPrime hG hV O) hO.1 (by rw [e1, ← range_conjCuspPower_atEveryPrime (A := A)]; exact ⟨_, h4⟩)
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨fun O hO => ?_, fun O hO O' hO' d hd hm => h2 O hO O' hO' ⟨d, hd, hm⟩, fun O ν v hv g1 g2 g3 => ?_⟩
    · obtain ⟨v, hv, h5⟩ := k1 O (h1 O hO)
      exact ⟨_, v, hv, stabiliserGenerator_spec_atEveryPrime hG hV O, (h1 O hO).1, _, continuous_conjCuspPower_atEveryPrime c (v * t), by rw [conjCuspPower_one_atEveryPrime, e1], h4 O hO ▸ h5⟩
    · obtain rfl := stabiliserGenerator_eq_atEveryPrime hG hV g1
      rw [e1, ← range_conjCuspPower_atEveryPrime (A := A)] at g3
      obtain ⟨a, ha⟩ := g3
      exact h3 O (k2 O a.toAdd v hv g2 ha).1

omit hC in
theorem lc_B0_atEveryPrime : ∃ B, Reps (placesConjugateUnderAtEveryPrime T V) (fun O => gnAtEveryPrime T V O ≠ 1) B := by
  obtain ⟨S, hS⟩ := T.ram
  haveI : Finite (X.F ⧸ V) := V.quotient_finite_of_isOpen hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  choose mv hmv using fun (d : T.D) O => lb_ex_atEveryPrime (T := T.toPre0AtEveryPrime) d.2 O
  refine lc_ex (place_orbit_rel_equivalence_atEveryPrime T V) _ (S := Set.image2 (fun (q : T.D ⧸ V.subgroupOf T.D) O => mv q.out⁻¹ O) Set.univ S)
    (Set.finite_univ.image2 _ S.finite_toSet) fun O hO => ?_
  have h := (stabiliserGenerator_mem_and_fixes_atEveryPrime hG hV O).2
  obtain ⟨O0, h0, e, he, h1⟩ := hS O ⟨_, h.1⟩ rfl
    (fun h2 => hO (CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl_injective ((congrArg Subtype.val h2).trans (map_one _).symm)))
    fun z => by rw [h.2, decomposition_act_eq_act_atEveryPrime T.toPre0AtEveryPrime h.1]
  have h2 : (e : CrossedProductGroupAtEveryPrime A) = CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl (e : CrossedProductGroupAtEveryPrime A).left := by ext <;> simp [he]
  let d : T.D := ⟨(e : CrossedProductGroupAtEveryPrime A).left, show CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl _ ∈ T.E from h2 ▸ e.2⟩
  have h3 : T.GaussTowerMapsPlace d O0 O := ⟨d.2, fun z => by
    rw [h1, decomposition_act_eq_act_atEveryPrime T.toPre0AtEveryPrime d.2]
    congr! 3
    exact Subtype.ext h2⟩
  let q : T.D ⧸ V.subgroupOf T.D := QuotientGroup.mk d⁻¹
  have h4 : d * q.out ∈ V.subgroupOf T.D := by
    have := QuotientGroup.eq.1 (q.out_eq.symm : QuotientGroup.mk d⁻¹ = _)
    rwa [inv_inv] at this
  exact ⟨_, ⟨q, trivial, O0, h0, rfl⟩, _, h4, by simpa using lb_mv_mul_atEveryPrime (lb_mv_inv_atEveryPrime (hmv q.out⁻¹ O0)) h3⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.LA

end
