import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part06
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Multiplicative IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.A AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_injective_hom_onto_rootsOfUnity (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] {n : ℕ} (n0 : n ≠ 0) : ∃ e : Multiplicative (ZMod n) →* K, Function.Injective e ∧ (∀ z, e z ^ n = 1) ∧
    ∀ w : L, w ^ n = 1 → ∃ z, w = algebraMap K L (e z) := by
  have : NeZero n := ⟨n0⟩
  have : NeZero (n : K) := ⟨Nat.cast_ne_zero.2 n0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  refine ⟨(AddChar.zmodChar n hζ.pow_eq_one).toMonoidHom, fun a b t => toAdd.injective (ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) t)), fun z => ?_, fun w hw => ?_⟩
  · show (ζ ^ _) ^ n = 1
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  · obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hw
    exact ⟨ofAdd i, by rw [← map_pow]; exact congrArg _ (AddChar.zmodChar_apply' hζ.pow_eq_one i).symm⟩
variable (km : Z.TowerLayersStatement) {p : ℕ} [Fact p.Prime] (X : Fr p) (O : OpenSubgroup X.P) {n : ℕ}
def LyR (n : ℕ) (f : X.T.KK) : Prop := ∀ P : Place (Qb p) X.T.KK, ∃ u, P.1.valuation f = P.1.valuation u ^ n
include km
theorem Du_iff_ne_zero_mem_LyR (n0 : n ≠ 0) (f : X.T.KK) : CurvesPositiveChar.DividesOrders (fx (Qb p) X.T.af O) n f ↔ f ≠ 0 ∧ f ∈ fx (Qb p) X.T.af O ∧ LyR X n f := by
  obtain ⟨-, -, ⟨_, _, _, -⟩, -, -, -, hv, -⟩ := km p X O _ rfl
  obtain ⟨o1, o2⟩ := level_places_extend_and_restrict X.T O.toSubgroup O.isOpen
  refine and_congr_right fun f0 => ⟨fun ⟨m, d⟩ => ⟨m, fun P => ?_⟩, fun ⟨m, r⟩ => ⟨m, fun V => ?_⟩⟩
  · obtain ⟨V, hV⟩ := o2 P
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    obtain ⟨k, hk⟩ := d V
    have := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_spec V (f := ⟨f, m⟩) ht fun o => f0 (congrArg Subtype.val o)
    rw [hk, mul_comm, zpow_mul, zpow_natCast, ← map_zpow₀, ← map_pow, ← (valuation_comap_isEquiv_of_comap_eq _ hV).eq_iff, Valuation.comap_apply, map_pow, Valuation.comap_apply] at this
    exact ⟨_, this⟩
  · obtain ⟨P, hV⟩ := o1 V
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    obtain ⟨u, hu⟩ := r P
    obtain ⟨w, mw, hw⟩ := hv P.1 (place_of_ne_top_of_isAlgClosed P.2.2 P.2.1) u
    have e : V.1.valuation ⟨f, m⟩ = V.1.valuation (⟨w, mw⟩ ^ n) := (valuation_comap_isEquiv_of_comap_eq _ hV).eq_iff.1 (by rw [map_pow]; exact hw ▸ hu)
    have w0 : (⟨w, mw⟩ : fx (Qb p) X.T.af O) ≠ 0 := fun o => by
      rw [o, zero_pow n0, map_zero, map_eq_zero] at e
      exact f0 (congrArg Subtype.val e)
    rw [map_pow, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_spec V ht w0, ← zpow_natCast, ← zpow_mul] at e
    exact ⟨_, (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_eq_of_val V ht e).trans (mul_comm _ _)⟩
theorem exists_kummer_element_of_locallyConstant (e : Multiplicative (ZMod n) →* Qb p) (h : ∀ z, e z ^ n = 1) (φ : O.toSubgroup →* Multiplicative (ZMod n)) (c : IsLocallyConstant φ) :
    ∃ y ≠ 0, y ^ n ∈ fx (Qb p) X.T.af O ∧ ∀ d : O.toSubgroup, X.T.af d y = e (φ d) • y := by
  obtain ⟨y, y0, hy⟩ := (km p X O _ rfl).2.2.2.2.2.2.2 (e.comp φ) (c.comp e)
  exact ⟨y, y0, (tower_mem_fixedField_iff X.T _ _).2 fun d m => by rw [map_pow, hy ⟨d, m⟩, smul_pow, MonoidHom.comp_apply, h, one_smul], hy⟩
theorem exists_prime_root_in_tower {l : ℕ} (hl : l.Prime) {f : X.T.KK} (f0 : f ≠ 0) (r : LyR X l f) : ∃ y, y ^ l = f := by
  classical
  have := Fact.mk hl
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_fixes X.T.lin.2 f
  let O := N.toOpenSubgroup
  have m : f ∈ fx (Qb p) X.T.af O := (tower_mem_fixedField_iff X.T _ f).2 hN
  obtain ⟨-, -, ⟨_, _, _, hg⟩, -⟩ := km p X O _ rfl
  obtain ⟨φ, c, s, -⟩ := layer_property_of_primes (X.sq.2 O) l hl.ne_zero
  generalize O.toSubgroup.index * (X.g - 1) + 1 = h at hg φ c s
  obtain ⟨e, ie, en, es⟩ := exists_injective_hom_onto_rootsOfUnity (Qb p) X.T.KK hl.ne_zero
  choose y y0 ym hy using fun j : Fin (h + h) => exists_kummer_element_of_locallyConstant km X O e en _ (c (finSumFinEquiv.symm j))
  by_contra nr
  refine absurd (AbsoluteGrothendieck.ClassGroupPTorsion.picardClassesAndDivisors_holds l (Qb p) (fx (Qb p) X.T.af O) (h + h + 1) (Fin.cons ⟨f, m⟩ fun j => ⟨_, ym j⟩) ⟨fun i => i.cases (fun o => f0 (congrArg Subtype.val o)) fun j o => pow_ne_zero l (y0 j) (congrArg Subtype.val o), ?_⟩
    fun i => i.cases ((Du_iff_ne_zero_mem_LyR km X O hl.ne_zero f).2 ⟨f0, m, r⟩).2.2 fun j => ((Du_iff_ne_zero_mem_LyR km X O hl.ne_zero _).2 ⟨pow_ne_zero l (y0 j), ym j, fun P => ⟨_, map_pow ..⟩⟩).2.2) (by omega)
  rintro a ⟨g, hg⟩
  have Y0 : ∏ j, y j ^ a j.succ ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (y0 j)
  have k : f ^ a 0 = (g.1 / ∏ j, y j ^ a j.succ) ^ l := by
    have := congrArg Subtype.val hg
    rw [Fin.prod_univ_succ] at this
    rw [div_pow, eq_div_iff (pow_ne_zero _ Y0), ← Finset.prod_pow]
    simpa [pow_right_comm _ l] using this
  have a0 : l ∣ a 0 := by
    by_contra t
    obtain ⟨u, v, w⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 t)
    refine nr ⟨f ^ u * (g.1 / ∏ j, y j ^ a j.succ) ^ v, ?_⟩
    rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm v, zpow_mul _ _ v, zpow_natCast, ← k, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ f0, mul_comm _ v, w, zpow_one]
  refine fun i => i.cases a0 fun j => ?_
  obtain ⟨b, hb⟩ := a0
  have g0 : g.1 ≠ 0 := fun o => pow_ne_zero _ f0 (k.trans (by rw [o, zero_div, zero_pow hl.ne_zero]))
  obtain ⟨z, hz⟩ := es (f ^ b / (g.1 / ∏ j, y j ^ a j.succ)) (by rw [div_pow, ← k, hb, ← pow_mul, mul_comm, div_self (pow_ne_zero _ f0)])
  have Ym : ∏ j, y j ^ a j.succ ∈ fx (Qb p) X.T.af O := by
    have := div_mem (mul_mem (IntermediateField.algebraMap_mem _ (e z)) g.2) (pow_mem m b)
    rwa [← hz, show ∀ Y : X.T.KK, f ^ b / (g.1 / Y) * g.1 / f ^ b = Y from fun Y => by field_simp] at this
  obtain ⟨x, hx⟩ := s (Pi.single (finSumFinEquiv.symm j) 1)
  have t := (tower_mem_fixedField_iff X.T _ _).1 Ym x x.2
  simp only [map_prod, map_pow, hy, hx, Algebra.smul_def, mul_pow, Finset.prod_mul_distrib, mul_eq_right₀ Y0] at t
  rw [Finset.prod_eq_single j (fun i _ o => by rw [Pi.single_eq_of_ne (finSumFinEquiv.symm.injective.ne o)]; simp) (by simp), Pi.single_eq_same, ← map_pow, ← map_pow, map_eq_one_iff _ (algebraMap (Qb p) _).injective,
    map_eq_one_iff _ ie, ← ofAdd_nsmul, nsmul_one, ofAdd_eq_one, ZMod.natCast_eq_zero_iff] at t
  exact t
theorem exists_pow_eq_of_LyR (n : ℕ) : n ≠ 0 → ∀ f ≠ 0, LyR X n f → ∃ y, y ^ n = f := by
  refine induction_on_primes (motive := fun n => n ≠ 0 → ∀ f ≠ 0, LyR X n f → ∃ y, y ^ n = f) (fun z => (z rfl).elim) (fun _ f _ _ => ⟨f, pow_one f⟩) (fun l m hl ih n0 f f0 r => ?_) n
  obtain ⟨y, rfl⟩ := exists_prime_root_in_tower km X hl f0 fun P => (r P).elim fun u t => ⟨u ^ m, by rw [t, map_pow, pow_mul']⟩
  obtain ⟨z, rfl⟩ := ih (right_ne_zero_of_mul n0) y (fun o => f0 (by rw [o, zero_pow hl.ne_zero])) fun P => (r P).imp fun u t => by
    rwa [map_pow, pow_mul', pow_left_inj₀ zero_le zero_le hl.ne_zero] at t
  exact ⟨z, pow_mul' ..⟩
theorem Du_iff_ne_zero_mem_exists_pow_eq (n0 : n ≠ 0) (f : X.T.KK) : CurvesPositiveChar.DividesOrders (fx (Qb p) X.T.af O) n f ↔ f ≠ 0 ∧ f ∈ fx (Qb p) X.T.af O ∧ ∃ y, y ^ n = f :=
  (Du_iff_ne_zero_mem_LyR km X O n0 f).trans (and_congr_right fun f0 => and_congr_right' ⟨exists_pow_eq_of_LyR km X n n0 f f0, by rintro ⟨y, rfl⟩ P; exact ⟨y, map_pow ..⟩⟩)
theorem fixedField_Lw_eq_adjoin_roots (n0 : n ≠ 0) : fx (Qb p) X.T.af (Lw O.toSubgroup n) = adjoin (Qb p) {y | CurvesPositiveChar.DividesOrders (fx (Qb p) X.T.af O) n (y ^ n)} := by
  obtain ⟨e, ie, en, es⟩ := exists_injective_hom_onto_rootsOfUnity (Qb p) X.T.KK n0
  have sub : ∀ y ≠ 0, y ^ n ∈ fx (Qb p) X.T.af O → y ∈ adjoin (Qb p) {y | CurvesPositiveChar.DividesOrders (fx (Qb p) X.T.af O) n (y ^ n)} := fun y y0 m =>
    subset_adjoin _ _ ((Du_iff_ne_zero_mem_exists_pow_eq km X O n0 _).2 ⟨pow_ne_zero _ y0, m, y, rfl⟩)
  refine le_antisymm (fun a ma => ?_) (adjoin_le_iff.2 fun y ⟨y0, m, _⟩ => (tower_mem_fixedField_iff X.T _ y).2 fun d md => ?_)
  · generalize adjoin (Qb p) {y | CurvesPositiveChar.DividesOrders (fx (Qb p) X.T.af O) n (y ^ n)} = E at sub
    have le : fx (Qb p) X.T.af O ≤ E := fun y m => (em (y = 0)).elim (fun o => o ▸ zero_mem E) fun o => sub y o (pow_mem m n)
    have key : ∀ F E : IntermediateField (Qb p) X.T.KK, F ≤ E → IsGalois F X.T.KK → ∀ a : X.T.KK,
        (∀ σ : X.T.KK ≃ₐ[F] X.T.KK, (∀ y ∈ E, σ y = y) → σ a = a) → a ∈ E := fun F E le _ a h => by
      let _ : Algebra F E := (inclusion le).toRingHom.toAlgebra
      have : IsScalarTower F E X.T.KK := IsScalarTower.of_algebraMap_eq fun x => (coe_inclusion le x).symm
      have : IsGalois E X.T.KK := IsGalois.tower_top_of_isGalois F _ _
      obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) a).2 fun σ =>
        h (σ.restrictScalars F) fun y m => σ.commutes ⟨y, m⟩
      exact b.2
    refine key _ E le (km p X O _ rfl).2.2.2.1 a fun σ hσ => ?_
    obtain ⟨d, hd, t⟩ := (km p X O _ rfl).2.2.2.2.1 σ
    refine (t a).trans ((tower_mem_fixedField_iff X.T _ a).1 ma d ((mem_Lw_iff_locallyConstant (d := ⟨d, hd⟩)).2 fun f c => ?_))
    obtain ⟨y, y0, ym, hy⟩ := exists_kummer_element_of_locallyConstant km X O e en f c
    have := ((t y).trans (hy ⟨d, hd⟩)).symm.trans (hσ y (sub y y0 ym))
    exact (map_eq_one_iff _ ie).1 (smul_left_injective _ y0 (this.trans (one_smul _ y).symm))
  · have y1 : y ≠ 0 := fun o => y0 (by rw [o, zero_pow n0])
    choose f hf using fun d : O.toSubgroup => es (X.T.af d y / y) (by rw [div_pow, ← map_pow, (tower_mem_fixedField_iff X.T _ _).1 m d d.2, div_self y0])
    simp only [div_eq_iff y1] at hf
    have inj : Function.Injective fun z => algebraMap (Qb p) X.T.KK (e z) * y := fun _ _ o => ie ((algebraMap (Qb p) _).injective (mul_right_cancel₀ y1 o))
    have := (mem_Lw_iff_locallyConstant (d := ⟨d, Lw_le_self md⟩)).1 md (.mk' f fun a b => inj (by
      show _ * _ = _ * _
      rw [← hf, Subgroup.coe_mul, map_mul, RingAut.mul_apply, hf, map_mul, X.T.lin.1, hf, map_mul, map_mul]; ring))
      (IsLocallyConstant.desc _ _ (by convert (isLocallyConstant_orbit_map₂ X.T.lin.2 y).comp_continuous (continuous_subtype_val (p := (· ∈ O.toSubgroup))) using 1; exact funext fun d => (hf d).symm) inj)
    rw [hf ⟨d, Lw_le_self md⟩, show f _ = 1 from this, map_one, map_one, one_mul]
omit km in
theorem relfinrank_fixedField_eq_relIndex {O' : OpenSubgroup X.P} (h : O' ≤ O) : relfinrank (fx (Qb p) X.T.af O) (fx _ X.T.af O') = O'.toSubgroup.relIndex O := by
  have a := relfinrank_mul_relfinrank (tower_fixedField_top_le X.T O) (show fx (Qb p) X.T.af O ≤ fx _ X.T.af O' from fun z m => (tower_mem_fixedField_iff X.T _ z).2 fun d o => (tower_mem_fixedField_iff X.T _ z).1 m d (h o))
  rw [relfinrank_eq_finrank_of_le (tower_fixedField_top_le X.T O), relfinrank_eq_finrank_of_le (tower_fixedField_top_le X.T O'), (tower_finrank_level_eq_index X.T _ O.isOpen).2, (tower_finrank_level_eq_index X.T _ O'.isOpen).2,
    ← Subgroup.relIndex_mul_index (show O'.toSubgroup ≤ O.toSubgroup from h), mul_comm] at a
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  exact mul_right_cancel₀ Subgroup.index_ne_zero_of_finite a
omit km in
theorem layerLevelsStatement_of (km : Z.TowerLayersStatement) : LayerLevelsStatement := fun p _ X O n L n0 e => by
  subst e
  obtain ⟨a, b, c⟩ := relIndex_Lw_eq_pow_and_exists_order O n0 (layer_property_of_primes (X.sq.2 O) n n0)
  exact ⟨a, b, c, Du_iff_ne_zero_mem_exists_pow_eq km X O n0, fixedField_Lw_eq_adjoin_roots km X O n0, fun _ => relfinrank_fixedField_eq_relIndex X O⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
