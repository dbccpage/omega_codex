import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.KummerStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.DoubleCosets.GeneratorPower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.LagrangeResolvent

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.KummerOrders₂
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem epsK_pow_val_add (j : ℕ) (a b : ZMod (p ^ j)) :
    algClosureRootOfUnity p j ^ (a + b).val = algClosureRootOfUnity p j ^ a.val * algClosureRootOfUnity p j ^ b.val := by
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← pow_add, ZMod.val_add]
  conv_lhs => enter [2, 2]; rw [(isPrimitiveRoot_epsK₃ p j).eq_orderOf]
  exact pow_mod_orderOf _ _

theorem kummerFunctionsExist_holds₈ : kummerFunctionsExist p := by
  intro X A T V _ hV l hl j
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI := isGalois_tower_over_fixedField₃ T V
  haveI := compactSpace_inf_of_isOpen₄ T V hV
  haveI : T2Space (T.KK ≃ₐ[T.M V] T.KK) := krullTopology_t2
  let Φ := MulEquiv.ofBijective (toTowerGaloisGroup T V) ⟨toTowerGaloisGroup_injective T V, toTowerGaloisGroup_surjective T V hV⟩
  let χ0 : ↥(T.D ⊓ V) →* Multiplicative (ZMod (p ^ j)) := MonoidHom.mk'
    (fun d => Multiplicative.ofAdd (PadicInt.toZModPow j (l d))) fun a b => by
      rw [Subgroup.coe_mul, hl.2 _ a.2.2 _ b.2.2, map_add, ofAdd_add]
  have h0 : IsOpen (χ0.ker : Set ↥(T.D ⊓ V)) := by
    have hc : Continuous fun d : ↥(T.D ⊓ V) => l d := hl.1.comp_continuous continuous_subtype_val fun d => d.2.2
    have : (χ0.ker : Set ↥(T.D ⊓ V)) = (fun d : ↥(T.D ⊓ V) => l d) ⁻¹' Metric.closedBall 0 ((p : ℝ) ^ (-(j : ℤ))) := by
      ext d
      rw [Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
      rfl
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_ne_zero.2
      (Fact.out : p.Prime).ne_zero))).preimage hc
  have h1 : IsOpen ((χ0.comp Φ.symm.toMonoidHom).ker : Set (T.KK ≃ₐ[T.M V] T.KK)) := by
    rw [← isClosed_compl_iff]
    convert (continuous_toTowerGaloisGroup T V).isClosedMap _ h0.isClosed_compl using 1
    ext γ
    obtain ⟨d, rfl⟩ := Φ.surjective γ
    refine Iff.trans ?_ (toTowerGaloisGroup_injective T V).mem_set_image.symm
    simp
  obtain ⟨s, hs0, hs⟩ := exists_galois_eigenvector _ h1 (fun c => algebraMap (Qb p) (T.M V) (algClosureRootOfUnity p j ^ c.toAdd.val))
    (fun c => (map_ne_zero _).2 (pow_ne_zero _ (epsK_ne_zero₂ p j))) fun c d => by
      rw [toAdd_mul, epsK_pow_val_add, map_mul]
  have h2 : ∀ d ∈ T.D ⊓ V, T.a d s =
      algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s := fun d hd => by
    have := hs (Φ ⟨d, hd⟩)
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Φ.symm_apply_apply, ← IsScalarTower.algebraMap_apply,
      map_pow] at this
    exact (toTowerGaloisGroup_apply T V ⟨d, hd⟩ s).symm.trans this
  refine ⟨⟨s ^ p ^ j, fun d hd => ?_⟩, s, fun h => pow_ne_zero _ hs0 (congrArg Subtype.val h), rfl, h2⟩
  rw [← towerActionRingEquiv_apply₂ T hd.1, map_pow, towerActionRingEquiv_apply₂, h2 d hd, mul_pow, ← pow_mul, mul_comm _ (p ^ j), pow_mul, ← map_pow,
    (isPrimitiveRoot_epsK₃ p j).pow_eq_one, map_one, one_pow, one_mul]

theorem congruentToConstant_zpow₂ {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] {O : ValuationSubring M}
    (hk : ∀ c : k, algebraMap k M c ∈ O) {x : M} {c : k} (hc : c ≠ 0) (h : congruentToConstant O x c) (n : ℤ) :
    congruentToConstant O (x ^ n) (c ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using congruentToConstant_pow hk h m
  · simpa using (congruentToConstant_inv hk (pow_ne_zero m hc) (congruentToConstant_pow hk h m)).2

theorem kummerFunctionOrder_holds₈ : kummerFunctionOrder p := by
  intro X A T V _ hV l _ j F s hF hs ha b O ν hb hν
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain rfl : placeUnderFixedField₂ T V O = b := Subtype.ext hb
  obtain ⟨t, ht, ht'⟩ := exists_isUnif_and_parameter₂ T V hV O
  have h0 := ord_spec (placeUnderFixedField₂ T V O) ht hF
  generalize ord (placeUnderFixedField₂ T V O) F = n at h0 ⊢
  have hv : O.1.valuation s ^ p ^ j = O.1.valuation (t : T.KK) ^ n := by
    rw [← map_pow, hs]
    exact valuation_map_eq_zpow_of_comap (algebraMap (T.M V) T.KK) O.1 (x := F) (y := t) ht.1 n h0
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne _)] at hs
    exact hF (Subtype.ext hs.symm)
  have hvs : O.1.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have hvt : O.1.valuation (t : T.KK) ≠ 0 := (Valuation.ne_zero_iff _).2 ht'.2.1
  obtain ⟨i, hi, hg⟩ := (Nat.dvd_prime_pow hp).1 (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right n (p ^ j : ℕ)))
  obtain ⟨m, hm⟩ : ((p ^ i : ℕ) : ℤ) ∣ n := hg ▸ Int.gcd_dvd_left n _
  have hB := Int.gcd_eq_gcd_ab n (p ^ j : ℕ)
  rw [hg] at hB
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
  set s1 := s ^ n.gcdA (p ^ (r + i) : ℕ) * (t : T.KK) ^ n.gcdB (p ^ (r + i) : ℕ)
  have h1 : O.1.valuation s1 ^ p ^ (r + i) = O.1.valuation (t : T.KK) ^ p ^ i := by
    rw [map_mul, map_zpow₀, map_zpow₀, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm (n.gcdA _), zpow_mul,
      zpow_natCast, hv, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hvt, mul_comm (n.gcdB _), ← hB,
      zpow_natCast]
  have h2 : O.1.valuation s1 ^ p ^ r = O.1.valuation (t : T.KK) := by
    rw [pow_add, pow_mul] at h1
    exact (pow_left_inj₀ zero_le zero_le (pow_ne_zero _ hp.ne_zero)).1 h1
  have hs1 : s1 ≠ 0 := mul_ne_zero (zpow_ne_zero _ hs0) (zpow_ne_zero _ ht'.2.1)
  have h3 : O.1.valuation (s / s1 ^ m) = 1 := by
    refine (pow_eq_one_iff_of_nonneg zero_le (NeZero.ne (p ^ (r + i)))).1 ?_
    rw [map_div₀, map_zpow₀, div_pow, hv, ← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, h1,
      ← zpow_natCast, ← zpow_mul, ← hm, div_self (zpow_ne_zero _ hvt)]
  have hν1 := (hν.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  let ν0 : ↥(T.D ⊓ V) := ⟨ν, hν1.2.1, hν1.1⟩
  have hst : stabilisesValuationRing O.1 (toTowerGaloisGroup T V ν0) := fun z => by rw [toTowerGaloisGroup_apply]; exact hν1.2.2 z
  obtain ⟨c, hc⟩ : ∃ c : Qb p, congruentToConstant O.1 (s / s1 ^ m) c := by
    obtain ⟨W, hW, h4⟩ := exists_isOpen_mem_fixedField₃ T (s / s1 ^ m)
    haveI := finiteDimensional_fixedField_of_isOpen₆ T hW
    obtain ⟨c, hc⟩ := exists_value_thm (placeUnderFixedField₂ T W O) (g := ⟨_, h4⟩) ((O.1.valuation_le_one_iff _).1 h3.le)
    refine ⟨c, ?_⟩
    have := (comap_valuation_lt_one_iff₆ (algebraMap (T.M W) T.KK) O.1 _).1 hc
    rwa [map_sub, ← IsScalarTower.algebraMap_apply] at this
  have hc0 : c ≠ 0 := by
    rintro rfl
    unfold congruentToConstant at hc
    rw [map_zero, sub_zero, h3] at hc
    exact lt_irrefl _ hc
  have h5 := acts_unit O.2.1 hst hc0 hc
  have h6 : actsByConstant O.1 (toTowerGaloisGroup T V ν0) (s1 ^ m) (algClosureRootOfUnity p r ^ m) := by
    unfold actsByConstant
    rw [map_zpow₀, ← div_zpow, toTowerGaloisGroup_apply]
    exact congruentToConstant_zpow₂ O.2.1 (epsK_ne_zero₂ p r) (hν.2 t s1 r ht' h2) m
  have h7 := actsByConstant_mul O.2.1 h5 h6
  unfold actsByConstant at h7
  rw [div_mul_cancel₀ _ (zpow_ne_zero _ hs1), one_mul, toTowerGaloisGroup_apply, ha ν ν0.2, mul_div_cancel_right₀ _ hs0,
    ← map_pow, ← compatible_roots_pow_pow p (algClosureRootOfUnity p) (epsK_succ_pow_prime₂ p) r i, ← zpow_natCast _ (p ^ i), ← zpow_mul, ← hm] at h7
  have h8 := eq_of_congruentToConstant_algebraMap O.2.1 h7
  rw [← zpow_natCast, ← div_eq_one_iff_eq (zpow_ne_zero _ (epsK_ne_zero₂ p _)), ← zpow_sub₀ (epsK_ne_zero₂ p _),
    (isPrimitiveRoot_epsK₃ p _).zpow_eq_one_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub] at h8
  rw [map_intCast, h8, Int.cast_natCast, ZMod.natCast_zmod_val]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.KummerOrders₂
