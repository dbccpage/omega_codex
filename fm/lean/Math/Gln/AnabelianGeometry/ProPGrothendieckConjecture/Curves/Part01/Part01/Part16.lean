import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CyclotomicTwistForms

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion (level_places_extend_and_restrict place_valuation_lt_one_iff_of_comap_eq₂ exists_openNormalSubgroup_fixes valuation_map_lt_one_iff_of_mem_iff₂)
open ProPGrothendieck.AbsoluteGenusZero.N (place_iff_algebraMap_mem_and_ne_top)
section
variable {k F : Type} [Field k] [IsAlgClosed k]
open Polynomial in
theorem exists_eigenvector_root_of_aeval_eq_zero [AddCommGroup F] [Module k F] (f : Module.End k F) {z : F} (z0 : z ≠ 0) (n : ℕ) : ∀ B : k[X], B.natDegree = n → B ≠ 0 → aeval f B z = 0 → ∃ c y, y ≠ 0 ∧ B.IsRoot c ∧ f y = c • y := by
  induction n with
  | zero =>
    intro B e b h
    rw [eq_C_of_natDegree_eq_zero e] at b h
    simp_all
  | succ n i =>
    intro B e b h
    obtain ⟨c, r⟩ := IsAlgClosed.exists_root B (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨A, rfl⟩ := dvd_iff_isRoot.2 r
    by_cases o : aeval f A z = 0
    · rw [natDegree_mul (X_sub_C_ne_zero c) (right_ne_zero_of_mul b), natDegree_X_sub_C] at e
      obtain ⟨c', y, y0, r', w⟩ := i A (by omega) (right_ne_zero_of_mul b) o
      exact ⟨c', y, y0, root_mul_left_of_isRoot _ r', w⟩
    · exact ⟨c, _, o, r, by simpa [sub_eq_zero] using h⟩
variable [CharZero k] [Field F] [Algebra k F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] (φ : F ≃+* F)
theorem exists_map_algebraMap_eq_algebraMap₃ (c : k) : ∃ b, φ (algebraMap k F c) = algebraMap k F b := const_of_regular fun V => by
  obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq c (ord V (φ (algebraMap k F c))).natAbs.succ_pos
  have := ord_pow V (φ (algebraMap k F r)) (ord V (φ (algebraMap k F c))).natAbs.succ
  rw [← map_pow, ← map_pow, e] at this
  exact (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, this⟩ (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)).ge
theorem exists_valuation_div_sub_const_lt_one (V : Place k F) (h : ∀ a, φ a ∈ V.1 ↔ a ∈ V.1) {y : F} (y0 : y ≠ 0) : ∃ c ≠ 0, V.1.valuation (φ y / y - algebraMap k F c) < 1 := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have t1 := ord_unif V ht
  have t0 : t ≠ 0 := fun e => by simp [e, ord_zero] at t1
  have n : ∀ {y}, y ≠ 0 → φ y ≠ 0 := fun o => (map_ne_zero φ).2 o
  have a : ∀ y ≠ 0, ord V (φ y) = ord V y * ord V (φ t) := fun y y0 => by
    have e : ord V (y / t ^ ord V y) = 0 := by rw [ord_div V y0 (zpow_ne_zero _ t0), ord_zpow, t1]; ring
    have b := (mem_iff_ord V _).1 ((h _).2 ((mem_iff_ord V _).2 e.ge))
    have c := (mem_iff_ord V _).1 ((h (y / t ^ ord V y)⁻¹).2 ((mem_iff_ord V _).2 (by rw [ord_inv, e]; rfl)))
    rw [map_inv₀, ord_inv] at c
    rw [map_div₀, map_zpow₀, ord_div V (n y0) (zpow_ne_zero _ (n t0)), ord_zpow] at b c
    omega
  have b := a (φ.symm t) ((map_ne_zero _).2 t0)
  rw [φ.apply_symm_apply, t1] at b
  have e : ord V (φ y / y) = 0 := by
    rw [ord_div V (n y0) y0, a y y0, Int.eq_one_of_mul_eq_one_left ((mem_iff_ord V _).1 ((h t).2 ((mem_iff_ord V _).2 (by omega)))) b.symm]; ring
  obtain ⟨c, o⟩ := exists_value_thm V ((mem_iff_ord V _).2 e.ge)
  refine ⟨c, fun c0 => ?_, o⟩
  rw [c0, map_zero, sub_zero, val_lt_one_iff, e] at o
  exact o.elim (div_ne_zero (n y0) y0) (by omega)
end
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p}
section
variable (T : BranchedGaloisCover (Qb p) Y.Q) {τ : RingAut T.KK} {s : Y.Q} (h : ∀ d a, τ (T.af (s * d * s⁻¹) a) = T.af d (τ a))
include h
theorem exists_ringEquiv_fixedField_of_normal (N : Subgroup Y.Q) (n : N.Normal) : ∃ φ : fx (Qb p) T.af N ≃+* fx (Qb p) T.af N, ∀ a, (φ a).1 = τ a := exists_ringEquiv_restrict_of_range_stable (fx (Qb p) T.af N).val.toRingHom τ fun w => by
  have : ∀ w, w ∈ Set.range (fx (Qb p) T.af N).val.toRingHom ↔ ∀ d ∈ N, T.af d w = w := fun w => Iff.trans ⟨fun ⟨a, e⟩ => e ▸ a.2, fun m => ⟨⟨w, m⟩, rfl⟩⟩ (tower_mem_fixedField_iff T N w)
  rw [this, this]
  exact ⟨fun o d m => τ.injective (by rw [← o _ (n.conj_mem' d m s), ← h]; congr 3; group), fun o d m => by rw [← h, o _ (n.conj_mem d m s)]⟩
theorem exists_map_algebraMap_eq_algebraMap (c : Qb p) : ∃ b : Qb p, τ (algebraMap _ _ c) = algebraMap _ _ b := by
  obtain ⟨φ, e⟩ := exists_ringEquiv_fixedField_of_normal T h ⊤ inferInstance
  obtain ⟨_, _, _, _, -⟩ := T.curveCondition
  exact (exists_map_algebraMap_eq_algebraMap₃ φ c).imp fun b o => (e (algebraMap _ _ c)).symm.trans (congrArg Subtype.val o)
open Polynomial in
theorem rootOfUnity_fixed_of_commute_inertia {V : ValuationSubring T.KK} (pl : IsPlaceTrivialOnConstants (Qb p) V) (kt : Kv τ V) {d : Y.Q} (kd : Kv (T.af d) V) (cm : s * d * s⁻¹ = d) {j : ℕ} (n : d ^ p ^ j ≠ 1) {c : T.KK} (hc : c ^ p ^ j = 1) :
    τ c = c ∧ ∀ q, T.af q c = c := by
  let f : Module.End (Qb p) T.KK := (AlgEquiv.ofRingEquiv (f := T.af d) (T.lin.1 d)).toLinearMap
  have fn : ∀ (i : ℕ) a, (f ^ i) a = T.af (d ^ i) a := fun i => by
    induction i with
    | zero => simp
    | succ i o => exact fun a => by rw [pow_succ, pow_succ, Module.End.mul_apply, o, gal_mul]; rfl
  have lv : ∀ a, ∃ m, (f ^ p ^ m) a = a := fun a => by
    obtain ⟨N, o⟩ := exists_openNormalSubgroup_fixes T.lin.2 a
    obtain ⟨m, e⟩ := Y.pro N.toOpenSubgroup
    exact ⟨m, (fn _ a).trans (o _ (e ▸ N.toSubgroup.pow_index_mem d))⟩
  obtain ⟨z, z0⟩ := not_forall.1 fun o : ∀ z, (f ^ p ^ j - 1) z = 0 => n (T.inj (RingEquiv.ext fun z => by rw [← fn, map_one]; exact sub_eq_zero.1 (o z)))
  obtain ⟨m, e⟩ := lv z
  have p0 : ((p ^ m : ℕ) : Qb p) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)
  have ev : ∀ c : Qb p, c ^ p ^ j = 1 → ¬ (∑ i ∈ Finset.range (p ^ m), (X ^ p ^ j) ^ i : (Qb p)[X]).IsRoot c := fun c o r => p0 (by simpa [eval_finsetSum, o] using r)
  obtain ⟨ζ, y, y0, r, fy⟩ := exists_eigenvector_root_of_aeval_eq_zero f z0 _ (∑ i ∈ Finset.range (p ^ m), (X ^ p ^ j) ^ i) rfl (fun o => ev 1 (one_pow _) (by rw [o]; exact eval_zero)) (by
    simp only [map_sum, map_pow, aeval_X]
    rw [← Module.End.mul_apply, geom_sum_mul, ← pow_mul, mul_comm, pow_mul, LinearMap.sub_apply, Module.End.pow_apply, Function.iterate_fixed e]
    exact sub_self z)
  obtain ⟨m', e'⟩ := lv y
  rw [(Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 fy, y0⟩).pow_apply] at e'
  have z1 : ζ ^ p ^ m' = 1 := smul_left_injective _ y0 (e'.trans (one_smul _ _).symm)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one z1)
  have ji : j ≤ i := le_of_not_ge fun o => ev ζ (orderOf_dvd_iff_pow_eq_one.1 (hi ▸ pow_dvd_pow p o)) r
  obtain ⟨a, -, rfl⟩ := ((hi ▸ IsPrimitiveRoot.orderOf ζ : IsPrimitiveRoot ζ (p ^ i)).map_of_injective (algebraMap _ T.KK).injective).eq_pow_of_pow_eq_one (ξ := c)
    (by obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ji; rw [pow_add, pow_mul, hc, one_pow])
  refine ⟨?_, fun q => by rw [map_pow, T.lin.1]⟩
  obtain ⟨ζ', e₁⟩ := exists_map_algebraMap_eq_algebraMap T h ζ
  have ζ0 : ζ ≠ 0 := fun o => by simp [o, hp.out.ne_zero] at z1
  obtain ⟨N, o⟩ := exists_openNormalSubgroup_fixes T.lin.2 y
  obtain ⟨φ, e₂⟩ := exists_ringEquiv_fixedField_of_normal T h N.toSubgroup N.isNormal'
  obtain ⟨_, _, _, _, -⟩ := fixedField_openSubgroup_isFunctionField T N.toOpenSubgroup
  obtain ⟨U, hU⟩ := (level_places_extend_and_restrict T N.toSubgroup N.isOpen').2 ⟨V, (place_iff_algebraMap_mem_and_ne_top V).1 pl⟩
  obtain ⟨b, b0, l⟩ := exists_valuation_div_sub_const_lt_one φ U (fun a => by rw [← hU]; exact (Eq.to_iff (congrArg (· ∈ V) (e₂ a))).trans (kt a)) (y := ⟨y, (tower_mem_fixedField_iff T _ y).2 o⟩) fun o => y0 (congrArg Subtype.val o)
  replace l : V.valuation (τ y / y - algebraMap _ _ b) < 1 := e₂ ⟨y, (tower_mem_fixedField_iff T _ y).2 o⟩ ▸ (place_valuation_lt_one_iff_of_comap_eq₂ hU _).2 l
  replace fy : T.af d y = algebraMap _ _ ζ * y := fy.trans (Algebra.smul_def _ _)
  have l1 : V.valuation (T.af d (τ y / y - algebraMap _ _ b)) < 1 := (valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d).toRingHom) kd _).2 l
  rw [map_sub, map_div₀, ← h, cm, fy, map_mul, e₁, T.lin.1, mul_div_mul_comm, ← map_div₀] at l1
  have l2 : V.valuation (algebraMap _ _ (ζ' / ζ) * (τ y / y - algebraMap _ _ b)) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (((place_iff_algebraMap_mem_and_ne_top V).1 pl).1 _))).trans_lt l
  have l3 := (V.valuation.map_sub_lt l1 l2)
  rw [show _ - _ = algebraMap _ T.KK ((ζ' / ζ - 1) * b) by simp only [map_mul, map_sub, map_one]; ring, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, map_eq_zero] at l3
  rw [map_pow, e₁, (div_eq_one_iff_eq ζ0).1 (sub_eq_zero.1 ((mul_eq_zero.1 (l3.resolve_right fun o => o (((place_iff_algebraMap_mem_and_ne_top V).1 pl).1 _))).resolve_right b0))]
end
theorem cusp_pow_not_mem_Kn_and_conj_unique (rc : ClassesWithTwoPoles) {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) (q : Y.Q) : (∀ j, S.c 0 (ofAdd 1) ^ p ^ j ∉ MarkPowerSubgroup S 0) ∧ ∀ n ∈ MarkPowerSubgroup S 0, ∀ i t, S.c 0 (ofAdd 1) * n = q * S.c i t * q⁻¹ → i = 0 ∧ t = ofAdd 1 := by
  obtain ⟨l, ⟨lc, la, -, l0⟩, -⟩ := S.univ (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) (fun _ => ofAdd 1) 1 1 (by simp [CuspidalExtension.rel])
  let U : OpenSubgroup Y.Q := ⟨l.ker, lc.isOpen_fiber 1⟩
  have hU : ∀ x, x ∈ U ↔ l x = 1 := fun _ => .rfl
  have uc : ∀ i q, cu S i q ∈ U := fun i q => by simp [hU, cu, l0]
  obtain ⟨o, o1, o2⟩ : ∃ o, 1 * o⁻¹ ∉ U ∧ q * o⁻¹ ∉ U := by
    by_cases e : l q = ofAdd 1
    · refine ⟨(S.a 0)⁻¹, by simp [hU, la], fun m => Y.odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 ?_))⟩
      rw [hU, inv_inv, map_mul, e, la] at m
      exact (by norm_num : _ = (1 + 1 : ZMod p)).trans (congrArg toAdd m)
    · exact ⟨S.a 0, by simp [hU, la], by simpa [hU, la, mul_inv_eq_one] using e⟩
  obtain ⟨e, ec, he⟩ := ((rc p Y r S U).2 uc).2 0 1 0 o fun m => o1 m.2
  have cU : S.c 0 (ofAdd 1) ∈ U := l0 0
  have e1 : e ⟨_, cU⟩ = ofAdd 1 := (he 0 1 _ (by simp [cu])).1 (by simp)
  have kn : MarkPowerSubgroup S 0 ≤ e.ker.map U.toSubgroup.subtype := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun x m => by
    obtain ⟨_, ⟨i, rfl⟩, c⟩ := Group.mem_conjugatesOfSet_iff.1 m
    obtain ⟨s, rfl⟩ := isConj_iff.1 c
    exact ⟨⟨_, uc i.succ s⟩, (he _ s _ rfl).2 (by simp) (by simp), by simp [cu]⟩) (U.isClosed.isClosedMap_subtype_val _ (isClosed_eq ec continuous_const))
  refine ⟨fun j m => ?_, fun n m i t E => ?_⟩ <;> obtain ⟨w, w1, w2⟩ := kn m
  · rw [show w = ⟨_, cU⟩ ^ p ^ j from Subtype.ext w2, SetLike.mem_coe, MonoidHom.mem_ker, map_pow, e1] at w1
    simpa [hp.out.ne_zero] using congrArg toAdd w1
  have pw : ∀ k : ℕ, q * S.c i (ofAdd k) * q⁻¹ = cu S i q ^ k := fun k => by rw [← nsmul_one, ofAdd_nsmul, map_pow, ← conj_pow]; rfl
  have c : Continuous fun τ : ℤ_[p] => q * S.c i (ofAdd τ) * q⁻¹ := by fun_prop
  have m1 : ∀ τ : ℤ_[p], q * S.c i (ofAdd τ) * q⁻¹ ∈ U.toSubgroup := fun τ => PadicInt.denseRange_natCast.induction_on τ (U.isClosed.preimage c) fun k => pw k ▸ pow_mem (uc i q) k
  have m2 : toAdd (e ⟨_, m1 t.toAdd⟩) = t.toAdd * toAdd (e ⟨_, uc i q⟩) := PadicInt.denseRange_natCast.induction_on (p := fun τ => toAdd (e ⟨_, m1 τ⟩) = τ * toAdd (e ⟨_, uc i q⟩)) _
    (isClosed_eq (continuous_toAdd.comp (ec.comp (c.subtype_mk _))) (continuous_mul_const _)) fun k => by
      rw [show (⟨_, m1 k⟩ : U.toSubgroup) = ⟨_, uc i q⟩ ^ k from Subtype.ext (pw k), map_pow, toAdd_pow, nsmul_eq_mul]
  rw [show (⟨_, m1 t.toAdd⟩ : U.toSubgroup) = ⟨_, cU⟩ * w from Subtype.ext (E.symm.trans (congrArg _ w2.symm)), map_mul, e1, show e w = 1 from w1, mul_one] at m2
  by_cases g : i = 0 ∧ q * 1⁻¹ ∈ U
  · rw [(he i q _ rfl).1 g] at m2
    exact ⟨g.1, toAdd.injective (by simpa using m2.symm)⟩
  · simp [(he i q ⟨_, uc i q⟩ rfl).2 g fun m => o2 m.2] at m2
theorem markedLayerLemma_of_transfer (rc : ClassesWithTwoPoles) : P.MarkedLayerLemma := by
  rintro p _ Y Y' T v D x r S π T' ι ⟨-, -, -, -, V, hV, cl⟩ ⟨pc, -, fr, ie⟩ le σ cm c j hc
  replace cm : ∀ d a, σ (T'.af d a) = T'.af d (σ a) := fun d => DFunLike.congr_fun (cm d).eq
  have n0 : ∀ j, π (S.c 0 (ofAdd 1)) ^ p ^ j ≠ 1 := fun j o => (cusp_pow_not_mem_Kn_and_conj_unique rc S 1).1 j (le ((map_pow π _ _).trans o))
  have k0 := ((hV 0).2.1 _).2 ⟨ofAdd 1, rfl⟩
  have v0 := (place_iff_algebraMap_mem_and_ne_top _).1 (hV 0).1
  have pl : IsPlaceTrivialOnConstants (Qb p) ((V 0).comap ι.toRingHom) := (place_iff_algebraMap_mem_and_ne_top _).2 ⟨fun c => show ι _ ∈ V 0 from (ι.commutes c).symm ▸ v0.1 c, fun o => by
    obtain ⟨U, hU⟩ := (level_places_extend_and_restrict T ⊤ isOpen_univ).2 ⟨_, v0⟩
    refine U.2.2 (hU ▸ top_unique fun z _ => ?_)
    obtain ⟨w, e⟩ := fr.ge (tower_fixedField_top_le T _ z.2)
    exact show z.1 ∈ V 0 from e ▸ o.ge trivial⟩
  obtain ⟨W, hW⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension (ι.toRingHom.comp σ.toRingHom) ((V 0).comap ι.toRingHom)
  replace hW : ∀ a, ι (σ a) ∈ W ↔ ι a ∈ V 0 := SetLike.ext_iff.1 hW
  have pW : IsPlaceTrivialOnConstants (Qb p) W := (place_iff_algebraMap_mem_and_ne_top _).2 ⟨fun c => by
      obtain ⟨b, e⟩ := exists_map_algebraMap_eq_algebraMap T' (τ := σ.symm) (s := 1) (fun d a => σ.symm_apply_eq.2 (by simp [cm])) c
      rw [← ι.commutes, σ.symm_apply_eq.1 e, hW, ι.commutes]
      exact v0.1 b, fun o => pl.1 (top_unique fun z _ => (hW z).1 (o.ge trivial))⟩
  let _ : Algebra (fx (Qb p) T.af ⊤) (fx (Qb p) T.af π.ker) := (inclusion (tower_fixedField_top_le T _)).toRingHom.toAlgebra
  have : IsScalarTower (fx (Qb p) T.af ⊤) (fx (Qb p) T.af π.ker) T.KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := tower_isGalois_fixedField_top T
  have : IsGalois (fx (Qb p) T.af π.ker) T.KK := IsGalois.tower_top_of_isGalois (fx (Qb p) T.af ⊤) _ _
  obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := fx (Qb p) T.af π.ker) W (W.comap (T.af (S.c 0 (ofAdd 1))).toRingHom) (SetLike.ext fun z => by
    obtain ⟨w, e⟩ := fr.ge z.2
    obtain ⟨w, rfl⟩ := σ.surjective w
    change z.1 ∈ W ↔ T.af _ z.1 ∈ W
    rw [← show ι _ = _ from e, ← ie, ← cm, hW, hW, ie, k0])
  obtain ⟨n, nk, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 π.ker (isClosed_eq pc continuous_const) γ.toRingEquiv fun z hz => γ.commutes ⟨z, (tower_mem_fixedField_iff T _ z).2 hz⟩
  have kW : Kv (T.af (S.c 0 (ofAdd 1) * n)) W := fun z => by rw [gal_mul, e]; exact hγ z
  have pn : π (S.c 0 (ofAdd 1) * n) = π (S.c 0 (ofAdd 1)) := by rw [map_mul, show π n = 1 from nk, mul_one]
  obtain ⟨i, q, hq⟩ := cl W _ pW (fun o => n0 0 (by rw [← pn, o]; simp)) kW
  obtain ⟨t, ht⟩ := ((hV i).2.1 (q⁻¹ * (S.c 0 (ofAdd 1) * n) * q)).1 fun z => by rw [← hq, ← hq, ← gal_mul, ← mul_assoc, mul_inv_cancel_left, gal_mul, kW]
  obtain ⟨rfl, rfl⟩ := (cusp_pow_not_mem_Kn_and_conj_unique rc S q).2 n (le nk) i t (by rw [ht]; group)
  obtain ⟨a, b⟩ := rootOfUnity_fixed_of_commute_inertia T' (τ := T'.af (π q)⁻¹ * σ) (s := π q) (fun d a => by rw [RingAut.mul_apply, RingAut.mul_apply, cm, ← gal_mul, ← gal_mul]; congr 2; group) pl
    (fun a => show ι (T'.af (π q)⁻¹ (σ a)) ∈ V 0 ↔ ι a ∈ V 0 by rw [← map_inv, ie, ← hq, ← gal_mul, mul_inv_cancel, map_one, RingAut.one_apply, hW]) (d := π (S.c 0 (ofAdd 1)))
    (fun a => show ι _ ∈ V 0 ↔ ι a ∈ V 0 by rw [ie, k0]) (by nth_rw 1 [ht]; rw [map_mul, map_mul, pn, map_inv]; group) (n0 j) hc
  exact (T'.af (π q)⁻¹).injective (a.trans (b _).symm)
end ProPGrothendieck.CurveTowers.A.P
