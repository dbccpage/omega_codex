import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.IntegralWords.Nonvanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U V W O : Subgroup Y.Q} {D : Subgroup (MulAut Y.Q)} {k : ℕ}

theorem zC_comp_smul (c : ℤ_[p]) (a : Y.Q → ℤ_[p]) : zC p ∘ (c • a) = zC p c • (zC p ∘ a) := funext fun z => by simp

theorem not_prime_pow_dvd_of_norm_lt {b : ℤ_[p]} {τ : ℂ_[p]} {N c : ℕ} (h : zC p b = (p : ℂ_[p]) ^ N * τ) (lt : ((p : ℝ)⁻¹) ^ c < ‖τ‖) : ¬ (p : ℤ_[p]) ^ (N + c) ∣ b := by
  rintro ⟨r, rfl⟩
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have e : τ = zC p ((p : ℤ_[p]) ^ c * r) := by
    apply mul_left_cancel₀ (pow_ne_zero N p0)
    rw [← h]; simp [pow_add, mul_assoc]
  rw [e, norm_zC, norm_mul, norm_pow, PadicInt.norm_p] at lt
  exact absurd lt (not_lt.2 (mul_le_of_le_one_right (by positivity) r.norm_le_one))

theorem exists_inv_prime_pow_lt_norm {τ : ℂ_[p]} (h : τ ≠ 0) : ∃ c : ℕ, ((p : ℝ)⁻¹) ^ c < ‖τ‖ :=
  exists_pow_lt_of_lt_one (norm_pos_iff.2 h) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))

variable (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (vu : IsVirtuallyUnipotentOnLayers D) (hI : IsIntersectionPairingFamily I)
include hD vu hI

theorem Sg_Fa (cU : IsOpenCharacteristicSubgroup U) (ne : LongestWordImages D k U ≠ ⊥) : HasSlowNormGrowth (k + 1) U (LongestWordImages D k) := by
  intro W leW cW
  obtain ⟨f, ⟨w, l, hw, hl, rfl⟩, f0⟩ : ∃ f ∈ {f | ∃ (w : List D) (l : _), w.length = k ∧ IsZeroExtendedHom U l ∧ f = w.foldr (lg ·.1) l}, f ≠ 0 := by
    by_contra no
    exact ne (Submodule.span_eq_bot.2 fun x hx => not_not.1 fun h => no ⟨x, hx, h⟩)
  obtain ⟨y0, m0, n0⟩ := exists_logWord_pairing_ne_zero hD hI cU.1 hl w f0
  have := W.quotient_finite_of_isOpen cW.1
  obtain ⟨e, e0, -, q⟩ := W.exists_pow_mem_of_index_ne_zero W.index_ne_zero_of_finite y0
  have τ0 : w.foldr (lg ·.1) (zC p ∘ I U (y0 ^ e)) ≠ 0 := by
    rw [pairing_pow hI cU.1 m0, zC_comp_smul, foldr_lg_smul hD cU.1 (isForm_padicComplex_comp (u_ho hI cU.1 m0))]
    exact smul_ne_zero (by simpa using e0.ne') n0
  obtain ⟨z0, hz0⟩ := Function.ne_iff.1 τ0
  obtain ⟨c2, hc2⟩ := exists_inv_prime_pow_lt_norm hz0
  obtain ⟨e₀, S⟩ := exists_uniform_exponent_levels hD vu cU cW
  refine ⟨k * e₀ + c2, fun n V hV => ?_⟩
  obtain ⟨T, zV, zU⟩ := S n V hV
  have cV := Cr_of_Lv cW hV
  have leV : V ≤ U := fun y hy => leW ((hV y).1 hy).1
  have m1 := pow_prime_pow_mem_of_Lv hV q
  obtain ⟨a', b', h', ea, eb⟩ := isNormPair_foldr_lg hD hI cU cV leV (n + e₀) T zV zU (isNormPair_pairing hI cU cV leV m1) w
  refine ⟨b', a', z0, ?_, corestriction_of_isNormPair h', ?_⟩
  · rw [ea]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, _, hw, isForm_padicComplex_comp (u_ho hI cV.1 m1), rfl⟩)
  · have e1 := congrFun eb z0
    rw [pairing_pow hI cU.1 (leW q), zC_comp_smul, foldr_lg_smul hD cU.1 (isForm_padicComplex_comp (u_ho hI cU.1 (leW q))), hw] at e1
    rw [← add_assoc]
    refine not_prime_pow_dvd_of_norm_lt ?_ hc2
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_pow, map_pow, map_natCast] at e1
    rw [e1]; ring

omit hD vu in
theorem pairing_mul₂ (o : IsOpen (O : Set Y.Q)) {x y} (mx : x ∈ O) (my : y ∈ O) : I O (x * y) = I O x + I O y := funext fun z => by
  by_cases hz : z ∈ O
  · rw [Pi.add_apply, (hI O o).2.1 (x * y) z, (u_ho hI o hz).2.2 x mx y my, (hI O o).2.1 x z, (hI O o).2.1 y z]; ring
  · simp [(u_ho hI o (mul_mem mx my)).2.1 z hz, (u_ho hI o mx).2.1 z hz, (u_ho hI o my).2.1 z hz]

omit vu in
theorem foldr_lg_pairing_mul (o : IsOpen (O : Set Y.Q)) (w : List D) {x y} (mx : x ∈ O) (my : y ∈ O) :
    w.foldr (lg ·.1) (zC p ∘ I O (x * y)) = w.foldr (lg ·.1) (zC p ∘ I O x) + w.foldr (lg ·.1) (zC p ∘ I O y) := by
  rw [pairing_mul₂ hI o mx my, show zC p ∘ (I O x + I O y) = zC p ∘ I O x + zC p ∘ I O y from funext fun z => by simp,
    foldr_lg_add hD o (isForm_padicComplex_comp (u_ho hI o mx)) (isForm_padicComplex_comp (u_ho hI o my))]

omit vu in
theorem foldr_lg_pairing_pow (o : IsOpen (O : Set Y.Q)) (w : List D) {x} (mx : x ∈ O) (e : ℕ) :
    w.foldr (lg ·.1) (zC p ∘ I O (x ^ e)) = (e : ℂ_[p]) • w.foldr (lg ·.1) (zC p ∘ I O x) := by
  rw [pairing_pow hI o mx, zC_comp_smul, foldr_lg_smul hD o (isForm_padicComplex_comp (u_ho hI o mx)), map_natCast]

omit vu in
theorem foldr_lg_pairing_inv (o : IsOpen (O : Set Y.Q)) (w : List D) {x} (mx : x ∈ O) :
    w.foldr (lg ·.1) (zC p ∘ I O x⁻¹) = -w.foldr (lg ·.1) (zC p ∘ I O x) := by
  have h := foldr_lg_pairing_mul hD hI o w mx (inv_mem mx)
  have h0 := foldr_lg_pairing_pow hD hI o w mx 0
  rw [mul_inv_cancel] at h
  rw [pow_zero, Nat.cast_zero, zero_smul] at h0
  exact eq_neg_of_add_eq_zero_right (h.symm.trans h0)

theorem Sg_Fb (rt : SO.U.UnipotentRoots) (ro : RootsMapOntoRoots) (mx : Mx D k) (cU : IsOpenCharacteristicSubgroup U) (ne : RootDualWordSpan D k U ≠ ⊥) : HasSlowNormGrowth (k + 1) U (RootDualWordSpan D k) := by
  intro W leW cW
  obtain ⟨f, ⟨w, l, y, hw, ⟨t, ht, r, c, i, j, g, kb, hr, rfl⟩, ⟨hl, m, dz, em⟩, rfl⟩, f0⟩ :
      ∃ f ∈ {f | ∃ (w : List D) (l y : _), w.length = k ∧ IsRootDifference D U y ∧ IsPairingWith U y l ∧ f = w.foldr (lg ·.1) l}, f ≠ 0 := by
    by_contra no
    exact ne (Submodule.span_eq_bot.2 fun x hx => not_not.1 fun h => no ⟨x, hx, h⟩)
  have my : (c i : Y.Q) * (c j : Y.Q)⁻¹ ∈ U := mul_mem (c i).2 (inv_mem (c j).2)
  obtain ⟨cu, hcu⟩ := (isPairingDual_iff hI cU.1 my m).1 dz
  have el : l = zC p cu • (zC p ∘ I U ((c i : Y.Q) * (c j : Y.Q)⁻¹)) := funext fun z => by
    by_cases hz : z ∈ U
    · rw [em ⟨z, hz⟩, hcu ⟨z, hz⟩]; simp
    · simp [hl.2.1 z hz, (u_ho hI cU.1 my).2.1 z hz]
  have τ0 : w.foldr (lg ·.1) (zC p ∘ I U ((c i : Y.Q) * (c j : Y.Q)⁻¹)) ≠ 0 := fun h => f0 (by
    rw [el, foldr_lg_smul hD cU.1 (isForm_padicComplex_comp (u_ho hI cU.1 my)), h, smul_zero])
  obtain ⟨z0, hz0⟩ := Function.ne_iff.1 τ0
  obtain ⟨c2, hc2⟩ := exists_inv_prime_pow_lt_norm hz0
  obtain ⟨e₀, S⟩ := exists_uniform_exponent_levels hD vu cU cW
  refine ⟨(k + 1) * e₀ + c2, fun n V hV => ?_⟩
  obtain ⟨T, zV, zU⟩ := S n V hV
  have cV := Cr_of_Lv cW hV
  have leV : V ≤ U := fun y hy => leW ((hV y).1 hy).1
  have hκ : t ^ p ^ (n + e₀) ∈ D := pow_mem ht _
  have cκ : Continuous ⇑(t ^ p ^ (n + e₀)) := continuous_coe_pow (hD t ht).1.1 _
  obtain ⟨mV, zz⟩ := zV t ht
  have gV : ∃ N, IsUnipotentLogarithm V (t ^ p ^ (n + e₀)) N := ⟨_, mV, zz, rfl⟩
  obtain ⟨⟨r', c', hr'⟩, -, tr⟩ := rk_tr hD cV.1 vu rt ro leV hκ (Ke_of_Cr cV cκ) (Ke_of_Cr cU cκ) gV
  have hrM : SO.U.HasRootsOnCharacters U (t ^ p ^ (n + e₀)) (SaturatedLogarithmImage D U) fun i => c i ^ p ^ (n + e₀) := by
    simpa using liesOverRationalPointOutside_pow_mul_conj cU.1 kb hr (p ^ (n + e₀)) 1
  have nb : SaturatedLogarithmImage D U ≠ U := rk_ne hD cU.1 mx (Submodule.subset_span ⟨w, l, hw, hl, rfl⟩) f0
  obtain ⟨ma, -⟩ := tr _ _ _ c' hrM hr' nb
  obtain ⟨i', hi'⟩ := ma i
  obtain ⟨j', hj'⟩ := ma j
  have m1 : (c' i' : Y.Q) * (c' j' : Y.Q)⁻¹ ∈ V := mul_mem (c' i').2 (inv_mem (c' j').2)
  have E : ∀ (x : U) (x' : V), ((x ^ p ^ (n + e₀) : U) : Y.Q)⁻¹ * x' ∈ SaturatedLogarithmImage D U →
      w.foldr (lg ·.1) (zC p ∘ I U x') = ((p ^ (n + e₀) : ℕ) : ℂ_[p]) • w.foldr (lg ·.1) (zC p ∘ I U x) := fun x x' hb => by
    have e1 : (x' : Y.Q) = (x : Y.Q) ^ p ^ (n + e₀) * (((x ^ p ^ (n + e₀) : U) : Y.Q)⁻¹ * x') := by simp
    rw [e1, foldr_lg_pairing_mul hD hI cU.1 w (pow_mem x.2 _) (mem_saturatedLogarithmImage_iff.1 hb).1, rk_b0 hD cU.1 hI mx hb hw, add_zero, foldr_lg_pairing_pow hD hI cU.1 w x.2]
  obtain ⟨a', b', h', ea, eb⟩ := isNormPair_foldr_lg hD hI cU cV leV (n + e₀) T zV zU (isNormPair_pairing hI cU cV leV m1) w
  obtain ⟨φ, eφ⟩ := exists_monoidHom_eq_form (u_ho hI cV.1 m1)
  refine ⟨b', a', z0, ?_, corestriction_of_isNormPair h', ?_⟩
  · rw [ea]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, _, _, hw, ⟨_, hκ, r', c', i', j', gV, trivialMod_saturatedLogarithmImage hκ cκ (Ke_of_Cr cV cκ) gV, hr', rfl⟩,
      ⟨isForm_padicComplex_comp (u_ho hI cV.1 m1), φ, (isPairingDual_iff hI cV.1 m1 φ).2 ⟨1, fun z => by simp [← eφ z]⟩, fun z => by simp [← eφ z]⟩, rfl⟩)
  · have e1 := congrFun eb z0
    rw [foldr_lg_pairing_mul hD hI cU.1 w (leV (c' i').2) (inv_mem (leV (c' j').2)), foldr_lg_pairing_inv hD hI cU.1 w (leV (c' j').2), E _ _ hi', E _ _ hj', hw] at e1
    have e2 := congrFun (foldr_lg_pairing_mul hD hI cU.1 w (c i).2 (inv_mem (c j).2)) z0
    rw [foldr_lg_pairing_inv hD hI cU.1 w (c j).2] at e2
    rw [← add_assoc]
    refine not_prime_pow_dvd_of_norm_lt ?_ hc2
    simp only [Function.comp_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, Nat.cast_pow] at e1 e2
    rw [e1, e2]; ring

omit hD vu hI in
theorem gw_of_RT_RO (rt : SO.U.UnipotentRoots) (ro : RootsMapOntoRoots) : WordImageGrowth := by
  intro p _ Y D hD vu k _ mx U cU
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  exact ⟨Sg_Fa hD vu hI cU, Sg_Fb hD vu hI rt ro mx cU⟩
end ProPGrothendieck.SO.A
