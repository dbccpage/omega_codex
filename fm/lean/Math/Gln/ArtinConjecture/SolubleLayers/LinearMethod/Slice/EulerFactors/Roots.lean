import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SettingExistence.Roots
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.Moving
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.EulerPolynomials

noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceEulerFactors
open Function Polynomial IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {Y : R.Slice D.toR} {A O F ι : Type} [CommRing A] [CommRing O] [Field F] [Fintype ι]
  {M : Meas Y} {w : Place p}

theorem res_prod [Nontrivial O] (j : A →+* O) {P G : A[X]} (α : ι → O) (h : P.map j = ∏ i, (X - C (α i))) :
    j (P.resultant G (Fintype.card ι)) = ∏ i, G.eval₂ j (α i) := by
  have := resultant_prod_left .univ (fun i => X - C (α i)) (G.map j) G.natDegree (by simp) natDegree_map_le
  rw [← resultant_map_map, h]
  simpa [resultant_X_sub_C_left _ _ _ natDegree_map_le, eval_map] using this

theorem eval_reflect (j : A →+* O) {u v : O} (e : v * u = 1) {n : ℕ} (H : A[X]) (h : H.natDegree ≤ n) :
    u ^ n * (H.reflect n).eval₂ j v = H.eval₂ j u ∧
      u ^ n * (v * (H.reflect n).derivative.eval₂ j v) + u * H.derivative.eval₂ j u = n * H.eval₂ j u := by
  revert H
  refine induction_with_natDegree_le _ n (by simp) (fun m a _ le => ?_) fun f g _ _ a b => ?_
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    have d : ∀ u m, u * (C a * X ^ m).derivative.eval₂ j u = (m : ℕ) * j a * u ^ m := fun u m => by
      rw [derivative_C_mul_X_pow]; cases m <;> simp; ring
    rw [reflect_C_mul_X_pow, revAt_le le, Nat.add_sub_cancel_left, d, d]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Nat.cast_add]
    exact ⟨by linear_combination j a * u ^ m * pow_mul_pow_eq_one k e, by linear_combination k * j a * u ^ m * pow_mul_pow_eq_one k e⟩
  · simp only [reflect_add, derivative_add, eval₂_add]
    exact ⟨by linear_combination a.1 + b.1, by linear_combination a.2 + b.2⟩

variable (Y) in
theorem exists_closure : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (j : Y.Λ →+* F), Injective j :=
  ⟨AlgebraicClosure (FractionRing Y.Λ), _, inferInstance, (algebraMap (FractionRing Y.Λ) _).comp (algebraMap _ _),
    (algebraMap (FractionRing Y.Λ) (AlgebraicClosure (FractionRing Y.Λ))).injective.comp (IsFractionRing.injective Y.Λ (FractionRing Y.Λ))⟩

theorem p_bar : (p : Y.Λbar) = 0 := by simpa using Ideal.Quotient.eq_zero_iff_mem.2 Y.p_mem

theorem resDeg_ne (L : Fld D) (w : Place p) : w.resDeg L.U / w.resDeg D.K ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (w.resDeg_pos L.U) (w.resDeg_dvd (K := D.K.toSubgroup) L.le_K)) (w.resDeg_pos D.K)).ne'

theorem isUnit_at_root {j : Y.Λ →+* O} (n : ∀ a ∉ Y.𝔓, IsUnit (j a)) {G : Y.Λ[X]} (h : G.eval 1 ∉ Y.𝔓) {u : O} {k : ℕ} (e : u ^ p ^ k = 1) :
    IsUnit (G.eval₂ j u) := by
  have : CharP Y.Λbar p := (CharP.charP_iff_prime_eq_zero hp.1).2 p_bar
  have r := res_prod (Ideal.Quotient.mk Y.𝔓) (P := X ^ p ^ k - C 1) (G := G) (fun _ : Fin (p ^ k) => 1) (by simp [sub_pow_char_pow])
  rw [Fintype.card_fin, eval₂_at_one] at r
  have un := n _ (mt Ideal.Quotient.eq_zero_iff_mem.2 (r.trans_ne (Finset.prod_ne_zero_iff.2 fun _ _ => mt Ideal.Quotient.eq_zero_iff_mem.1 h)))
  obtain ⟨a, b, -, -, eq⟩ := exists_mul_add_mul_eq_C_resultant (X ^ p ^ k - C 1) G natDegree_X_pow_sub_C.le le_rfl (.inl (NeZero.ne _))
  rw [← eval₂_C j u, ← eq] at un
  exact isUnit_of_mul_isUnit_left (y := b.eval₂ j u) (by simpa [e] using un)

variable (hM : M.Laws)
include hM

theorem exists_roots [IsAlgClosed F] (j : Y.Λ →+* F) (hw : w ∉ D.pR) : ∃ α : ZMod p → F, (Y.H w).map j = ∏ i, (1 - C (α i) * X) := by
  have c : (((Y.H w).map j).reflect p).coeff p = 1 := by simp [hM.H_coeff_zero w hw]
  have le := natDegree_reflect_le.trans (max_le (le_refl p) ((natDegree_map_le (f := j)).trans (hM.H_natDegree w hw)))
  rw [← reflect_reflect (N := p) (p := (Y.H w).map j)]
  generalize ((Y.H w).map j).reflect p = P at c le
  have s := IsAlgClosed.splits P
  classical
  have k : ZMod p ≃ P.roots := Fintype.equivOfCardEq (by simp [← s.natDegree_eq_card_roots, natDegree_eq_of_le_of_coeff_ne_zero le (c ▸ one_ne_zero)])
  refine ⟨fun i => k i, .trans (congrArg₂ _ (ZMod.card p).symm ?_) (G.MkFrame.reflect_prod ..)⟩
  exact (s.eq_prod_roots_of_monic (monic_of_natDegree_le_of_coeff_eq_one _ le c)).trans ((k.prod_comp fun a => X - C (a : F)).trans
    (congrArg Multiset.prod (Multiset.map_univ P.roots fun a => X - C a))).symm

theorem roots [Nontrivial O] (L : Fld D) (hw : w ∉ D.pR) {j : Y.Λ →+* O} {α : ZMod p → O} (h : (Y.H w).map j = ∏ i, (1 - C (α i) * X)) :
    (M.H L w).map j = ∏ i, (1 - C (α i ^ (w.resDeg L.U / w.resDeg D.K)) * X) := by
  obtain ⟨F, _, _, i, inj⟩ := exists_closure Y
  obtain ⟨β, hβ⟩ := exists_roots hM i hw
  have e := hM.roots L w hw F i β inj hβ
  generalize w.resDeg L.U / w.resDeg D.K = n at e
  obtain ⟨N, hN⟩ : ∃ N : Y.Λ[X], ∀ {O : Type} [CommRing O] [Nontrivial O] {j : Y.Λ →+* O} {α : ZMod p → O},
      (Y.H w).map j = ∏ i, (1 - C (α i) * X) → N.map j = ∏ i, (1 - C (α i ^ n) * X) := by
    refine ⟨(((Y.H w).reflect p).map C).resultant (1 - X ^ n * C X) (Fintype.card (ZMod p)), fun {O _ _ j α} h =>
      (res_prod (mapRingHom j) (fun i => C (α i)) ?_).trans (Finset.prod_congr rfl fun _ _ => ?_)⟩
    · rw [Polynomial.map_map, mapRingHom_comp_C, ← Polynomial.map_map, ← reflect_map, h, ← G.MkFrame.reflect_prod]; simp [Polynomial.map_prod]
    · rw [eval₂_sub, eval₂_mul]; simp
  rw [map_injective i inj (e.trans (hN hβ).symm), hN h]

theorem torsion [IsAlgClosed F] {j : Y.Λ →+* F} (h : ∀ a ∈ maximalIdeal Y.Λ, j a = 0) (hw : w ∉ D.pR) {t b L z}
    (e : ((M.sys t b L).H w).eval₂ j z = 0) : IsOfFinOrder z := by
  obtain ⟨α, hα⟩ := exists_roots hM j hw
  let k : Y.Λbar →+* F := Ideal.Quotient.lift _ j fun a m => h a (le_maximalIdeal_of_isPrime Y.𝔓 m)
  have one : ∀ y, k (Y.axis₀ (D.θ₀ y)) = 1 := fun y => by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Y.axis₀ (D.θ₀ y - 1))
    have := Y.axis_finite.to_isIntegral.isLocalHom Y.axis_injective
    have : k (Y.axis₀ (D.θ₀ y - 1)) = 0 := (congrArg k ha.symm).trans (h a fun u => by
      replace u := u.map (Ideal.Quotient.mk Y.𝔓)
      rw [ha] at u
      simpa [D.constantCoeff_θ₀] using (isUnit_of_map_unit Y.axis _ u).map MvPowerSeries.constantCoeff)
    simpa only [map_sub, map_one, sub_eq_zero] using this
  have tor : ∀ u, ((Y.H w).map j).eval u = 0 → 1 = u ^ (2 * p) := fun u e => by
    obtain ⟨φ, hφ⟩ : ∃ φ : D.GK, w.IsFrob D.K φ := ⟨_, D.isFrob_someFrob D.K le_rfl w⟩
    have pw : k.mapMatrix (Y.V φ) ^ (2 * p) = 1 := by
      rw [← map_pow, ← map_pow]
      change ((D.V D.θ₀ _).map Y.axis₀).map k = 1
      rw [D.V_K1 _ (G.Char.pow_mem_K1 φ.2)]; simp [one]
    rw [show j = k.comp (Ideal.Quotient.mk Y.𝔓) from rfl, ← Polynomial.map_map, hM.H_axis w hw φ hφ, eval_map] at e
    generalize Y.V φ = N at pw e
    have d : (1 - u • k.mapMatrix N).det = 0 := .trans (congrArg _ (by ext a b; by_cases ab : a = b <;> simp [ab, mul_comm u]))
      (((eval₂RingHom k u).map_det _).symm.trans e)
    have := map_dvd Matrix.detMonoidHom (one_sub_dvd_one_sub_pow (u • k.mapMatrix N) (2 * p))
    rw [Matrix.coe_detMonoidHom, d, _root_.smul_pow, pw, Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_sub] at this
    simpa [hp.1.ne_zero, sub_eq_zero] using this
  rw [← eval_map, Meas.sys, D.eulerPoly_map_char j (by rw [← map_natCast k, p_bar, map_zero]), roots hM L hw hα, eval_comp, eval_prod] at e
  have n0 := resDeg_ne L w
  have sq : (D.branch F b (D.someFrob L.U L.le_K w) : F) ^ 2 = 1 := by
    cases b <;> rcases Int.units_eq_one_or (D.ω (D.someFrob L.U L.le_K w)) with e | e <;> simp [R.Setting.branch, e]
  generalize (D.branch F b _ : F) = s at e sq
  generalize w.resDeg L.U / w.resDeg D.K = n at e n0
  obtain ⟨i, -, e⟩ := Finset.prod_eq_zero_iff.1 e
  simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one, sub_eq_zero] at e
  have a0 : α i ≠ 0 := fun a => by simp [a, n0] at e
  have a := tor (α i)⁻¹ (by rw [hα, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a0]))
  rw [inv_pow, one_eq_inv] at a
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, NeZero.pos _, by
    simpa only [mul_pow, pow_right_comm _ n, a, pow_mul s, sq, one_pow, one_mul] using congrArg (· ^ (2 * p)) e.symm⟩

theorem exists_roots_reduction_H_probe (q : D.Probe) : ∃ α : ZMod p → Y.Λbar, (Y.H q.w).map (Ideal.Quotient.mk Y.𝔓) = ∏ i, (1 - C (α i) * X) ∧ α 0 = 1 ∧
    ∀ i, ∀ n ≠ 0, α i ^ n = 1 → i = 0 := by
  refine ⟨fun i => Y.axis₀ (D.θ₀ (D.ξ i q.φ)), ?_, by simp [q.ξ_zero_φ], fun i n n0 e => by_contra fun ne => q.ξ_ne_one i ne ?_⟩
  · rw [hM.H_axis _ (q.notMem D.isGoodModulus_basePlaces) q.φK q.isDeep.isFrob, ← Matrix.det_diagonal]
    change ((D.V D.θ₀ _).map Y.axis₀).charpolyRev = _
    rw [D.V_K1 _ q.φ_mem_K1]
    exact congrArg Matrix.det (Matrix.ext fun a b => by by_cases h : a = b <;> simp [h])
  · have : Y.axis₀ (D.θ₀ (D.ξ i q.φ ^ n)) = Y.axis₀ (D.θ₀ (1 ^ n)) := by simpa using e
    exact pow_left_injective n0 (D.θ₀_injective (Units.ext (MvPowerSeries.ext fun m =>
      (ZMod.castHom (dvd_refl p) Y.𝔽).injective (congrArg (MvPowerSeries.coeff m) (Y.axis_injective this)))))

theorem eval_neg_one_H_not_mem (q : D.Probe) : (Y.H q.w).eval (-1) ∉ Y.𝔓 := by
  obtain ⟨α, h, a0, tor⟩ := exists_roots_reduction_H_probe hM q
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, h, eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun i _ e => ?_
  replace e : 1 + α i = 0 := by simpa using e
  obtain rfl := tor i 2 two_ne_zero (by linear_combination (α i - 1) * e)
  have : CharP Y.Λbar p := (CharP.charP_iff_prime_eq_zero hp.1).2 p_bar
  exact Ring.two_ne_zero ((ringChar.eq Y.Λbar p).trans_ne D.p_ne_two) (by linear_combination e - a0)

theorem eulerPolynomial_eval_one_eq_zero (q : D.Probe) : (Y.H q.w).eval 1 = 0 := by
  have hw := q.notMem D.isGoodModulus_basePlaces
  obtain ⟨n, hn, e⟩ := R.Red.exists_c_smul q
  have c := hM.H_c _ hw
  rw [← hM.H_smul _ (G.MkFrame.smul_notMem hw D.conjugation_mem_conjugationFixedField) n (D.N_le_K hn), ← mul_smul, show (n * D.c) • q.w = q.w from congrArg Marked.w e] at c
  have a := (eval_reflect (.id _) (one_mul 1) _ (hM.H_natDegree _ hw)).1
  have b := (eval_reflect (.id _) (u := -1) (v := -1) (by simp) _ (hM.H_natDegree _ hw)).1
  simp only [c, eval₂_id, eval_mul, eval_C, one_pow, D.p_odd.neg_one_pow] at a b
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (ne_of_mem_of_not_mem Y.𝔓.zero_mem (eval_neg_one_H_not_mem hM q)).symm)
    (by linear_combination -(Y.H q.w).eval (-1) * a - (Y.H q.w).eval 1 * b)

theorem probe (L : Fld D) (z : PlaceAboveAuxiliaryPrime D) : ∃ G, M.H L z.w = (1 - X) * G ∧ G.eval 1 ∉ Y.𝔓 := by
  have hq := z.1.notMem D.isGoodModulus_basePlaces
  have hw : z.w ∉ D.pR := G.MkFrame.smul_notMem hq (D.setting_le_conjugationFixedField z.2.2)
  have eq : Y.H z.w = Y.H z.1.w := hM.H_smul _ hq _ z.2.2
  obtain ⟨G, hG⟩ : 1 - X ∣ M.H L z.w := by
    obtain ⟨F, _, _, j, inj⟩ := exists_closure Y
    obtain ⟨α, h⟩ := exists_roots hM j hw
    have := eulerPolynomial_eval_one_eq_zero hM z.1
    rw [← eq, ← map_eq_zero_iff j inj, ← eval_one_map, h] at this
    rw [← neg_sub, neg_dvd, ← C_1, dvd_iff_isRoot, IsRoot, ← map_eq_zero_iff j inj, ← eval_one_map, roots hM L hw h]
    simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] at this ⊢
    exact this.imp fun i e => by simp [← e]
  obtain ⟨α, h, a0, tor⟩ := exists_roots_reduction_H_probe hM z.1
  have e := roots hM L hw (eq ▸ h)
  rw [hG, Fintype.prod_eq_mul_prod_compl 0, a0, one_pow, C_1, one_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_X] at e
  refine ⟨G, hG, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_one_map, mul_left_cancel₀ (sub_ne_zero.2 (X_ne_C 1).symm) e, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun i m e => Finset.mem_compl.1 m (Finset.mem_singleton.2 (tor i _ (resDeg_ne L z.w) (.symm (by simpa [sub_eq_zero] using e))))

end ArtinSoluble.L.SliceTheory.SliceEulerFactors
