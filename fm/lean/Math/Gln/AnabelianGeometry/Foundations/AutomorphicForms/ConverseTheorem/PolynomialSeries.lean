import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.IntegerCoefficients
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
variable {Om A : Type} [Field Om] [CommRing A] [Algebra Om A]

variable (A) in
def sp (p : Om[X]) : PowerSeries A := (p.map (algebraMap Om A) : A[X])

theorem ev_map (p : Om[X]) (T : Om) : (p.map (algebraMap Om A)).eval (algebraMap Om A T) = algebraMap Om A (p.eval T) := by
  rw [eval_map, eval₂_at_apply]

theorem ev_comp (p : A[X]) (c T : Om) (d : ℕ) : (p.comp (C (algebraMap Om A c) * X ^ d)).eval (algebraMap Om A T) =
    p.eval (algebraMap Om A (c * T ^ d)) := by simp [eval_comp]

theorem am_cancel {u : Om} (hu : u ≠ 0) {x y : A} (h : algebraMap Om A u * x = algebraMap Om A u * y) : x = y :=
  ((IsUnit.mk0 u hu).map (algebraMap Om A)).mul_right_injective h

theorem den_eval {L Pp : Om[X]} {P : PowerSeries A} {Np p : A[X]} (c : Om) (d : ℕ) (hd : d ≠ 0)
    (hP : sp A Pp * P = Np) (h : sp A L * sg c d hd P = p) (T : Om) :
    algebraMap Om A (Pp.eval (c * T ^ d)) * p.eval (algebraMap Om A T) =
      algebraMap Om A (L.eval T) * Np.eval (algebraMap Om A (c * T ^ d)) := by
  have h1 := congrArg (sg c d hd) hP
  rw [map_mul, sp, sg_coe_eq_comp, sg_coe_eq_comp] at h1
  have h2 : (Pp.map (algebraMap Om A)).comp (C (algebraMap Om A c) * X ^ d) * p =
      L.map (algebraMap Om A) * Np.comp (C (algebraMap Om A c) * X ^ d) := by
    apply coe_injective A
    simp only [coe_mul]
    rw [← h1, ← h, sp]; ring
  have h3 := congrArg (eval (algebraMap Om A T)) h2
  rwa [eval_mul, eval_mul, ev_comp, ev_comp, ev_map, ev_map] at h3

theorem step1 [IsAlgClosed Om] (L L' n d Pp Pm : Om[X]) (P M : PowerSeries A) (Np Nm : A[X]) (c ε : Om) (β : A) (dx : ℕ) (hd : dx ≠ 0) (a : ℤ)
    (hc : c ≠ 0) (hε : ε ≠ 0) (hL' : L' ≠ 0) (hp0 : Pp.coeff 0 = 1) (hP : sp A Pp * P = Np) (hM : sp A Pm * M = Nm)
    (hco : ∀ t, t ≠ 0 → Pp.eval t = 0 → Pm.eval t⁻¹ ≠ 0)
    (h1 : ∀ e, zc (sp A L * sg c dx hd P) e = algebraMap Om A c * β * zc (sp A L' * sg c⁻¹ dx hd M) (a + dx - e))
    (h2 : ∀ T, T ≠ 0 → L.eval T * d.eval (c * T ^ dx) = ε * T ^ a * n.eval (c * T ^ dx) * L'.eval T⁻¹) :
    ∃ N : A[X], sp A n * P = N ∧ ∀ t, t ≠ 0 → algebraMap Om A (ε * Pm.eval t⁻¹) * N.eval (algebraMap Om A t) =
      algebraMap Om A (d.eval t * t) * β * Nm.eval (algebraMap Om A t⁻¹) := by
  set am := algebraMap Om A with ham
  have hM' : sp A Pm * (PowerSeries.C β * M) = (C β * Nm : A[X]) := by rw [coe_mul, ← hM, coe_C]; ring
  have hsC : sg c⁻¹ dx hd (PowerSeries.C β * M) = PowerSeries.C β * sg c⁻¹ dx hd M := by
    rw [map_mul, ← coe_C, sg_coe_eq_comp, C_comp]
  obtain ⟨p, p', e1, e2, e3⟩ := le_conv (Om := Om) (sp A L * sg c dx hd P) (sp A (C c * L') * sg c⁻¹ dx hd (PowerSeries.C β * M)) (a + dx) fun j => by
    rw [h1, ← zc_C_mul_eq_mul, hsC]; congr 1; simp [sp, ham]; ring
  obtain ⟨E, hE1, hE2⟩ : ∃ E, Pm.natDegree ≤ E ∧ Nm.natDegree ≤ E := ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  have hr : ∀ t : Om, t ≠ 0 → (reflect E Pm).eval t = t ^ E * Pm.eval t⁻¹ := fun t ht => eval_reflect (Om := Om) Pm E hE1 t ht
  have polarization_condition : (C ε * reflect E Pm).map am * (n.map am * Np) - Pp.map am * ((d * X).map am * C β * reflect E Nm) = 0 := by
    apply poly_zero_of_inf (Om := Om)
    have hfin : (insert 0 ((fun S : Om => c * S⁻¹ ^ dx) '' {S | L'.IsRoot S})).Finite := ((finite_setOf_isRoot hL').image _).insert _
    refine hfin.infinite_compl.mono fun t ht => ?_
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at ht
    obtain ⟨T, hT⟩ := IsAlgClosed.exists_pow_nat_eq (t / c) (Nat.pos_of_ne_zero hd)
    have ht' : c * T ^ dx = t := by rw [hT]; field_simp
    have hT0 : T ≠ 0 := by rintro rfl; apply ht.1; rw [← ht']; simp [hd]
    have hL0 : L'.eval T⁻¹ ≠ 0 := fun h => ht.2 ⟨T⁻¹, h, by simpa using ht'⟩
    have a1 := den_eval c dx hd hP e1 T
    have a2 := den_eval c⁻¹ dx hd hM' e2 T⁻¹
    have a3 := e3 T hT0
    have a4 := congrArg am (h2 T hT0)
    rw [inv_pow, ← mul_inv, ht'] at a2
    rw [ht'] at a1 a4
    rw [zpow_add₀ hT0, zpow_natCast] at a3
    have a5 : am c * am (T ^ dx) = am t := by rw [← map_mul, ht']
    simp only [Set.mem_ofPred_eq, eval_sub, eval_mul, ham, ev_map, eval_C, eval_X, hr t ht.1, eval_reflect Nm E hE2 t ht.1, map_mul] at a1 a2 a3 a4 a5 ⊢
    apply am_cancel (mul_ne_zero (zpow_ne_zero a hT0) hL0)
    rw [map_mul]
    rw [← ham] at *
    linear_combination (-(am (t ^ E) * am (eval t⁻¹ Pm) * eval (am t) Np)) * a4 - (am (t ^ E) * am (eval t⁻¹ Pm) * am (eval t d)) * a1
      + (am (t ^ E) * am (eval t⁻¹ Pm) * am (eval t d) * am (eval t Pp)) * a3
      + (am (t ^ E) * am (eval t d) * am (eval t Pp) * am (T ^ a) * am (T ^ dx)) * a2
      + (am (t ^ E) * am (eval t d) * am (eval t Pp) * am (T ^ a) * am (eval T⁻¹ L') * β * eval (am t⁻¹) Nm) * a5
  have hcp : IsCoprime Pp (C ε * reflect E Pm) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed Om Om]
    intro t
    simp only [coe_aeval_eq_eval]
    by_cases ht : t = 0
    · left; rw [ht, ← coeff_zero_eq_eval_zero, hp0]; exact one_ne_zero
    · by_cases h : Pp.eval t = 0
      · right; rw [eval_mul, eval_C, hr t ht]; exact mul_ne_zero hε (mul_ne_zero (pow_ne_zero _ ht) (hco t ht h))
      · exact Or.inl h
  have hcp' : IsCoprime (Pp.map am) ((C ε * reflect E Pm).map am) := hcp.map (mapRingHom am)
  obtain ⟨N, hN⟩ := hcp'.dvd_of_dvd_mul_left (z := n.map am * Np) ⟨_, sub_eq_zero.mp polarization_condition⟩
  have h0 : (Pp.map am).coeff 0 = 1 := by rw [coeff_map, hp0, map_one]
  refine ⟨N, ?_, fun t ht => ?_⟩
  · apply cancel_one _ h0
    rw [← coe_mul, mul_comm N, ← hN, coe_mul, ← hP, sp, sp]; ring
  · have h5 : (C ε * reflect E Pm).map am * N = (d * X).map am * C β * reflect E Nm := by
      apply coe_injective A
      apply cancel_one _ h0
      rw [← coe_mul, ← coe_mul]; congr 1
      linear_combination polarization_condition - (C ε * reflect E Pm).map am * hN
    have h6 := congrArg (eval (am t)) h5
    simp only [eval_mul, ham, ev_map, eval_C, eval_X, hr t ht, eval_reflect Nm E hE2 t ht, map_mul] at h6 ⊢
    apply am_cancel (pow_ne_zero E ht)
    linear_combination h6

theorem step2 [Infinite Om] (Lw Lw' n d Q Pm : Om[X]) (P M : PowerSeries A) (N Nm : A[X]) (ε c : Om) (β : A) (dx : ℕ) (hd : dx ≠ 0) (a : ℤ) (e : ℕ)
    (w : Multiset Om) (hw : 0 ∉ w) (hn : n ≠ 0) (hm0 : Pm.coeff 0 = 1) (hP : sp A n * P = N) (hM : sp A Pm * M = Nm)
    (h1 : ∀ t, t ≠ 0 → algebraMap Om A (ε * Pm.eval t⁻¹) * N.eval (algebraMap Om A t) =
      algebraMap Om A (d.eval t * t) * β * Nm.eval (algebraMap Om A t⁻¹))
    (h3 : ∀ T, T ^ e * Lw.eval T = Q.eval T * (w.map fun y => n.eval (y * T ^ dx)).prod)
    (h4 : ∀ T, T ≠ 0 → Lw.eval T * (w.map fun y => d.eval (y * T ^ dx)).prod =
      c * T ^ a * (w.map fun y => n.eval (y * T ^ dx)).prod * Lw'.eval T⁻¹) (j : ℤ) :
    algebraMap Om A (ε ^ w.card) * zc (sp A Lw * (w.map fun y => sg y dx hd P).prod) j =
      algebraMap Om A (c * w.prod) * β ^ w.card * zc (sp A Lw' * (w.map fun y => sg y⁻¹ dx hd M).prod) (a + w.card * dx - j) := by
  set am := algebraMap Om A with ham
  let nn : Om[X] := (w.map fun y => n.comp (C y * X ^ dx)).prod
  have hnn : ∀ T, nn.eval T = (w.map fun y => n.eval (y * T ^ dx)).prod := fun T => by
    simp [nn, eval_multiset_prod, eval_comp]
  have hn0 : nn ≠ 0 := by
    apply Multiset.prod_ne_zero
    simp only [Multiset.mem_map, not_exists, not_and]
    intro y hy h
    rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
    · exact hn h
    · have := congrArg (fun p => p.coeff dx) h
      simp [coeff_C, hd, hd.symm] at this
      exact hw (this ▸ hy)
  have h3' : X ^ e * Lw = Q * nn := Polynomial.funext fun T => by simp [hnn, h3]
  have key : ∀ (p : Om[X]) (S : PowerSeries A) (R : A[X]) (f : Om → Om), sp A p * S = R → ∀ w : Multiset Om,
      (w.map fun y => sg (f y) dx hd S).prod * sp A (w.map fun y => p.comp (C (f y) * X ^ dx)).prod =
        ((w.map fun y => R.comp (C (am (f y)) * X ^ dx)).prod : A[X]) := fun p S R f h w => by
    induction w using Multiset.induction_on with
    | empty => simp [sp]
    | cons y w ih =>
      have := congrArg (sg (f y) dx hd) h
      rw [map_mul, sp, sg_coe_eq_comp, sg_coe_eq_comp] at this
      simp only [Multiset.map_cons, Multiset.prod_cons, coe_mul, sp, Polynomial.map_mul] at ih ⊢
      rw [← ih, ← this, map_comp]; simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]; ring
  rw [← zc_C_mul_eq_mul, ← zc_C_mul_eq_mul]
  refine le_main (Om := Om) _ _ (C (am (ε ^ w.card)) * Q.map am * (w.map fun y => N.comp (C (am y) * X ^ dx)).prod)
    ((w.map fun y => Pm.comp (C y⁻¹ * X ^ dx)).prod.map am)
    (C (am (c * w.prod) * β ^ w.card) * Lw'.map am * (w.map fun y => Nm.comp (C (am y⁻¹) * X ^ dx)).prod) e _ ?_ ?_ ?_ ?_ j
  · rw [coeff_map, coeff_zero_eq_eval_zero, eval_multiset_prod]
    rw [coeff_zero_eq_eval_zero] at hm0
    simp [eval_comp, hd, hm0]
  · have := congrArg (sp A) h3'
    rw [coe_mul, coe_mul, ← key n P N (fun y => y) hP w, coe_C]
    simp only [sp, Polynomial.map_mul, Polynomial.map_pow, map_X, coe_mul, coe_pow, coe_X] at this ⊢
    linear_combination (PowerSeries.C (am (ε ^ w.card)) * (w.map fun y => sg y dx hd P).prod) * this
  · rw [coe_mul, coe_mul, ← key Pm M Nm (fun y => y⁻¹) hM w, coe_C, sp, sp]; ring
  · refine ((finite_setOf_isRoot hn0).insert 0).infinite_compl.mono fun T hT => ?_
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or, Set.mem_ofPred_eq, IsRoot] at hT
    refine ⟨hT.1, ?_⟩
    have b1 : Q.eval T * (w.map fun y => d.eval (y * T ^ dx)).prod = T ^ e * (c * T ^ a * Lw'.eval T⁻¹) := by
      apply mul_left_cancel₀ hT.2
      rw [hnn]; linear_combination T ^ e * h4 T hT.1 - (w.map fun y => d.eval (y * T ^ dx)).prod * h3 T
    have b2 : ∀ w : Multiset Om, 0 ∉ w → am (ε ^ w.card) * eval (am T) (w.map fun y => N.comp (C (am y) * X ^ dx)).prod *
        am (eval T⁻¹ (w.map fun y => Pm.comp (C y⁻¹ * X ^ dx)).prod) = am (w.map fun y => d.eval (y * T ^ dx)).prod * am w.prod *
          am ((T ^ dx) ^ w.card) * β ^ w.card * eval (am T⁻¹) (w.map fun y => Nm.comp (C (am y⁻¹) * X ^ dx)).prod := fun w hw => by
      induction w using Multiset.induction_on with
      | empty => simp
      | cons y w ih =>
        simp only [Multiset.mem_cons, not_or] at hw
        have i1 := ih hw.2
        have i2 := h1 (y * T ^ dx) (mul_ne_zero (Ne.symm hw.1) (pow_ne_zero _ hT.1))
        have i3 : eval T⁻¹ (Pm.comp (C y⁻¹ * X ^ dx)) = eval (y * T ^ dx)⁻¹ Pm := by rw [eval_comp, eval_mul, eval_C, eval_pow, eval_X, mul_inv, inv_pow]
        have i4 : y⁻¹ * T⁻¹ ^ dx = (y * T ^ dx)⁻¹ := by simp [mul_comm]
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, eval_mul, ham, ev_comp, i3, i4, pow_succ]
        generalize eval ((algebraMap Om A) (y * T ^ dx)) N = x1 at *
        simp only [map_mul, ← ham] at i2 ⊢
        have := congrArg₂ (· * ·) i1 i2
        linear_combination this
    have b3 := congrArg am b1
    have b4 : T ^ ((e : ℤ) + (a + w.card * dx)) = T ^ e * T ^ a * (T ^ dx) ^ w.card := by
      rw [zpow_add₀ hT.1, zpow_add₀ hT.1, ← Nat.cast_mul, zpow_natCast, zpow_natCast, ← pow_mul, mul_comm dx]; ring
    simp only [eval_mul, eval_C, ham, ev_map, b4, map_mul] at b3 ⊢
    rw [← ham] at *
    linear_combination am (eval T Q) * b2 w hw + (am w.prod * am ((T ^ dx) ^ w.card) * β ^ w.card *
      eval (am T⁻¹) (w.map fun y => Nm.comp (C (am y⁻¹) * X ^ dx)).prod) * b3
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
