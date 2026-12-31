import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.TransportMatrix
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.CoefficientBound
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.SharpConditions
import Gln.AbelianVarieties.MumfordTate.TateForms.FieldTheory.TranscendenceDegree.Tower

open Polynomial Filter Finset Topology
noncomputable section
namespace MumfordTateTateForms.LG.Ke
variable {p : ℕ} [hp : Fact p.Prime] {h : ℤ_[p]}

theorem cubic_legendre (h2 : p ≠ 2) (l : ℤ_[p]) (a : IsUnit l) (b : IsUnit (1 - l)) : Cub ((X - C 0) * (X - C 1) * (X - C l)) where
  two := h2
  mon := ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)
  deg := by compute_degree!
  cop := (separable_X_sub_C.mul separable_X_sub_C (isCoprime_X_sub_C_of_isUnit_sub (by simp))).mul separable_X_sub_C
    (.mul_left (isCoprime_X_sub_C_of_isUnit_sub (by simpa using a)) (isCoprime_X_sub_C_of_isUnit_sub b))
theorem binomial_mul_neg_one_pow_eq_centralCoeff (hh : 2 * h = 1) (m) : ((bz h 0 m : ℤ_[p]) : ℚ_[p]) * (-1) ^ m = legendreDiscConstant _ m := by
  have hq : 2 * (h : ℚ_[p]) = 1 := by exact_mod_cast congrArg ((↑) : _ → ℚ_[p]) hh
  induction m with
  | zero => simp [binomialTerm_zero, legendreDiscConstant]
  | succ m ih =>
    have e := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (succ_mul_binomial_succ h 0 m)
    simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_neg, PadicInt.coe_natCast, PadicInt.coe_one,
      Nat.cast_zero, PadicInt.coe_zero] at e
    refine mul_left_cancel₀ (a := (2 * (m + 1) : ℚ_[p])) (by exact_mod_cast (by omega : 2 * (m + 1) ≠ 0)) ?_
    rw [centralCoeff_succ, ← ih]
    linear_combination -2 * (-1) ^ m * e + (-1) ^ m * ((bz h 0 m : ℤ_[p]) : ℚ_[p]) * hq
theorem padicPeriodMap_transport_eq (c : Cub (p := p) (X ^ 3 - X)) (hh : 2 * h = 1) (t : ℤ_[p]) {J} (hJ : GP.IsTrans (t : ℚ_[p]) J) :
    KedlayaTransportMatrix h (X ^ 3 - X) (C (-(t + 1)) * (X * (X - 1))) = J := by
  ext a b
  refine (hs_congr (hJ a b) fun k => ?_).tsum_eq
  obtain ⟨c', -, r⟩ := centralCoeff_reduction_exact (F := ℚ_[p]) k
  obtain ⟨-, S, r⟩ := r a
  have := congrFun (c.uniq (red_smul (legendreDiscConstant _ k) (c.spec k (X ^ a.1 * (X * (X - 1)) ^ k))) (u := fun b => ((GP.co k).2 a b : ℚ)) ⟨2 * S, by
    have e := KE.kedlaya_C_sub_half_mul_two (F := ℚ_[p]) two_ne_zero k
    have d : derivative (X ^ 3 - X : ℚ_[p][X]) = 3 * X ^ 2 - 1 := by
      rw [derivative_sub, derivative_X_pow, map_natCast, derivative_X]; norm_num
    simp only [up, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one, d, derivative_mul,
      derivative_ofNat]
    linear_combination r + S * (3 * X ^ 2 - 1) * e⟩) b
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [← this, ← binomial_mul_neg_one_pow_eq_centralCoeff hh, zero_add, mul_pow (C _), ← C_pow, mul_left_comm (X ^ a.1), (c.fn b).smul, neg_pow]
  push_cast; ring

open IntermediateField in
theorem two_of {l α β : ℚ_[p]} (ab : α ≠ β) {J T : GP.M2 ℚ_[p]} (d : J.det = 1) (e : T * J = J * !![α, 0; 0, β])
    (H : GP.Two l (J * !![1, 0; 0, -1] * J.adjugate)) : GP.Two l T := by
  refine H.trans (trdeg_adjoin_le_of_isAlgebraic_image (RingHom.id _) _ _ fun y hy => ?_)
  rw [RingHom.coe_id, Set.image_id]
  set K := adjoin ℚ (insert l (Set.range (Function.uncurry T)))
  have al : ∀ x ∈ K, x ∈ algebraicClosure K ℚ_[p] := fun x hx => IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : K)
  have t : ∀ a b, T a b ∈ K := fun a b => subset_adjoin _ _ (.inr ⟨(a, b), rfl⟩)
  have hT : T = J * !![α, 0; 0, β] * J.adjugate := by rw [← e, mul_assoc, Matrix.mul_adjugate, d, one_smul, mul_one]
  have v : ∀ a b, T a b = (J * !![α, 0; 0, β] * J.adjugate) a b := fun a b => congrFun (congrFun hT a) b
  rw [Matrix.det_fin_two] at d
  simp only [Fin.forall_fin_two] at v
  have m : ∀ α β : ℚ_[p], J * !![α, 0; 0, β] * J.adjugate = !![α * J 0 0 * J 1 1 - β * J 0 1 * J 1 0, (β - α) * J 0 0 * J 0 1;
      (α - β) * J 1 0 * J 1 1, β * J 0 0 * J 1 1 - α * J 0 1 * J 1 0] := fun α β => by
    rw [Matrix.adjugate_fin_two]; nth_rw 1 [Matrix.eta_fin_two J]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]; ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
  rw [m] at hy v
  simp at v
  obtain ⟨⟨v0, v1⟩, v2, v3⟩ := v
  have c : α - β ∈ algebraicClosure K ℚ_[p] := by
    refine mem_algebraicClosure_iff.2 (.of_pow two_pos (mem_algebraicClosure_iff.1 (al _ ?_)))
    convert add_mem (pow_mem (sub_mem (t 0 0) (t 1 1)) 2) (mul_mem (K.natCast_mem 4) (mul_mem (t 0 1) (t 1 0))) using 1
    rw [v0, v1, v2, v3]; push_cast
    linear_combination -(α - β) ^ 2 * (J 0 0 * J 1 1 - J 0 1 * J 1 0 + 1) * d
  have k : ∀ y x, x ∈ K → y * (α - β) = x → IsAlgebraic K y := fun y x hx e =>
    mem_algebraicClosure_iff.1 (eq_div_of_mul_eq (sub_ne_zero.2 ab) e ▸ div_mem (al x hx) c)
  rcases hy with rfl | ⟨⟨a, b⟩, rfl⟩
  · exact mem_algebraicClosure_iff.1 (al _ (subset_adjoin _ _ (.inl rfl)))
  clear hT H e al c m
  change IsAlgebraic K (Matrix.of _ a b)
  fin_cases a <;> fin_cases b
  · exact k _ _ (sub_mem (t 0 0) (t 1 1)) (by simp [v0, v3]; ring)
  · exact k _ _ (add_mem (t 0 1) (t 0 1)) (by simp [v1]; ring)
  · exact k _ _ (add_mem (t 1 0) (t 1 0)) (by simp [v2]; ring)
  · exact k _ _ (sub_mem (t 1 1) (t 0 0)) (by simp [v0, v3]; ring)

theorem _root_.MumfordTateTateForms.LG.kedlaya_frobenius : KedlayaProposition := fun tr p hp l h4 hl ht => by
  have h2 : p ≠ 2 := by omega
  obtain ⟨J, hJ, d, H⟩ := tr p l (by have := hp.out.two_le; omega) hl ht
  obtain ⟨s, hs⟩ : ∃ s : ℤ_[p], (s : ℚ_[p]) = l + 1 := ⟨⟨_, hl.le⟩, rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by ring⟩
  obtain rfl : (t : ℚ_[p]) = l := by simpa using hs
  have n : ‖t + 1‖ < 1 := by rwa [← hs] at hl
  have u2 : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_def]
    have := KE.kedlaya_padic_norm_two_eq_one h2; push_cast; exact this
  have nu := PadicInt.not_isUnit_iff.2 n
  obtain ⟨h, hh⟩ := u2.exists_right_inv
  have c := cubic_legendre h2 (-1) isUnit_one.neg (by convert u2 using 1; norm_num)
  have c' := cubic_legendre h2 t (by
      have := (IsLocalRing.isUnit_or_isUnit_of_add_one (a := t + 1) (b := -t) (by ring)).resolve_left nu; simpa using this)
    ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := t + 1) (b := 1 - t) (by convert u2 using 1; ring)).resolve_left nu)
  have lq : up ((X - C 0) * (X - C 1) * (X - C t)) = GP.leg (t : ℚ_[p]) := by simp [up, GP.leg]; exact .inl rfl
  rw [show (X - C 0) * (X - C 1) * (X - C (-1)) = (X ^ 3 - X : ℤ_[p][X]) by simp; ring] at c
  rw [show (X - C 0) * (X - C 1) * (X - C t) = X ^ 3 - X + C (-(t + 1)) * (X * (X - 1)) by simp; ring] at c' lq
  have f := flat c c' (Dvd.dvd.mul_right (by
    rw [← map_natCast C]; exact _root_.map_dvd C ((PadicInt.norm_lt_one_iff_dvd _).1 n).neg_right) _) hh
  obtain ⟨α, β, ab, e⟩ := transportSum_diag (h := h) c h4
  rw [padicPeriodMap_transport_eq c hh t hJ, e] at f
  simp only [GP.FrobAt, ← lq, isFrob_iff c' hh]
  exact ⟨existsUnique_eq, fun T e => by rw [e]; exact two_of ab d f H⟩

end MumfordTateTateForms.LG.Ke
