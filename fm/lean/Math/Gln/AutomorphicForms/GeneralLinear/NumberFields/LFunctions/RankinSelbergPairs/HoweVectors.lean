import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
namespace Howe

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} (L : Place v) {W : GLv v n → ℂ} {t : kv v}

theorem sum_equiv {H : Type} [Group H] {U : Subgroup H} [Fintype (H ⧸ U)] {F : H → ℂ} (hF : ∀ a, ∀ k ∈ U, F (a * k) = F a) (e : H ≃ H) (he : ∀ a b, a⁻¹ * b ∈ U ↔ (e a)⁻¹ * e b ∈ U) :
    ∑ x : H ⧸ U, F (e x.out) = ∑ x : H ⧸ U, F x.out := by
  let E : H ⧸ U ≃ H ⧸ U := Quotient.congr e fun a b => by simpa only [QuotientGroup.leftRel_apply] using he a b
  rw [← E.sum_comp fun x => F x.out]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (e x.out)
  rw [show E x = QuotientGroup.mk (e x.out) from congrArg E x.out_eq.symm, hk, hF _ _ k.2]

theorem shift_pow {R : Type} [CommRing R] (k : ℕ) (i j : Fin n) : (shift R n ^ k) i j = if i.val = j.val + k then 1 else 0 := by
  induction k generalizing j with
  | zero => simp [one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, mul_apply]
    by_cases h : j.val + 1 < n
    · rw [Finset.sum_eq_single ⟨j + 1, h⟩ (fun b _ hb => by simp [shift, show b.val ≠ j + 1 from fun e => hb (Fin.ext e)]) (by simp), ih]
      simp [shift, add_assoc, add_comm 1]
    · rw [ite_eq_right (by omega)]
      exact Finset.sum_eq_zero fun b _ => by simp [shift, show b.val ≠ j + 1 by omega]

theorem aeval_shift {R : Type} [CommRing R] [Algebra ℤ R] (P : Polynomial ℤ) (i j : Fin n) : P.aeval (shift R n) i j = if j ≤ i then (P.coeff (i - j) : R) else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, Matrix.add_apply, hP, hQ]; split_ifs <;> simp
  | monomial k a =>
    rw [Polynomial.aeval_monomial, eq_intCast, ← zsmul_eq_mul, Matrix.smul_apply, shift_pow, Polynomial.coeff_monomial]
    split_ifs <;> first | omega | simp

theorem conj_apply (c : (kv v)ˣ) (g : GLv v n) (i j : Fin n) : (torus n c * g * (torus n c)⁻¹).val i j = c.val ^ ((j : ℤ) - i) * g.val i j := by
  rw [torus, diagonal_units_inv₂]
  simp only [Units.val_mul, dg, mul_diagonal, diagonal_mul, Pi.inv_apply, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  rw [mul_right_comm, ← zpow_natCast, ← zpow_natCast, ← div_eq_mul_inv, ← zpow_sub₀ c.ne_zero]
  congr 2; omega

theorem sup_conj (c : (kv v)ˣ) (g : GLv v n) : sup 0 (torus n c * g * (torus n c)⁻¹) = c * sup 0 g := by
  simp only [sup, Finset.mul_sum, conj_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [show (j : ℤ) - i = 1 by omega, zpow_one]
  · simp

theorem lower_conj (ht : ‖t‖ < 1) {c : (kv v)ˣ} (hc : ‖c.val‖⁻¹ ≤ ‖t‖) {b : GLv v n} (h1 : ∀ i j, ‖b.val i j‖ ≤ 1) (h2 : ∀ i, ‖b.val i i - 1‖ ≤ ‖t‖) (h3 : ∀ i j, i < j → b.val i j = 0) :
    torus n c * b * (torus n c)⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  refine (mem_Kl ht).2 fun i j => ?_
  rw [Matrix.sub_apply, conj_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h3 i j h, h.ne]
  · simpa using h2 i
  · rw [one_apply_ne h.ne', sub_zero, norm_mul, _root_.norm_zpow]
    refine (mul_le_of_le_one_right (by positivity) (h1 i j)).trans (le_trans ?_ hc)
    rw [← _root_.zpow_neg_one]
    exact zpow_le_zpow_right₀ ((inv_le_one₀ (norm_pos_iff.2 c.ne_zero)).1 (hc.trans ht.le)) (by rw [Fin.lt_def] at h; omega)

theorem norm_sup {k : GLv v n} (hk : k ∈ PrincipalCongruenceSubgroup₉ v n t) : ‖sup 0 k‖ ≤ ‖t‖ := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
  split_ifs with h
  · simpa [one_apply_ne (show i ≠ j by rintro rfl; omega)] using hk.2 i j
  · simp

variable {L} {c e : (kv v)ˣ}
theorem char_mul (h : L.Scale c e) {k k' : GLv v n} (hk : k ∈ PrincipalCongruenceSubgroup₉ v n e.val) (hk' : k' ∈ PrincipalCongruenceSubgroup₉ v n e.val) : L.ψ (-(c * sup 0 (k * k'))) = L.ψ (-(c * sup 0 k)) * L.ψ (-(c * sup 0 k')) := by
  rw [← mul_one (L.ψ _), ← h.eq_one (sup_Kl hk hk'), ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1; ring

theorem cancel (x : kv v) : L.ψ x * L.ψ (-x) = 1 := by rw [← AddChar.map_add_eq_mul]; simp

theorem mean (h : L.Scale c e) (ht : t ≠ 0) : ∃ ν : GLv v n →₀ ℂ, ∀ W : GLv v n → ℂ, Left (L.ψ.mulShift c) W → IsCongruenceRightInvariant v t W →
    (∀ g (b : GLv v n), (∀ i j, ‖b.val i j‖ ≤ 1) → (∀ i, ‖b.val i i - 1‖ ≤ ‖e.val‖) → (∀ i j, i < j → b.val i j = 0) → W (g * b) = W g) →
    act ν W 1 = W 1 ∧ IsHowe (L.ψ.mulShift c) e (act ν W) := by
  obtain ⟨s, s0, -, s1, s2⟩ := exists_small ht (pow_ne_zero 2 e.ne_zero)
  rw [norm_pow] at s2
  have := finite_index s0 (congr v n e.val) fun k hk => hk.1
  set U := (congr v n s).subgroupOf (congr v n e.val)
  have := Fintype.ofFinite (congr v n e.val ⧸ U)
  let N : ℂ := (Fintype.card (congr v n e.val ⧸ U) : ℕ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Finsupp.equivFunOnFinite.symm fun x : congr v n e.val ⧸ U => N⁻¹ * L.ψ (-(c * sup 0 x.out.val))).mapDomain fun x => x.out.val, fun W h1 h2 h3 => ?_⟩
  generalize hν : (Finsupp.mapDomain _ _ : GLv v n →₀ ℂ) = ν
  let F : GLv v n → congr v n e.val → ℂ := fun g k => L.ψ (-(c * sup 0 k.val)) * W (g * k)
  have e1 : ∀ g, act ν W g = N⁻¹ * ∑ x : congr v n e.val ⧸ U, F g x.out := fun g => by
    rw [← hν, act_mapDomain, Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]
    simp [F, mul_assoc]
  have hF : ∀ g a, ∀ k ∈ U, F g (a * k) = F g a := fun g a k hk => by
    simp only [F, Subgroup.coe_mul]
    rw [char_mul h a.2 k.2, ← mul_assoc g, smoothOfLevel_iff.1 h2 k.val (Kl_mono s1 hk), ← mul_neg _ (sup 0 k.val), h.eq_one (by rw [norm_neg]; exact (norm_sup hk).trans s2), mul_one]
  refine ⟨?_, h1.act ν, fun g k hk => ?_, fun g p P h0 hp => ?_⟩
  · rw [e1, Finset.sum_congr rfl (g := fun _ => W 1) fun x _ => ?_]
    · simp [N]
    obtain ⟨u, hu, b, hb, uu, lb, e⟩ := gauss h.1 x.out.2
    have : sup 0 b = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      split_ifs with h
      · exact lb i j (by rw [Fin.lt_def]; omega)
      · rfl
    simp only [F]
    rw [e, char_mul h hu hb, this, one_mul, h3 u b (mem_integralGL_iff_norm_det_eq_one.1 hb.1).1 (fun i => by simpa using hb.2 i i) lb, ← mul_one u, h1 u 1 uu, mul_one, AddChar.mulShift_apply]
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
    rw [← mul_assoc, mul_comm (L.ψ _), cancel, one_mul]
  · rw [e1, e1, mul_left_comm, ← sum_equiv (hF g) (Equiv.mulLeft ⟨k, hk⟩) (by simp [mul_assoc]), Finset.mul_sum _ _ (_ : ℂ), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [F, Equiv.coe_mulLeft, Subgroup.coe_mul, AddChar.mulShift_apply]
    rw [char_mul h hk x.out.2, mul_assoc g]
    linear_combination (-N⁻¹ * L.ψ (-(c * sup 0 x.out.val)) * W (g * (k * x.out.val))) * cancel (L := L) (c * sup 0 k)
  · have p1 : ∀ i j, ‖p.val i j‖ ≤ 1 := fun i j => by
      rw [hp, aeval_shift]; split_ifs
      · exact IsUltrametricDist.norm_intCast_le_one _ _
      · simp
    have p2 : ∀ i, p.val i i = 1 := fun i => by simp [hp, aeval_shift, h0]
    have p3 : ∀ i j, i < j → p.val i j = 0 := fun i j hij => by rw [hp, aeval_shift, ite_eq_right hij.not_ge]
    have p4 : p ∈ KO v n := mem_integralGL_iff_norm_det_eq_one.2 ⟨p1, by rw [det_of_isLowerTriangular p.val fun i j hij => p3 i j hij]; simp [p2]⟩
    have p5 : shift _ n * p.val = p.val * shift _ n := by
      rw [hp]; simpa using congrArg (Polynomial.aeval (shift (kv v) n)) (mul_comm Polynomial.X P)
    let E : congr v n e.val ≃ congr v n e.val := ⟨fun k => ⟨_, Kl_conj p4 k.2⟩, fun k => ⟨_, Kl_conj (inv_mem p4) k.2⟩, fun k => Subtype.ext (by simp [mul_assoc]), fun k => Subtype.ext (by simp [mul_assoc])⟩
    rw [e1, e1, ← sum_equiv (hF g) E fun a b => ⟨fun hab => ?_, fun hab => ?_⟩]
    · congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      show _ * W _ = L.ψ (-(c * sup 0 (p * x.out.val * p⁻¹))) * W (g * (p * x.out.val * p⁻¹))
      rw [← h3 (g * (_ * p⁻¹)) p p1 (by simp [p2]) p3, sup_eq_trace (_ * _), Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, p5, trace_mul_comm, ← mul_assoc, ← mul_assoc,
        Units.inv_mul, one_mul, ← sup_eq_trace]
      congr 2; group
    · have : p * (a⁻¹ * b).val * p⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n s := Kl_conj p4 hab
      show (p * a.val * p⁻¹)⁻¹ * (p * b.val * p⁻¹) ∈ PrincipalCongruenceSubgroup₉ v n s
      convert this using 1; simp [mul_assoc]
    · have : p⁻¹ * ((p * a.val * p⁻¹)⁻¹ * (p * b.val * p⁻¹)) * p⁻¹⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n s := Kl_conj (inv_mem p4) hab
      show a.val⁻¹ * b.val ∈ PrincipalCongruenceSubgroup₉ v n s
      convert this using 1; group

end Howe
open Howe in
theorem s_howe (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_howe K := by
  intro v L n t ht
  obtain ⟨s, s0, s1, s2, -⟩ := exists_small ht ht
  have sp := norm_pos_iff.2 s0
  have dp := norm_pos_iff.2 L.δ.ne_zero
  refine ⟨min ‖s‖ ‖L.δ.val‖, by positivity, fun c e h he => ?_⟩
  have hc : ‖c.val‖⁻¹ ≤ ‖s‖ := by
    rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.2 c.ne_zero)]
    refine le_of_mul_le_mul_right ?_ dp
    rw [one_mul, mul_right_comm, mul_comm]
    refine h.2.symm.trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [sq]
    exact mul_le_mul (he.trans (min_le_left _ _)) (he.trans (min_le_right _ _)) (norm_nonneg _) sp.le
  obtain ⟨t', ht', H⟩ := Kl_small (torus n c)⁻¹ ht
  obtain ⟨ν, hν⟩ := mean (n := n) h ht'
  refine ⟨ν.mapDomain fun y => torus n c * y * (torus n c)⁻¹, fun W h1 h2 => ?_⟩
  have x : ∀ g y : GLv v n, torus n c * (g * y) * (torus n c)⁻¹ = torus n c * g * (torus n c)⁻¹ * (torus n c * y * (torus n c)⁻¹) := fun g y => by group
  obtain ⟨a, b⟩ := hν (fun g => W (torus n c * g * (torus n c)⁻¹)) (fun u g hu => by simp only [x, h1 (torus n c * u * (torus n c)⁻¹) _ (unipotent_diag_conj hu _), sup_conj, AddChar.mulShift_apply])
    (smoothOfLevel_iff.2 fun k hk g => by rw [x]; exact smoothOfLevel_iff.1 h2 _ (by simpa using H k hk) _) fun g b b1 b2 b3 => by
      simp only [x]
      exact smoothOfLevel_iff.1 (smoothOfLevel_mono h2 s2) _ (lower_conj s1 hc b1 (fun i => (b2 i).trans (he.trans (min_le_left _ _))) b3) _
  have y : ∀ g, act (ν.mapDomain fun y => torus n c * y * (torus n c)⁻¹) W (torus n c * g * (torus n c)⁻¹) = act ν (fun g => W (torus n c * g * (torus n c)⁻¹)) g := fun g => by
    rw [act_mapDomain]; simp only [act, x]
  refine ⟨by simpa using (y 1).trans a, ?_⟩
  simpa only [y] using b

end GeneralLinearForms.Pairs
