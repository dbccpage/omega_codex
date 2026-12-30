import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.SupersingularDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.KrasnerValuations
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFactorisation
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NondeformingTorsionPoint
open CharactersWithLocalConditions Polynomial EllipticTateModule WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open MoretBaillyTheory (yc IsTorsionBasis₂ Eqv)
open scoped Classical Matrix
noncomputable section
namespace TotallyRealModularity.P
namespace W
open N
theorem lin {κ : Type} [Field κ] {l : ℕ} [Fact l.Prime] [CharP κ l] (θ : (Fin 2 → ZMod l) →+ κ)
    (inj : ∀ m, θ m = 0 → m = 0) (M : Matrix (Fin 2) (Fin 2) (ZMod l)) (ω : κ) (h : ∀ m, θ (M *ᵥ m) = ω * θ m) :
    (M.trace.val : κ) = ω + ω ^ l := by
  have hl : l.Prime := Fact.out
  let i := ZMod.castHom (dvd_refl l) κ
  have iv : ∀ c, i c = (c.val : κ) := fun c => by rw [← map_natCast i, ZMod.natCast_zmod_val]
  have ip : ∀ c, i c ^ l = i c := fun c => by rw [← map_pow, ZMod.pow_card]
  have ex : ∀ m, θ m = i (m 0) * θ ![1, 0] + i (m 1) * θ ![0, 1] := fun m => by
    rw [iv, iv, ← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, ← map_add]
    congr 1
    ext j; fin_cases j <;> simp
  have h0 := (h ![1, 0]).symm.trans (ex _)
  have h1 := (h ![0, 1]).symm.trans (ex _)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    add_zero, zero_add] at h0 h1
  have p0 := congrArg (· ^ l) h0
  have p1 := congrArg (· ^ l) h1
  simp only [add_pow_char, mul_pow, ip] at p0 p1
  have t1 : θ ![0, 1] ≠ 0 := fun c => by simpa using congrFun (inj _ c) 1
  have d : θ ![1, 0] * θ ![0, 1] ^ l - θ ![0, 1] * θ ![1, 0] ^ l ≠ 0 := fun c => by
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast l κ).1 ((Subfield.mem_bot_iff_pow_eq_self κ l
      (x := θ ![1, 0] / θ ![0, 1])).2 (by
        rw [div_pow, div_eq_div_iff (pow_ne_zero _ t1) t1]; linear_combination -c))
    rw [eq_div_iff t1] at hn
    have := inj ![1, -n] (by rw [ex]; simp [← hn])
    simpa using congrFun this 0
  rw [← iv, Matrix.trace_fin_two, map_add]
  refine mul_right_cancel₀ d ?_
  linear_combination -θ ![0, 1] ^ l * h0 + θ ![1, 0] ^ l * h1 - θ ![1, 0] * p1 + θ ![0, 1] * p0

variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {a b : K}
theorem aux [IsAlgClosed K] (hv : IsIntegralUnitDiscriminant v (cv a b)) : ∃ Q : Pt (cv a b), ¬ E1 v Q ∧ v (yc Q) = 1 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ 3 + C a * X ^ 2 + C b * X - C 1 : K[X]) (by
    rw [show (X ^ 3 + C a * X ^ 2 + C b * X - C 1 : K[X]).degree = 3 by compute_degree!]; decide)
  have h : (cv a b).toAffine.Nonsingular x 1 :=
    (equation_iff_nonsingular_of_Δ_ne_zero (fun c => by simpa [show (cv a b).Δ = 0 from c] using hv.Δ)).1 (by
      rw [equation_iff]; simp [cv] at hx ⊢; linear_combination -hx)
  refine ⟨.some x 1 h, fun c => ?_, v.map_one⟩
  have w1 := (wv hv c).2
  have := (wU hv (c.resolve_left (Point.some_ne_zero h))).2.val
  rw [show yc (.some x 1 h : Pt (cv a b)) = 1 from rfl, one_mul, map_pow] at this
  exact (pow_lt_one₀ zero_le w1 three_ne_zero).ne this
theorem top (f : K[X]) {M : ℕ} {L x : K} (hM : f.natDegree = M + 1) (hL : f.coeff (M + 1) = L) (L0 : L ≠ 0)
    (vL : v L < 1) (h : ∀ i, v (f.coeff (i + 1)) ≤ v L) (c1 : v (f.coeff 0) = 1) (e : f.eval x = 0) :
    1 < v x ∧ U v (-f.coeff 0 / (L * x ^ (M + 1))) := by
  rw [eval_eq_sum_range, hM, Finset.sum_range_succ', pow_zero, mul_one, add_eq_zero_iff_eq_neg] at e
  have x1 : 1 < v x := by
    by_contra! c
    refine c1.not_lt ?_
    rw [← v.map_neg, ← e]
    exact v.map_sum_lt one_ne_zero fun i _ => TotallyRealModularity.P.K.mr v ((h i).trans_lt vL) (pow_le1 c _)
  have x0 : x ≠ 0 := fun c => by simp [c] at x1
  refine ⟨x1, U.of ?_⟩
  rw [← e, Finset.sum_range_succ, hL, add_sub_cancel_right]
  refine v.map_sum_lt (v.ne_zero_iff.2 (mul_ne_zero L0 (pow_ne_zero _ x0))) fun i hi => ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_mul_left (h i) _).trans_lt (mul_lt_mul_of_pos_left
    (pow_lt_pow_right₀ x1 (by simpa using hi)) (v.pos_iff.2 L0))

theorem curve_map₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) : (cv a b).map f = cv (f a) (f b) := by
  simp [cv, WeierstrassCurve.map]
theorem cst {l : ℕ} {O : ValuationSubring Qb} {a b : Qb} (hl : l.Prime) (h5 : 5 ≤ l) (vl : O.valuation l < 1)
    (hv : IsIntegralUnitDiscriminant O.valuation (cv a b)) (hh : O.valuation (hs l (cv a b)) < 1) (i : ℕ) :
    O.valuation (((cv a b).preΨ' l).coeff (i + 1)) < 1 := by
  obtain ⟨a, rfl⟩ : ∃ x : O, x = a := ⟨⟨a, O.mem_of_valuation_le_one _ hv.a₂⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ x : O, x = b := ⟨⟨b, O.mem_of_valuation_le_one _ hv.a₄⟩, rfl⟩
  have e : cv (a : Qb) b = (cv a b).map O.subtype := (curve_map₂ O.subtype a b).symm
  have hΔ := hv.Δ
  have k : ∀ j, O.valuation (((cv (a : Qb) b).preΨ' l).coeff j) < 1 ↔
      ((cv (residue O a) (residue O b)).preΨ' l).coeff j = 0 := fun j => by
    rw [e, ← curve_map₂, map_preΨ', map_preΨ', coeff_map, coeff_map, residue_eq_zero_iff, O.valuation_lt_one_iff]; rfl
  rw [e, map_Δ] at hΔ
  obtain ⟨c, Z, c0, f, z | z⟩ := fac divisionPolynomialRootTorsion_proof l O (residue O a) (residue O b) hl h5 vl (by
    rw [← curve_map₂, map_Δ]; exact (T.unit_res O _).1 hΔ)
  · rw [k, f, Finset.card_eq_zero.1 z, Finset.prod_empty, mul_one, coeff_C_succ]
  · rw [hs, k, f, coeff_C_mul, Finset.prod_pow, ← z] at hh
    have m := ((monic_prod_X_sub_C (fun x => x) Z).pow l).coeff_natDegree
    rw [natDegree_pow, natDegree_finsetProd_X_sub_C_eq_card] at m
    rw [m, mul_one] at hh
    exact absurd hh c0
theorem par {l : ℕ} {O : ValuationSubring Qb} {a b ν π : Qb} (hl : l.Prime) (h5 : 5 ≤ l) (vl : O.valuation l < 1)
    (h : SupersingularReductionData l O a b ν) (hπ : π ^ (l ^ 2 - 1) = l)
    (hc : ∀ i, O.valuation (((cv a b).preΨ' l).coeff (i + 1)) ≤ O.valuation l) {T : Pt (cv a b)} (lT : l • T = 0)
    (T0 : T ≠ 0) : 1 < O.valuation (xc T) ∧ U O.valuation ((w T / (π * ν)) ^ (l ^ 2 - 1)) := by
  have ho := hl.odd_of_ne_two (by omega)
  have l0 : (l : Qb) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have ne := Nat.not_even_iff_odd.2 ho
  have hd := (cv a b).natDegree_preΨ' l0
  have hL := (cv a b).leadingCoeff_preΨ' l0
  rw [if_neg ne] at hd hL
  obtain ⟨M, hM⟩ : ∃ M, l ^ 2 - 1 = 2 * (M + 1) := by
    obtain ⟨k, hk⟩ := ho.pow (n := 2)
    have : 5 ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left h5 2
    exact ⟨k - 1, by omega⟩
  rw [hM, Nat.mul_div_cancel_left _ two_pos] at hd
  rw [leadingCoeff, hd] at hL
  obtain ⟨n1, n2⟩ := h.nu
  rw [← coeff_zero_eq_eval_zero, hM] at n2
  have u : U O.valuation (-(ν ^ (2 * (M + 1)) * ((cv a b).preΨ' l).coeff 0)) := by
    rwa [U, ← neg_add', Valuation.map_neg]
  have c1 : O.valuation (((cv a b).preΨ' l).coeff 0) = 1 := by simpa [n1] using u.val
  have e := K.root divisionPolynomialRootTorsion_proof (fun c => by simpa [c] using h.int.Δ) ho 0 T0 lT
  rw [taylor_zero, sub_zero] at e
  obtain ⟨x1, u2⟩ := top _ hd hL l0 vl hc c1 e
  refine ⟨x1, ?_⟩
  have x0 : xc T ≠ 0 := fun c => by simp [c] at x1
  have c0 : ((cv a b).preΨ' l).coeff 0 ≠ 0 := fun c => by simp [c] at c1
  have ν0 : ν ≠ 0 := fun c => by simp [c] at n1
  convert (((wU h.int x1).1.pow (M + 1)).mul u2).mul u.inv using 1
  rw [div_pow, mul_pow, hπ, hM, mul_pow, ← pow_mul]
  field_simp
theorem near {O : ValuationSubring Qb} {n : ℕ} (hn : 0 < n) {u : Qb} (h : U O.valuation (u ^ n)) :
    O.valuation u = 1 ∧ ∃ ξ : Qb, ξ ^ n = 1 ∧ O.valuation (u - ξ) < 1 := by
  have u1 := K.one_of_pow O.valuation hn.ne' h
  have r := MoretBaillyTheory.AbsoluteGaloisTransfer.rd O
  obtain ⟨ξ, a, b⟩ := T.lift_root O hn (rs O u) (by
    rw [← rpow r u1.le, ← r.one, req r (pow_le1 u1.le _) (map_one _).le]; exact h)
  refine ⟨u1, ξ, b, (req r u1.le (O.valuation_le_one ξ)).1 ?_⟩
  rw [← a, rs, dif_pos ξ.2]
end W
open N W
theorem ss : SupersingularTorsionUnramified := by
  intro l O a b ν π D β hl h5 vl h hπ hD un hβ g hg M hM
  have := Fact.mk hl
  have r := MoretBaillyTheory.AbsoluteGaloisTransfer.rd O
  have gd : Gd O.valuation (rs O) (cv a b) _ := ⟨r, h.int, rfl⟩
  have := chr r hl vl
  have hn : 0 < l ^ 2 - 1 := by have : 5 ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left h5 2; omega
  have hc : ∀ i, O.valuation (((cv a b).preΨ' l).coeff (i + 1)) ≤ O.valuation l := fun i =>
    un _ (fun g hg => by
      obtain ⟨-, g2, g4, -⟩ := hD g hg
      conv_rhs => rw [(K.galois_action_points_spec (W := cv a b) g rfl g2 g4).1, map_preΨ', coeff_map]
      rfl) (cst hl h5 vl h.int h.hs i)
  obtain ⟨gv, g2, g4, gν, gξ⟩ := hD g hg
  obtain ⟨-, -, ax, ay⟩ := K.galois_action_points_spec (W := cv a b) g rfl g2 g4
  have lb : ∀ m, l • β m = 0 := fun m => by rw [← map_nsmul, show l • m = 0 by ext; simp, map_zero]
  have π0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hπ
    exact hl.ne_zero (by exact_mod_cast hπ.symm)
  have ν0 : ν ≠ 0 := fun c => by simpa [c] using h.nu.1
  have q0 := mul_ne_zero π0 ν0
  have q1 : O.valuation (π * ν) < 1 := by
    rw [map_mul, h.nu.1, mul_one, ← pow_lt_one_iff_of_nonneg zero_le hn.ne', ← map_pow, hπ]; exact vl
  have w0 : w (0 : Pt (cv a b)) = 0 := by simp [w, show yc (0 : Pt (cv a b)) = 0 from rfl]
  have k : ∀ m, E1 O.valuation (β m) ∧ O.valuation (w (β m) / (π * ν)) ≤ 1 ∧
      O.valuation (g (w (β m) / (π * ν)) - w (β m) / (π * ν)) < 1 ∧
      (O.valuation (w (β m) / (π * ν)) < 1 → m = 0) := fun m => by
    by_cases c : β m = 0
    · rw [c, w0]
      exact ⟨.inl rfl, by simp, by simp, fun _ => hβ.1 (c.trans β.map_zero.symm)⟩
    obtain ⟨x1, u⟩ := par hl h5 vl h hπ hc (lb m) c
    obtain ⟨u1, ξ, x, y⟩ := near hn u
    refine ⟨.inr x1, u1.le, ?_, fun c => absurd u1 c.ne⟩
    have := O.valuation.map_sub_lt ((gv _).trans_lt y) y
    rwa [map_sub g, gξ ξ x, sub_sub_sub_cancel_right] at this
  obtain ⟨Q, hQ, hy⟩ := aux h.int
  have v2 : O.valuation 2 = 1 := by
    simpa using valuation_natCast_eq_one_of_not_dvd₄ r (a := 2) hl vl fun c => by have := Nat.le_of_dvd two_pos c; omega
  let θ : (Fin 2 → ZMod l) →+ ResidueField O := AddMonoidHom.mk' (fun m => rs O (w (β m) / (π * ν))) fun m n => by
    rw [← r.add _ _ (k m).2.1 (k n).2.1, req r (k _).2.1 (O.valuation.map_add_le (k m).2.1 (k n).2.1),
      ← add_div, ← sub_div, K.dv _ q0, map_add, ← sub_sub]
    exact valuation_parameter_add_sub_lt gd v2 hQ hy (k m).1 (k n).1 (O.valuation.ne_zero_iff.2 q0) q1 ((K.valuation_div_le_one_iff₂ _ q0).1 (k m).2.1)
      ((K.valuation_div_le_one_iff₂ _ q0).1 (k n).2.1)
  have ω1 : O.valuation (g π / π) ≤ 1 := (K.valuation_div_le_one_iff₂ _ π0).2 (gv π).le
  have e := lin θ (fun m c => (k m).2.2.2 ((r.ker _ (k m).2.1).1 c)) M (rs O (g π / π)) fun m => by
    have a1 := hM m
    rw [Matrix.one_mulVec, Matrix.one_mulVec] at a1
    have gπ : g π ≠ 0 := (map_ne_zero g).2 π0
    have a2 : w (β (M *ᵥ m)) / (π * ν) = g π / π * g (w (β m) / (π * ν)) := by
      rw [show β (M *ᵥ m) = act _ g (β m) from a1, w, w, ax, ay]
      simp only [map_div₀, map_mul, map_pow, gν]
      field_simp
    have a3 := (gv _).trans_le (k m).2.1
    change rs O _ = _ * rs O _
    rw [a2, r.mul _ _ ω1 a3, (req r a3 (k m).2.1).2 (k m).2.2.1]
  rwa [← residue_natCast₃ r, ← rpow r ω1, ← r.add _ _ ω1 (pow_le1 ω1 _), req r (valuation_natCast_le_one₆ _ _)
    (O.valuation.map_add_le ω1 (pow_le1 ω1 _))] at e
end TotallyRealModularity.P
