import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.M
open AbsoluteGrothendieck.L0 (Qb)
abbrev auxiliaryForm {A : Type} [CommRing A] (c : A) : A[X] := X ^ 3 + X ^ 2 + C c
abbrev auxiliaryPolynomial₃ {A : Type} [CommRing A] (c : A) : A[X] := X + X ^ 2 + C c * X ^ 4
theorem exists_monic_param_good_ordinary_reduction (m : ℕ) : ∃ Φ : ℤ[X], Φ.Monic ∧ Φ.natDegree ≠ 0 ∧ ∀ (k : Type) [Field k] (c : k), (2 : k) ≠ 0 → aeval c Φ = 0 → c ≠ 0 ∧ 4 + 27 * c ≠ 0 ∧ (auxiliaryForm c ^ m).coeff (2 * m) ≠ 0 := by
  let G : ℤ[X] := (4 + 27 * X) * (auxiliaryForm (X : ℤ[X]) ^ m).coeff (2 * m)
  have mo : (X ^ (G.natDegree + 1) + G).IsMonicOfDegree (G.natDegree + 1) := (isMonicOfDegree_X_pow ℤ _).add_right (by simp)
  refine ⟨_, mo.2, by rw [mo.1]; omega, fun k _ c two e => ?_⟩
  have h : aeval c ((auxiliaryForm (X : ℤ[X]) ^ m).coeff (2 * m)) = (auxiliaryForm c ^ m).coeff (2 * m) := by
    rw [show auxiliaryForm c = (auxiliaryForm (X : ℤ[X])).map (aeval c).toRingHom by simp, ← Polynomial.map_pow, coeff_map]; rfl
  simp only [G, map_add, map_mul, map_pow, aeval_X, map_ofNat, h] at e
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [show auxiliaryForm (0 : k) ^ m = X ^ (2 * m) * (X + 1) ^ m by rw [pow_mul, ← mul_pow]; congr 1; simp [auxiliaryForm]; ring, ← zero_add (2 * m), zero_add, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_eval_zero] at e
    exact pow_ne_zero 2 two (by simp at e; rw [← e]; norm_num)
  exact ⟨c0, fun o => c0 (by simpa [o] using e), fun o => c0 (by simpa [o] using e)⟩
section
variable {k : Type} [Field k]
theorem omf_omg_separable_not_isUnit [IsAlgClosed k] {c : k} (c0 : c ≠ 0) (c1 : 4 + 27 * c ≠ 0) : ((auxiliaryForm c).Separable ∧ ¬ IsUnit (auxiliaryForm c)) ∧ (auxiliaryPolynomial₃ c).Separable ∧ ¬ IsUnit (auxiliaryPolynomial₃ c) := by
  refine ⟨⟨(isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun a => by_contra fun o => ?_, fun o => ?_⟩,
    (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun a => by_contra fun o => ?_, fun o => (o.map (evalRingHom 0)).ne_zero (by simp)⟩
  · have ⟨o1, o2⟩ : a ^ 3 + a ^ 2 + c = 0 ∧ (2 + 1) * a ^ 2 + (1 + 1) * a = 0 := by simpa [derivative_X_pow] using o
    exact mul_ne_zero c0 c1 (by linear_combination (4 + 27 * c - 27 * (a ^ 3 + a ^ 2)) * o1 + (9 * a ^ 4 + 12 * a ^ 3 + a ^ 2 - 2 * a) * o2)
  · simpa [coeff_C, coeff_X_pow] using congrArg (coeff · 3) (eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit o))
  · have ⟨o1, o2⟩ : a + a ^ 2 + c * a ^ 4 = 0 ∧ 1 + (1 + 1) * a + c * ((3 + 1) * a ^ 3) = 0 := by simpa [derivative_X_pow] using o
    have a0 : a ≠ 0 := fun e => by simp [e] at o2
    have o3 : 1 + a + c * a ^ 3 = 0 := mul_left_cancel₀ a0 (by linear_combination o1)
    have o4 : 2 * a + 3 = 0 := by linear_combination 4 * o3 - o2
    exact c1 (by linear_combination -8 * o3 + (4 + c * (4 * a ^ 2 - 6 * a + 9)) * o4)
theorem eq_zero_of_coeff_pow_ne_zero_of_derivative_eq {p m : ℕ} [hp : Fact p.Prime] [CharP k p] (hm : p = 2 * m + 1) {f P Q γ : k[X]} (hf : (f ^ m).coeff (2 * m) ≠ 0) (g : γ ≠ 0) (d : P.natDegree ≤ 0)
    (e : 2 * P * γ ^ p = 2 * derivative Q * f + Q * derivative f) : P = 0 := by
  have c0 : ((p : ℕ) : k[X]) = 0 := CharP.cast_eq_zero _ _
  have two : (2 : k[X]) ≠ 0 := fun o => by have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff k[X] p 2).1 o); omega
  have e1 : derivative (Q * f ^ (m + 1)) = γ ^ p * (P * f ^ m) := mul_left_cancel₀ two (by
    have c1 := c0
    rw [hm] at c1
    push_cast at c1
    rw [derivative_mul, derivative_pow_succ, map_add, map_natCast, map_one]
    linear_combination -f ^ m * e + Q * f ^ m * derivative f * c1)
  have e2 : ∀ (i : ℕ) (R : k[X]), derivative^[i] (γ ^ p * R) = γ ^ p * derivative^[i] R := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => intro R; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_mul, derivative_pow, map_natCast, c0, ← ih]; simp
  have e3 : derivative^[2 * m] (P * f ^ m) = 0 := (mul_eq_zero.1 (by
    rw [← e2, ← e1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hm, iterate_derivative_eq_factorial_smul_sum, nsmul_eq_mul,
      (CharP.cast_eq_zero_iff k[X] p _).2 (Nat.dvd_factorial hp.out.pos le_rfl), zero_mul])).resolve_left (pow_ne_zero p g)
  by_contra P0
  rw [eq_C_of_natDegree_le_zero d, iterate_derivative_C_mul, ← eq_C_of_natDegree_le_zero d] at e3
  have := congrArg (coeff · 0) ((mul_eq_zero.1 e3).resolve_left P0)
  simp only [coeff_iterate_derivative, zero_add, Nat.descFactorial_self, coeff_zero, nsmul_eq_mul] at this
  have := (mul_eq_zero.1 this).resolve_right hf
  rw [CharP.cast_eq_zero_iff k p, hp.out.dvd_factorial] at this
  omega
theorem mem_valuationSubring_of_mem_over_branch_point {E : Type} [Field E] [Algebra k E] {t u : E} {g : k[X]} (H : cmH t u g) (g0 : g.coeff 0 = 0) {V V' : ValuationSubring E} (a : ∀ c, algebraMap k E c ∈ V) (a' : ∀ c, algebraMap k E c ∈ V')
    (b : V.valuation t < 1) (b' : V'.valuation t < 1) {z : E} (m : z ∈ k⟮t, u⟯) (o : z ∈ V) : z ∈ V' := by
  have key : ∀ V : ValuationSubring E, (∀ c, algebraMap k E c ∈ V) → V.valuation t < 1 → ∀ α β : k[X], V.valuation (aeval t α + aeval t β * u) = 1 ↔ α.coeff 0 ≠ 0 := fun V a b α β => by
    have i := fun q => (V.valuation_le_one_iff _).2 ((cm_loc H V a ((V.valuation_le_one_iff _).1 b.le)).2.1 _ (aeval_mem_hyperellipticRing H.e q))
    have j : ∀ q : k[X], V.valuation (aeval t q - algebraMap k E (q.coeff 0)) < 1 := fun q => by
      rw [← aeval_C t, ← map_sub, ← eq_sub_of_add_eq (X_mul_divX_add q), map_mul, map_mul, aeval_X]
      exact mul_lt_one_of_lt_of_le b (i _)
    have l : V.valuation u < 1 := lt_of_pow_lt_pow_left' 2 (by simpa [g0, ← H.e] using j g)
    have n : V.valuation (aeval t α + aeval t β * u - algebraMap k E (α.coeff 0)) < 1 := by
      rw [add_sub_right_comm]
      exact V.valuation.map_add_lt (j α) (by rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le l (i _))
    refine ⟨fun e z => by simp [z, e] at n, fun z => ?_⟩
    have c : V.valuation (algebraMap k E (α.coeff 0)) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 (a _)) (by
      have := (V.valuation_le_one_iff _).2 (a (α.coeff 0)⁻¹)
      rwa [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [pos_iff_ne_zero] using z)] at this)
    exact (V.valuation.map_eq_of_sub_lt (c ▸ n)).trans c
  obtain ⟨_, ⟨α, β, rfl⟩, d1, d2⟩ := (cm_loc H V a ((V.valuation_le_one_iff _).1 b.le)).1 z m o
  have := (V'.valuation_le_one_iff _).2 ((cm_loc H V' a' ((V'.valuation_le_one_iff _).1 b'.le)).2.1 _ d2)
  rwa [map_mul, (key V' a' b' α β).2 ((key V a b α β).1 d1), mul_one, V'.valuation_le_one_iff] at this
end
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F]
section
variable {k κ : Type} [Field k] [Field κ] [Algebra k κ] [Algebra (unitBallValuationSubring₂ p) k] [Algebra (unitBallValuationSubring₂ p) κ] [IsScalarTower (unitBallValuationSubring₂ p) k κ] [CharP κ p]
  {v : AbsoluteValue F ℝ} {Γ : Subalgebra (unitBallValuationSubring₂ p) (F × κ)} {x w : F} {x' w' : κ} {D : Derivation (Qb p) F F}
theorem smooth_adjoin_of_ordinary_model {μ : unitBallValuationSubring₂ p} (S : cmC k v Γ x w (auxiliaryForm μ) x' w') (p2 : p ≠ 2) (d1 : D x = 1) : ProPGrothendieck.CurveTowers.F.IsSmoothWithCoordinate v D (Qb p)⟮x, w⟯ x := by
  classical
  have xL : x ∈ (Qb p)⟮x, w⟯ := subset_adjoin _ _ (by simp)
  have pw : ∀ a b (q : ℕ), q ≠ 0 → v a ≤ 1 → v (a - b ^ q) < 1 → v b ≤ 1 := fun a b q q0 l m => (pow_le_one_iff_of_nonneg (v.nonneg _) q0).1 (by
    simpa using (s0_sub S.hv a (a - b ^ q)).trans (max_le l m.le))
  refine ⟨⟨xL, S.le S.hy, fun b m => not_lt.1 fun l => ?_⟩, fun A => ?_, fun a l h => ?_, by simp [d1], fun a m => by simpa [d1] using cm_der S d1 m⟩
  · have b1 := pw _ _ _ hp.out.ne_zero (S.le S.hy) l
    obtain ⟨b', o⟩ := S.ex b1
    obtain ⟨c', o'⟩ := S.ex ((cm_der S d1 m).2.trans b1)
    have := (cm_der S d1 (sub_mem xL (pow_mem m p))).2.trans_lt l
    rw [map_sub, d1, D.leibniz_pow, nsmul_eq_mul] at this
    exact one_ne_zero ((cm_eq S.tocmS cm_1 (prime_mul_zero_mem_reductionGraph (cm_mul (pow_mem_reductionGraph o (p - 1)) o'))).2 this)
  · choose c hc using fun a : (Qb p)⟮x, w⟯ => exists_finset_mem_adjoin_subfield₂ a.2
    obtain ⟨N, ϖ, n1, n2, n3⟩ := cm_fin (insert μ.1 (A.biUnion c))
    have n0 : μ.1 ∈ N := n1 (by simp)
    replace n1 := (Finset.coe_subset.2 (Finset.subset_insert _ _)).trans n1
    refine ⟨N⟮x, w⟯.toSubfield, ϖ, (adjoin_le_iff (T := (Qb p)⟮x, w⟯.restrictScalars N)).2 (subset_adjoin _ _), fun a m => hc a N (.trans (Finset.subset_biUnion_of_mem c m) n1),
      N⟮x, w⟯.algebraMap_mem ⟨ϖ, n2⟩, fun a m => ?_⟩
    obtain ⟨c, c1, α, β, γ, c2, c3, c4, c5⟩ := exists_mul_aeval_eq_smul_aeval_add S N (fun c : N => c.2) (g := auxiliaryForm (⟨_, n0⟩ : N)) (S.e.trans (by simp only [map_add, map_pow, aeval_X, aeval_C]; rfl)) m
    refine ⟨fun o => c4 ▸ (n3 c c1).1 fun z => o (by simpa [z] using c4), fun l => ?_⟩
    let N' : Subfield κ :=
      { (Γ.toSubring ⊓ N⟮x, w⟯.toSubring.comap (.fst _ _)).map (.snd _ _) with
        inv_mem' := by
          rintro _ ⟨⟨a, b⟩, h, rfl⟩
          by_cases o : b = 0
          · exact ⟨0, ⟨Γ.zero_mem, N⟮x, w⟯.zero_mem⟩, by simp [o]⟩
          · exact ⟨_, ⟨cm_inv S.tocmS h.1 o, inv_mem (show a ∈ N⟮x, w⟯ from h.2)⟩, rfl⟩ }
    have nm : ∀ {a b}, (a, b) ∈ Γ → a ∈ N⟮x, w⟯ → b ∈ N' := fun h m => ⟨_, ⟨h, m⟩, rfl⟩
    obtain ⟨M, m1, m2, m3⟩ := cm_exp (p := p) N' (nm S.hy (subset_adjoin _ _ (by simp)))
    have cM : ∀ c : unitBallValuationSubring₂ p, c.1 ∈ N → algebraMap _ κ c ∈ M := fun c h => by
      obtain ⟨i, j, lt, e⟩ := (n3 _ h).2 c.2
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt lt
      have g : (algebraMap _ F c.1, algebraMap _ κ c) ∈ Γ := Γ.algebraMap_mem c
      rw [← S.hc, map_sub, map_pow, map_pow] at e
      have := (cm_eq S.tocmS (pow_mem_reductionGraph g _) (pow_mem_reductionGraph g _)).2 e
      have := m2 _ (pow_mem (nm g (N⟮x, w⟯.algebraMap_mem ⟨_, h⟩)) (p ^ l))
      rwa [show (algebraMap _ κ c ^ p ^ l) ^ p = algebraMap _ κ c from (iterateFrobenius κ p i).injective (by
        simp only [iterateFrobenius_def, ← pow_mul, ← pow_succ, ← pow_add]; rw [add_comm, ← add_assoc]; exact Eq.symm ‹_›)] at this
    have pM : ∀ g : (unitBallValuationSubring₂ p)[X], (∀ i, (g.coeff i).1 ∈ N) → aeval x' (g.map (algebraMap _ k)) ∈ M := fun g h => by
      rw [aeval_map_algebraMap, aeval_eq_sum_range]
      exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (cM _ (h i)) (pow_mem m1 _)
    have wM : w' ∈ M := by
      obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two p2
      have w2 : w' ^ 2 ∈ M := by
        rw [S.H'.e, aeval_map_algebraMap]
        simpa using add_mem (add_mem (pow_mem m1 3) (pow_mem m1 2)) (cM μ n0)
      have := mul_mem (inv_mem (pow_mem w2 m)) (m2 _ (nm S.hw (subset_adjoin _ _ (by simp))))
      rwa [show w' ^ p = (w' ^ 2) ^ m * w' by rw [← pow_mul, ← pow_succ, ← hm], inv_mul_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ ((cm_one S.tocmS S.hw).2 (cm_w S))))] at this
    obtain ⟨a', o⟩ := S.ex l
    have g := cm_ev k S.hy γ
    let c' : unitBallValuationSubring₂ p := ⟨c, mem_unitBallValuationSubring_iff.2 (c4 ▸ l)⟩
    obtain ⟨b, rfl⟩ := m3 a' (by
      rw [eq_div_of_mul_eq ((cm_one S.tocmS g).2 c3) ((cm_eq S.tocmS (cm_mul o g) (cm_mul (cm_c c') (aeval_add_aeval_mul_mem_reductionGraph S α β))).2 (by simp [c5, c', Algebra.smul_def]))]
      exact div_mem (mul_mem (cM c' c1) (add_mem (pM _ fun i => (c2 i).1) (mul_mem (pM _ fun i => (c2 i).2.1) wM))) (pM _ fun i => (c2 i).2.2))
    choose z z1 z2 using fun i => (b i).2
    refine ⟨fun i => ⟨(z i).1, (z1 i).2⟩, (cm_eq S.tocmS o ?_).1 rfl⟩
    convert sum_mem (t := Finset.univ) fun (i : Fin p) _ => mul_mem (pow_mem S.hy i.1) (pow_mem (show z i ∈ Γ from (z1 i).1) p) using 1
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum, ← z2])
  · obtain ⟨a', o⟩ := S.ex l
    obtain ⟨c, e⟩ := cm_perf S.H' p2 (a := a') fun j => by
      obtain ⟨b, m, e⟩ := h j
      obtain ⟨b', o'⟩ := S.ex (pw _ _ _ (pow_ne_zero _ hp.out.ne_zero) l e)
      exact ⟨b', reduction_mem_adjoin_pair S m o', (cm_eq S.tocmS o (pow_mem_reductionGraph o' _)).2 e⟩
    obtain ⟨c, rfl⟩ := S.rs c
    exact ⟨c, (cm_eq S.tocmS o (cm_c c)).1 (e.trans (IsScalarTower.algebraMap_apply _ _ _ c).symm)⟩
theorem Or_adjoin_pair_of_two_charts {n : ℕ} {f f' : (unitBallValuationSubring₂ p)[X]} (S : cmC k v Γ x w f x' w') (d1 : D x = 1)
    (car : ∀ {P Q γ : k[X]}, γ ≠ 0 → P.natDegree ≤ n → 2 * P * γ ^ p = 2 * derivative Q * f.map (algebraMap _ k) + Q * derivative (f.map (algebraMap _ k)) → P = 0)
    (S' : cmC k v Γ x⁻¹ (w * x⁻¹ ^ (n + 2)) f' x'⁻¹ (w' * x'⁻¹ ^ (n + 2))) (eL : (Qb p)⟮x⁻¹, w * x⁻¹ ^ (n + 2)⟯ = (Qb p)⟮x, w⟯) : G.HasNoExactRegularForm v D (Qb p)⟮x, w⟯ := fun G m l h => by
  have x0 : x ≠ 0 := fun o => S.H.t (o ▸ isAlgebraic_zero)
  have x1 : x' ≠ 0 := fun o => S.H'.t (o ▸ isAlgebraic_zero)
  obtain ⟨η, o⟩ := S.ex (a := D G * w) (by simpa [cm_w S] using (cm_der S d1 m).2.trans l)
  obtain ⟨P, β, rfl⟩ := cm_reg S d1 h o
  obtain ⟨α', β', e⟩ := cm_reg S' (δ := -x ^ 2 • D) (by simp [D.leibniz_inv, d1, x0]) (ξ := -x ^ 2 * D G) (η := -((aeval x' P + aeval x' β * w') * x'⁻¹ ^ n))
    (eL ▸ ⟨mul_mem (neg_mem (pow_mem (subset_adjoin _ _ (by simp)) _)) h.1, fun W s a b => by
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (by simpa using x0)]; exact h.2 W s a b⟩)
    (by
      rw [show -x ^ 2 * D G * (w * x⁻¹ ^ (n + 2)) = -(D G * w * x⁻¹ ^ n) by rw [pow_add]; field_simp]
      exact neg_mem (mul_mem o (pow_mem S'.hy n)))
  have xm := mem_adjoin_simple_self k x'
  have tm : ∀ g : k[X], aeval x'⁻¹ g ∈ k⟮x'⟯ := fun g => adjoin_simple_le_iff.2 (inv_mem xm) (aeval_mem_adjoin_simple₂ g)
  have t1 : x'⁻¹ ^ n * x' ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ x1, one_pow]
  obtain ⟨e1, e2⟩ := eq_and_eq_of_add_mul_eq_add_mul S.H' (aeval_mem_adjoin_simple₂ P) (aeval_mem_adjoin_simple₂ β) (mul_mem (pow_mem xm n) (tm (-α'))) (tm (-β' * X * X)) (by
    simp only [map_mul, map_neg, aeval_X]
    linear_combination -x' ^ n * e - (aeval x' P + aeval x' β * w' + aeval x'⁻¹ β' * w' * x'⁻¹ ^ 2) * t1)
  obtain rfl : β = 0 := by_contra fun b => by
    have := cm_inf S.H'.t (α := β * X) (β := -β' * X) (n := 0) (by rw [map_mul, e2, map_mul _ _ X]; simp [x1])
    rw [natDegree_mul_X b] at this
    omega
  obtain ⟨d, a1, a2⟩ := exists_mul_aeval_mem_hyperellipticRing S m l
  obtain ⟨a, b, a3⟩ := mul_mem a2 (pow_mem (aeval_mem_hyperellipticRing S.e d) (p - 1))
  rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.out.pos] at a3
  replace a3 := congrArg D a3
  simp only [map_add, D.leibniz, D.leibniz_pow, cm_dp d1, smul_eq_mul, nsmul_eq_mul] at a3
  obtain ⟨G', g⟩ := S.ex l
  have g1 := cm_ev k S.hy d
  have := (cm_eq S.tocmS (cm_mul cm_2 (cm_add (cm_mul o (pow_mem_reductionGraph g1 p)) (prime_mul_zero_mem_reductionGraph (cm_mul (cm_mul (cm_mul S.hw g) (pow_mem_reductionGraph g1 (p - 1))) (cm_ev k S.hy (derivative d))))))
    (aeval_add_aeval_mul_mem_reductionGraph S (2 * derivative b * f + b * derivative f) (2 * derivative a))).2 (by
      convert show v 0 < 1 by simp
      simp only [map_add, map_mul, ← S.e, ← two_mul_mul_deriv_eq_aeval_derivative S d1, map_ofNat]
      linear_combination 2 * w * a3)
  have e3 := (eq_and_eq_of_add_mul_eq_add_mul S.H' (aeval_mem_adjoin_simple₂ (2 * P * d.map (algebraMap _ k) ^ p)) (zero_mem _) (aeval_mem_adjoin_simple₂ _) (aeval_mem_adjoin_simple₂ _) (Eq.trans (by simp [map_ofNat, mul_assoc]) this)).1
  obtain rfl := car (γ := d.map (algebraMap _ k)) (Q := b.map (algebraMap _ k)) (fun z => (cm_one S.tocmS g1).2 a1 (by rw [z, map_zero])) (cm_inf S.H'.t e1) (by
    rw [transcendental_iff_injective.1 S.H'.t e3]
    simp only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_ofNat])
  simpa [cm_w S] using (S.z o).1 (by simp)
end
theorem exists_Or_adjoin_pair_unique_place_at_pole {m : ℕ} (hm : p = 2 * m + 1) {μ : unitBallValuationSubring₂ p} (hμ : ∀ (k : Type) [Field k] [Algebra (unitBallValuationSubring₂ p) k] c, c = algebraMap _ k μ → (2 : k) ≠ 0 → c ≠ 0 ∧ 4 + 27 * c ≠ 0 ∧ (auxiliaryForm c ^ m).coeff (2 * m) ≠ 0)
    {x w : F} (t : Transcendental (Qb p) x) (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) (e : w ^ 2 = aeval x (auxiliaryForm μ)) :
    ∃ (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F), IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) ∧ D x = 1 ∧ Gd v D (Qb p)⟮x, w⟯ x ∧ G.HasNoExactRegularForm v D (Qb p)⟮x, w⟯ ∧
      ∀ V V', IsPlaceTrivialOnConstants (Qb p) V → IsPlaceTrivialOnConstants (Qb p) V' → x ∉ V → x ∉ V' → ∀ z ∈ (Qb p)⟮x, w⟯, z ∈ V → z ∈ V' := by
  have p2 : p ≠ 2 := by omega
  obtain ⟨v, hv, hc, v1, v2⟩ := cm_abs t al
  obtain ⟨D, d1⟩ := PadicSimpsonCocycles.exists_derivation_apply_eq_one₂ t al
  obtain ⟨k, κ, _, _, _, _, _, _, _, _, _, Γ, S⟩ := cm_res hv hc
  obtain ⟨x', hx⟩ := S.ex v1.le
  have x0 : x ≠ 0 := fun o => t (o ▸ isAlgebraic_zero)
  have t' : Transcendental k x' := transcendental_iff.2 ((map_surjective _ S.rs).forall.2 fun g o => Polynomial.ext fun i => (algebraMap k κ).injective (by
    have := v2 (g.map (algebraMap _ _)) (by rw [aeval_map_algebraMap]; exact (S.z (cm_ev k hx g)).1 o) i
    rw [coeff_map, ← hc] at this
    rw [coeff_map, ← IsScalarTower.algebraMap_apply, coeff_zero, map_zero]
    exact (S.z (cm_c (g.coeff i))).2 this))
  have two : (2 : k) ≠ 0 := fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff k p 2).1 o))
  have r1 := hμ (Qb p) _ rfl two_ne_zero
  have r2 := hμ k _ rfl two
  have s1 := omf_omg_separable_not_isUnit r1.1 r1.2.1
  have s2 := omf_omg_separable_not_isUnit r2.1 r2.2.1
  have mk : ∀ {y w y' w'} {f : (unitBallValuationSubring₂ p)[X]} {g : (Qb p)[X]} {g' : k[X]}, (y, y') ∈ Γ → (w, w') ∈ Γ → w ^ 2 = aeval y f → Transcendental (Qb p) y → Transcendental k y' → g = f.map (algebraMap _ _) → g' = f.map (algebraMap _ _) →
      g.Separable ∧ ¬ IsUnit g → g'.Separable ∧ ¬ IsUnit g' → cmC k v Γ y w f y' w' := by
    rintro y w y' w' f _ _ a b c d d' rfl rfl g g'
    exact ⟨S, a, b, c, ⟨d, by rwa [aeval_map_algebraMap], g.1.squarefree, g.2, two_ne_zero⟩, d', (cm_eq S (pow_mem_reductionGraph b 2) (cm_ev k a f)).2 (by simp [← c]), g'.1.squarefree, g'.2, two⟩
  obtain ⟨w', hw⟩ := S.ex (a := w) ((pow_le_one_iff_of_nonneg (v.nonneg _) two_ne_zero).1 (by rw [← map_pow, e]; exact S.le (cm_ev k hx _)))
  have hi := cm_inv S hx ((cm_one S hx).2 v1)
  have c1 := mk hx hw e t t' (by simp) (by simp) s1.1 s2.1
  have c2 := mk (f := auxiliaryPolynomial₃ μ) hi (show (w * x⁻¹ ^ (0 + 2), w' * x'⁻¹ ^ (0 + 2)) ∈ Γ from mul_mem hw (pow_mem hi _)) (by
      simp only [mul_pow, e, map_add, map_mul, map_pow, aeval_X, aeval_C, zero_add]
      field_simp)
    (fun o => t (IsAlgebraic.inv_iff.1 o)) (fun o => t' (IsAlgebraic.inv_iff.1 o)) (by simp) (by simp) s1.2 s2.2
  have eL : (Qb p)⟮x⁻¹, w * x⁻¹ ^ (0 + 2)⟯ = (Qb p)⟮x, w⟯ := by
    have a : ∀ a b : F, a ∈ (Qb p)⟮a, b⟯ ∧ b ∈ (Qb p)⟮a, b⟯ := fun a b => ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    refine le_antisymm (adjoin_le_iff.2 (Set.pair_subset (inv_mem (a _ _).1) (mul_mem (a _ _).2 (pow_mem (inv_mem (a _ _).1) _)))) (adjoin_le_iff.2 (Set.pair_subset (inv_mem_iff.1 (a _ _).1) ?_))
    have := mul_mem (a x⁻¹ (w * x⁻¹ ^ (0 + 2))).2 (inv_mem (pow_mem (a _ _).1 (0 + 2)))
    rwa [mul_inv_cancel_right₀ (by simp [x0])] at this
  refine ⟨v, D, hv, hc, d1, ⟨smooth_adjoin_of_ordinary_model c1 p2 d1, ?_, fun W h a a1 a2 => ?_⟩, Or_adjoin_pair_of_two_charts c1 d1 (eq_zero_of_coeff_pow_ne_zero_of_derivative_eq hm (by simpa using r2.2.2)) c2 eL,
    fun V V' a a' b b' z m => mem_valuationSubring_of_mem_over_branch_point c2.H (by simp) (fun _ => a.2 _ (isAlgebraic_algebraMap _)) (fun _ => a'.2 _ (isAlgebraic_algebraMap _))
      (V.inv_mem_nonunits_iff.2 (.inr b)) (V'.inv_mem_nonunits_iff.2 (.inr b')) (eL ▸ m)⟩
  · rintro _ (rfl | rfl) a
    exacts [cm_sat c1, eL ▸ cm_sat c2]
  rcases W.mem_or_inv_mem x with m | m
  · exact (cm_lc c1 h m a1 a2).imp fun b o => ⟨⟨_, m, .inl rfl, o.1⟩, o.2⟩
  · exact (cm_lc c2 h m (eL ▸ a1) a2).imp fun b o => ⟨⟨_, m, .inr rfl, eL ▸ o.1⟩, o.2⟩
end ProPGrothendieck.CurveTowers.A
