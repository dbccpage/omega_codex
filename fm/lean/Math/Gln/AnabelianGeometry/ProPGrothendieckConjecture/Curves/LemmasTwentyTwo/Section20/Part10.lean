import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.M
open AbsoluteGrothendieck.L0 (Qb)
theorem v2_sq {k : Type} [Field k] [IsAlgClosed k] {f : k[X]} {d : ℕ} (m : f.IsMonicOfDegree (d + 1)) (s : Squarefree f) : Squarefree (reflect (d + 2) f) ∧ ¬ IsUnit (reflect (d + 2) f) := by
  have c1 : (reflect (d + 2) f).coeff 1 = 1 := by rw [coeff_reflect, revAt_le (by omega)]; exact (congrArg f.coeff m.1).symm.trans m.2.coeff_natDegree
  refine ⟨fun q ⟨r, e⟩ => by_contra fun n => ?_, fun u => by simp [coeff_eq_zero_of_degree_lt ((degree_eq_zero_of_isUnit u).trans_lt zero_lt_one : _ < ((1 : ℕ) : WithBot ℕ))] at c1⟩
  obtain ⟨a, o⟩ := IsAlgClosed.exists_root q (mt isUnit_iff_degree_eq_zero.2 n)
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 o
  rw [mul_mul_mul_comm, mul_assoc] at e
  rcases eq_or_ne a 0 with rfl | a0
  · simp [e, mul_assoc, coeff_X_mul] at c1
  generalize q * q * r = r at e
  have r0 : r ≠ 0 := fun z => by simp [e, z] at c1
  have l : (reflect (d + 2) f).natDegree ≤ d + 2 := natDegree_reflect_le.trans (max_le le_rfl (m.1.trans_le (Nat.le_succ _)))
  rw [e, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero a)) r0, natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero a), natDegree_X_sub_C] at l
  have := congrArg (reflect (1 + 1 + d)) e
  rw [reflect_mul _ _ (natDegree_mul_le.trans (by simp)) (by omega), reflect_mul _ _ (natDegree_X_sub_C_le a) (natDegree_X_sub_C_le a), add_comm d, reflect_reflect] at this
  simpa [a0] using (s _ ⟨r.reflect d, this⟩).map (evalRingHom a⁻¹)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {n : ℕ} {f f' : (unitBallValuationSubring₂ p)[X]}
theorem v2_g (N : Subfield (Qb p)) (h : ∀ i, (f.coeff i).1 ∈ N) (x : F) : ∃ g : N[X], aeval x f = aeval x g :=
  ((lifts_iff_coeff_lifts (f := algebraMap N (Qb p)) (f.map (algebraMap _ _))).2 fun i => ⟨⟨_, h i⟩, (coeff_map (algebraMap (unitBallValuationSubring₂ p) (Qb p)) i).symm⟩).imp fun g e => by
    rw [← aeval_map_algebraMap (Qb p), ← e]; exact aeval_map_algebraMap _ _ _
variable {k κ : Type} [Field k] [Field κ] [Algebra k κ] [Algebra (unitBallValuationSubring₂ p) k] [Algebra (unitBallValuationSubring₂ p) κ] [IsScalarTower (unitBallValuationSubring₂ p) k κ] [CharP κ p]
  {v : AbsoluteValue F ℝ} {Γ : Subalgebra (unitBallValuationSubring₂ p) (F × κ)} {x w : F} {x' w' : κ} {D : Derivation (Qb p) F F} (S : cmC k v Γ x w f x' w') (p2 : p ≠ 2) (d1 : D x = 1)
include S p2 d1
theorem isSmoothWithCoordinate_adjoin_two : IsSmoothWithCoordinate v D (Qb p)⟮x, w⟯ x := by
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
    obtain ⟨N, ϖ, n1, n2, n3⟩ := cm_fin (A.biUnion c ∪ f.coeffs.image (↑))
    have cf : ∀ i, (f.coeff i).1 ∈ N := fun i => (eq_or_ne (f.coeff i) 0).elim (fun o => o ▸ N.zero_mem) fun o => n1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (coeff_mem_coeffs o)))
    replace n1 := (Finset.coe_subset.2 Finset.subset_union_left).trans n1
    refine ⟨N⟮x, w⟯.toSubfield, ϖ, (adjoin_le_iff (T := (Qb p)⟮x, w⟯.restrictScalars N)).2 (subset_adjoin _ _), fun a m => hc a N (.trans (Finset.subset_biUnion_of_mem c m) n1),
      N⟮x, w⟯.algebraMap_mem ⟨ϖ, n2⟩, fun a m => ?_⟩
    obtain ⟨c, c1, α, β, γ, c2, c3, c4, c5⟩ := exists_mul_aeval_eq_smul_aeval_add S N (fun c : N => c.2) (S.e.trans (v2_g N cf x).choose_spec) m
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
      have w2 : w' ^ 2 ∈ M := S.H'.e ▸ pM f cf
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
omit p2
variable (S' : cmC k v Γ x⁻¹ (w * x⁻¹ ^ (n + 2)) f' x'⁻¹ (w' * x'⁻¹ ^ (n + 2))) (eL : (Qb p)⟮x⁻¹, w * x⁻¹ ^ (n + 2)⟯ = (Qb p)⟮x, w⟯)
include S' eL
theorem exists_polynomial_reduction {ξ : F} (h : ReducesToRegularForm v D (Qb p)⟮x, w⟯ ξ) (l : v ξ ≤ 1) : ∃ P α : k[X], (ξ * w, aeval x' P + aeval x' (0 : k[X]) * w') ∈ Γ ∧ aeval x' P = x' ^ n * aeval x'⁻¹ α := by
  have x0 : x ≠ 0 := fun o => S.H.t (o ▸ isAlgebraic_zero)
  have x1 : x' ≠ 0 := fun o => S.H'.t (o ▸ isAlgebraic_zero)
  obtain ⟨η, o⟩ := S.ex (a := ξ * w) (by simpa [cm_w S] using l)
  obtain ⟨P, β, rfl⟩ := cm_reg S d1 h o
  obtain ⟨α', β', e⟩ := cm_reg S' (δ := -x ^ 2 • D) (by simp [D.leibniz_inv, d1, x0]) (ξ := -x ^ 2 * ξ) (η := -((aeval x' P + aeval x' β * w') * x'⁻¹ ^ n))
    (eL ▸ ⟨mul_mem (neg_mem (pow_mem (subset_adjoin _ _ (by simp)) _)) h.1, fun W s a b => by
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (by simpa using x0)]; exact h.2 W s a b⟩)
    (by
      rw [show -x ^ 2 * ξ * (w * x⁻¹ ^ (n + 2)) = -(ξ * w * x⁻¹ ^ n) by rw [pow_add]; field_simp]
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
  exact ⟨P, _, o, e1⟩
theorem v2_or (car : ∀ P Q c : k[X], c ≠ 0 → P.natDegree < n + 1 → 2 * P * c ^ p = 2 * derivative Q * f.map (algebraMap _ k) + Q * derivative (f.map (algebraMap _ k)) → P = 0) : G.HasNoExactRegularForm v D (Qb p)⟮x, w⟯ := fun G m l h => by
  obtain ⟨P, α, o, e1⟩ := exists_polynomial_reduction S d1 S' eL h ((cm_der S d1 m).2.trans l)
  obtain ⟨d, a1, a2⟩ := exists_mul_aeval_mem_hyperellipticRing S m l
  obtain ⟨a, b, a3⟩ := mul_mem a2 (pow_mem (aeval_mem_hyperellipticRing S.e d) (p - 1))
  rw [mul_assoc, mul_pow_sub_one hp.out.ne_zero] at a3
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
  obtain rfl := car P (b.map (algebraMap _ k)) (d.map (algebraMap _ k)) (fun z => (cm_one S.tocmS g1).2 a1 (by rw [z, map_zero])) (Nat.lt_succ_of_le (cm_inf S.H'.t e1)) (by
    rw [transcendental_iff_injective.1 S.H'.t e3]
    simp only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_ofNat])
  simpa [cm_w S] using (S.z o).1 (by simp)
end ProPGrothendieck.CurveTowers.V
