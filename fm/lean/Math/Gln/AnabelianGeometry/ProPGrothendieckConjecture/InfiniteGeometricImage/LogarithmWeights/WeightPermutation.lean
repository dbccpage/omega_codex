import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Derivations

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix Finset
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {α β κ : k} {r s t : ℕ} {μ μ' : Fin r → k} {ν : Fin s → k} {ω : Fin t → k}
variable (β μ ν) in
def IntertwinerDefect (n : Matrix (Fin s) (Fin s) (PolynomialPowerSeries Ω)) (n' : Matrix (Fin r) (Fin r) (PolynomialPowerSeries Ω)) (u : Matrix (Fin r) (Fin s) (PolynomialPowerSeries Ω)) : Matrix (Fin r) (Fin s) (PolynomialPowerSeries Ω) :=
  (of fun a b => X * (WeightedDerivative (algebraMap k Ω β) (u a b) + algebraMap k Ω (μ a - ν b) • u a b)) - (n' * u - u * n)
theorem iw_iff_isUnit_and_re_eq_zero {n n' u : Matrix (Fin r) (Fin r) (PolynomialPowerSeries Ω)} : IntertwinesResidues β μ μ' n n' u ↔ IsUnit u ∧ IntertwinerDefect β μ' μ n n' u = 0 := by rw [IntertwinesResidues, IntertwinerDefect, sub_eq_zero, ← ext_iff]; rfl
theorem intertwinerDefect_mul (n n' n'') (u : Matrix (Fin r) (Fin s) (PolynomialPowerSeries Ω)) (v : Matrix (Fin s) (Fin t) (PolynomialPowerSeries Ω)) : IntertwinerDefect β μ ω n n'' (u * v) = IntertwinerDefect β μ ν n' n'' u * v + u * IntertwinerDefect β ν ω n n' v := by
  have s (f : Fin s → PolynomialPowerSeries Ω) : WeightedDerivative (algebraMap k Ω β) (∑ a, f a) = ∑ a, WeightedDerivative (algebraMap k Ω β) (f a) := by ext1; simp [WeightedDerivative, smul_sum, sum_add_distrib]
  simp only [IntertwinerDefect, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [sub_add_sub_comm, sub_add_sub_cancel]
  congr 1
  refine ext fun a b => ?_
  simp only [of_apply, mul_apply, Matrix.add_apply, s, smul_sum, mul_sum, ← sum_add_distrib, weightedDerivative_leibniz]
  exact sum_congr rfl fun _ _ => by simp only [Algebra.smul_def, map_sub]; ring
variable (j : k⟦X⟧ →ₐ[k] Ω)
theorem map_C_C_mul (c : k⟦X⟧) (f) : mp j.toRingHom (C (Polynomial.C c) * f) = j c • mp j.toRingHom f := by rw [map_mul, Algebra.smul_def]; congr 1; simp [mp, PowerSeries.algebraMap_apply]
theorem re_eq_zero_of_mr {B A p} (h : IntertwinesOperatorPairs α β μ ν B A p) : IntertwinerDefect β μ ν (j (C α * X) • A.map (mp j.toRingHom)) (j (C α * X) • B.map (mp j.toRingHom)) (p.map (mp j.toRingHom)) = 0 := by
  rw [IntertwinerDefect, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul, h.2, Matrix.map_add _ (map_add _), smul_add, sub_add_cancel_left, sub_neg_eq_add]
  refine ext fun a b => ?_
  have c (x : k) : j (C x) = algebraMap k Ω x := j.commutes x
  have e := congrArg (fun f => mp j.toRingHom (X * f)) (congrFun₂ h.1 a b)
  have d : mp j.toRingHom (WeightedDerivative (C β) (p a b)) = WeightedDerivative (algebraMap k Ω β) (mp j.toRingHom (p a b)) := by ext1; simp [mp, WeightedDerivative, c]
  have x : mp j.toRingHom X = X := map_X _
  have m : mp j.toRingHom ((μ a - ν b - 0) • p a b) = algebraMap k Ω (μ a - ν b) • mp j.toRingHom (p a b) := by rw [← c, ← map_C_C_mul, sub_zero, Algebra.smul_def, PowerSeries.algebraMap_apply, Polynomial.algebraMap_apply, PowerSeries.algebraMap_apply]; rfl
  rw [Tm_apply₂, a0_eq_D0, D0, map_mul, map_add, map_add, map_C_C_mul, d, m, x, Matrix.zero_apply, mul_zero, map_zero] at e
  simp only [Matrix.add_apply, of_apply, Matrix.smul_apply, map_apply, aw_eq_X_mul_dw, map_mul (mp _), x, Matrix.zero_apply, Algebra.smul_def] at e ⊢
  linear_combination e
def IsSmallPolynomialAtEachOrder (f : PolynomialPowerSeries k⟦X⟧) : Prop := HasOrderAtLeast 1 f ∧ ∀ e, ∃ M, ∀ i ≥ M, ∀ n, cf i n e f = 0
theorem mp_eq_of_X_eq_of_pw {j' : k⟦X⟧ →ₐ[k] Ω} (h : j' X = j X) {f} (w : IsSmallPolynomialAtEachOrder f) : mp j'.toRingHom f = mp j.toRingHom f := by
  ext e n
  obtain ⟨M, m⟩ := w.2 e
  have : (coeff e f).coeff n = Polynomial.aeval X (trunc M ((coeff e f).coeff n)) := by
    rw [Polynomial.aeval_def, show algebraMap k k⟦X⟧ = C from rfl, Polynomial.eval₂_C_X_eq_coe]
    ext i
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with o
    exacts [rfl, m i (not_lt.1 o) n]
  simp only [mp, coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  rw [this]
  exact (Polynomial.aeval_algHom_apply j' ..).symm.trans (h ▸ Polynomial.aeval_algHom_apply j ..)
theorem exists_cf_mp_coe_eq_zero (z : PolynomialPowerSeries (Polynomial k)) (e) : ∃ M, ∀ i ≥ M, ∀ n, cf i n e (mp Polynomial.coeToPowerSeries.ringHom z) = 0 := by
  refine ⟨((coeff e z).support.sup fun n => ((coeff e z).coeff n).natDegree) + 1, fun i l n => ?_⟩
  suffices ((coeff e z).coeff n).coeff i = 0 by simpa [cf, mp]
  by_cases o : n ∈ (coeff e z).support
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_sup (f := fun n => ((coeff e z).coeff n).natDegree) o) l)
  · simp [Polynomial.notMem_support_iff.1 o]
theorem exists_smul_add_derivative_eq [CharZero k] (γ : k) (z : Polynomial k) : ∃ y : Polynomial k, γ • y + y.derivative = z ∧ (z = 0 → y = 0) := by
  by_cases o : z = 0
  · exact ⟨0, by simp [o], fun _ => rfl⟩
  suffices ∃ y : Polynomial k, γ • y + y.derivative = z from this.imp fun _ h => ⟨h, fun e => (o e).elim⟩
  clear o
  induction z using Polynomial.induction_on' with
  | add a b u v => obtain ⟨x, rfl⟩ := u; obtain ⟨y, rfl⟩ := v; exact ⟨x + y, by rw [map_add, smul_add]; abel⟩
  | monomial n c =>
    obtain rfl | g := eq_or_ne γ 0
    · exact ⟨.monomial (n + 1) (c / (n + 1)), by rw [zero_smul, zero_add, Polynomial.derivative_monomial_succ, div_mul_cancel₀ _ n.cast_add_one_ne_zero]⟩
    induction n generalizing c with
    | zero => exact ⟨.monomial 0 (c / γ), by simp [Polynomial.smul_C, mul_div_cancel₀ _ g]⟩
    | succ n i =>
      obtain ⟨y, e⟩ := i (c / γ * (n + 1))
      exact ⟨.monomial (n + 1) (c / γ) - y, by rw [map_sub, smul_sub, Polynomial.derivative_monomial_succ, ← e, Polynomial.smul_monomial, smul_eq_mul, mul_div_cancel₀ _ g]; abel⟩
theorem exists_a0_sub_smul_eq [CharZero k] {z : PolynomialPowerSeries k⟦X⟧} (w : IsSmallPolynomialAtEachOrder z) : ∃ y, IsSmallPolynomialAtEachOrder y ∧ a0 α β y - κ • y = z := by
  choose M m using w.2
  have q (i e) : ∃ Z : Polynomial k, ∀ n, Z.coeff n = cf i n e z := ⟨(coeff e z).sum fun n a => .monomial n (coeff i a), fun n => by
    rw [Polynomial.coeff_sum, Polynomial.sum, sum_eq_single n (fun b _ o => Polynomial.coeff_monomial_of_ne _ o.symm) fun o => by simp [Polynomial.notMem_support_iff.1 o], Polynomial.coeff_monomial_same, cf]⟩
  choose Z q using q
  choose Y y1 y2 using fun i e : ℕ => exists_smul_add_derivative_eq (i * α + e * β - κ) (Z i e)
  have y0 (i e) (l : M e ≤ i) : Y i e = 0 := y2 _ _ (Polynomial.ext fun n => (q ..).trans (m e i l n))
  have c (i n e) : cf i n e (mk fun e => ∑ i ∈ range (M e), Polynomial.C (X ^ i) * (Y i e).map C) = (Y i e).coeff n := by
    simp only [cf, coeff_mk, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map, map_sum, coeff_mul_C, coeff_X_pow, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range]
    split_ifs with o
    exacts [rfl, by simp [y0 i e (not_lt.1 o)]]
  refine ⟨_, ⟨fun i n e l => (c ..).trans (by simp [y2 i e (Polynomial.ext fun n => (q ..).trans (w.1 i n e l))]), fun e => ⟨M e, fun i l n => (c ..).trans (by simp [y0 i e l])⟩⟩, polynomialPowerSeries_ext_cf fun i n e => ?_⟩
  rw [cf_eq_cl, map_sub, map_smul, ← cf_eq_cl, ← cf_eq_cl, a0_eq_D0, cf_D0₂, c, c, ← q, ← y1]
  simp [Polynomial.coeff_derivative]; ring
theorem exists_iterate_a0_sub_smul_eq [CharZero k] (m : ℕ) {z : PolynomialPowerSeries k⟦X⟧} (w : IsSmallPolynomialAtEachOrder z) : ∃ y, IsSmallPolynomialAtEachOrder y ∧ (fun y => a0 α β y - κ • y)^[m] y = z := by
  induction m with
  | zero => exact ⟨z, w, rfl⟩
  | succ m i => obtain ⟨y, a, rfl⟩ := i; obtain ⟨y, b, rfl⟩ := exists_a0_sub_smul_eq (α := α) (β := β) (κ := κ) a; exact ⟨y, b, rfl⟩
theorem iterate_Tm_sub_smul_one (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (y : PolynomialPowerSeries k⟦X⟧) (m : ℕ) : (Tm α β κ μ μ)^[m] (B - y • 1) = (Tm α β κ μ μ)^[m] B - (fun y => a0 α β y - κ • y)^[m] y • 1 := by
  induction m with
  | zero => rfl
  | succ m i =>
    simp only [Function.iterate_succ_apply', i]
    refine ext fun a b => ?_
    obtain rfl | o := eq_or_ne a b
    · simp [Tm_apply₂, smul_sub]; abel
    · simp [Tm_apply₂, one_apply_ne o]
theorem hasOrderAtLeast_one_iterate_a0_sub_smul {y : PolynomialPowerSeries k⟦X⟧} (w : HasOrderAtLeast 1 y) (m : ℕ) : HasOrderAtLeast 1 ((fun y => a0 α β y - κ • y)^[m] y) := by
  induction m with
  | zero => exact w
  | succ m i => exact fun a n e l => by rw [Function.iterate_succ_apply', cf_eq_cl, map_sub, map_smul, ← cf_eq_cl, ← cf_eq_cl, a0_eq_D0, cf_D0₂, i a n e l, i a _ e l]; simp
theorem hasOrderAtLeast_one_foldr_sub (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) {y : PolynomialPowerSeries k⟦X⟧} (w : HasOrderAtLeast 1 y) (l : List ℕ) (x a) : HasOrderAtLeast 1 (l.foldr (de α β μ (B - y • 1)) x a - l.foldr (de α β μ B) x a) := by
  induction l generalizing a with
  | nil => exact fun _ _ _ _ => by simp [cf]
  | cons e l I =>
    intro i n c o
    obtain rfl : c = 0 := by omega
    simp only [List.foldr_cons]
    generalize l.foldr (de α β μ (B - y • 1)) x = u at *
    generalize l.foldr (de α β μ B) x = v at *
    have h1 := or_mulVec (p := (Tm α β (β - α) μ μ)^[e] B) (x := u - v) I a i n 0 o
    have h2 := hasOrderAtLeast_mul_left (hasOrderAtLeast_one_iterate_a0_sub_smul (α := α) (β := β) (κ := β - α) w e) (u a) i n 0 o
    have h3 (x : Fin r → PolynomialPowerSeries k⟦X⟧) : cl i n 0 ((if e = 0 then fun a => X * dw (x a) else 0 : Fin r → PolynomialPowerSeries k⟦X⟧) a) = 0 := by split_ifs; exacts [(cf_aw i n 0).2, map_zero _]
    simp only [de, iterate_Tm_sub_smul_one, cf_eq_cl, mulVec_sub, sub_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_add, h3, mul_comm (u a)] at h1 h2 ⊢
    linear_combination h1 - h2
theorem exists_perm_weights_of_iw (tg : GoodBasisAtPoint) [CharZero k] [IsAlgClosed k] {j' : k⟦X⟧ →ₐ[k] Ω} (a0' : α ≠ 0) (g : HasWeightSigns α β) (e : j' X = j X) {B B' u m} {z : PolynomialPowerSeries k⟦X⟧} (w : IsSmallPolynomialAtEachOrder z) (h : (Tm α β (β - α) μ μ)^[m + 1] B = z • 1) (h' : (Tm α β (β - α) μ' μ')^[m + 1] B' = z • 1)
    (l : α = β → m = 0 ∨ LongWordsSmall α β μ B) (l' : α = β → m = 0 ∨ LongWordsSmall α β μ' B') (i : IntertwinesResidues β μ μ' (j (C α * X) • B.map (mp j.toRingHom)) (j (C α * X) • B'.map (mp j'.toRingHom)) u) : ∃ π : Equiv.Perm (Fin r), μ' ∘ π = μ := by
  obtain ⟨φ, p1, p2⟩ := g
  obtain ⟨y, v, rfl⟩ := exists_iterate_a0_sub_smul_eq (α := α) (β := β) (κ := β - α) (m + 1) w
  have G (j : k⟦X⟧ →ₐ[k] Ω) (μ : Fin r → k) (B) (h : (Tm α β (β - α) μ μ)^[m + 1] B = (fun y => a0 α β y - (β - α) • y)^[m + 1] y • 1) (l : α = β → m = 0 ∨ LongWordsSmall α β μ B) : ∃ n g, Gd β μ φ n ∧ IntertwinesResidues β μ μ n (j (C α * X) • (B - y • 1).map (mp j.toRingHom)) g := by
    obtain ⟨g, A, g1, g2, g3, g4⟩ := tg k α β r a0' μ (B - y • 1) m φ p1 p2 ((iterate_Tm_sub_smul_one ..).trans (sub_eq_zero.2 h)) fun q => (l q).imp_right fun o => (o 1).imp fun N o s c x a i n d f => by
      have := hasOrderAtLeast_one_foldr_sub (α := α) (β := β) (μ := μ) B v.1 s x a i n d f
      rwa [cf_eq_cl, map_sub, ← cf_eq_cl, ← cf_eq_cl, o s c x a i n d f, sub_zero] at this
    exact ⟨_, _, g4 Ω j, iw_iff_isUnit_and_re_eq_zero.2 ⟨g1.map (mp j.toRingHom).mapMatrix, re_eq_zero_of_mr j ⟨Tm_eq_zero_of_isWeightZeroMatrix g2, g3⟩⟩⟩
  obtain ⟨n, g, g1, g2⟩ := G j μ B h l
  obtain ⟨n', g', g3, g4⟩ := G j' μ' B' h' l'
  obtain ⟨g', g4, -⟩ := lc_inv g4
  rw [iw_iff_isUnit_and_re_eq_zero] at g2 g4 i
  refine lc_holds k Ω β r μ μ' φ n n' (g' * (u * g)) g1 g3 (iw_iff_isUnit_and_re_eq_zero.2 ⟨g4.1.mul (i.1.mul g2.1), ?_⟩)
  rw [intertwinerDefect_mul _ _ _ g', g4.2, intertwinerDefect_mul _ _ _ u, g2.2, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, ← Matrix.mul_zero g', ← Matrix.zero_mul g, ← i.2]
  have s (j : k⟦X⟧ →ₐ[k] Ω) (B : Matrix (Fin r) (Fin r) _) : (B - y • 1).map (mp j.toRingHom) = B.map (mp j.toRingHom) - mp j.toRingHom y • 1 := ext fun a b => by simp [one_apply, apply_ite (mp _)]
  rw [IntertwinerDefect, IntertwinerDefect, s, s, mp_eq_of_X_eq_of_pw j e v, show j' (C α * X) = j (C α * X) by rw [map_mul, map_mul, e]; exact congrArg (· * _) ((j'.commutes α).trans (j.commutes α).symm)]
  simp [smul_sub, mul_sub, sub_mul]
end ProPGrothendieck.SO.P
