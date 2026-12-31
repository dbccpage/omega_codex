import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalLineStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries ProPGrothendieck.SO.P
open Matrix hiding single
open HahnSeries (single)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (η : k) {r : ℕ} {f g : HahnSeries ℤ (Polynomial Ω)} {d e : k}
def weightedDerivation : HahnSeries ℤ (Polynomial Ω) →+ HahnSeries ℤ (Polynomial Ω) := .mk' (fun f => ⟨fun m => (m * η) • f.coeff m + (f.coeff m).derivative, f.isPWO_support.mono fun m => mt fun (h : f.coeff m = 0) => by simp [h]⟩)
  fun f g => HahnSeries.ext (funext fun m => by simp; ring)
theorem coeff_weightedDerivation (m) : (weightedDerivation η f).coeff m = (m * η) • f.coeff m + (f.coeff m).derivative := rfl
theorem weightedDerivation_mul : weightedDerivation η (f * g) = weightedDerivation η f * g + f * weightedDerivation η g := HahnSeries.ext (funext fun m => by
  have s (f : HahnSeries ℤ (Polynomial Ω)) : (weightedDerivation η f).support ⊆ f.support := fun m => mt fun (h : f.coeff m = 0) => by simp [coeff_weightedDerivation, h]
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' f.isPWO_support (s f), HahnSeries.coeff_mul_right' g.isPWO_support (s g), coeff_weightedDerivation, HahnSeries.coeff_mul, Finset.smul_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x o => by simp [coeff_weightedDerivation, ← (Finset.mem_addAntidiagonal.1 o).2.2, add_mul, mul_add, add_smul]; ring)
theorem weightedDerivation_single_C (m : ℤ) (c : Ω) : weightedDerivation η (single m (Polynomial.C c)) = (m * η) • single m (Polynomial.C c) := HahnSeries.ext (funext fun i => by by_cases o : i = m <;> simp [coeff_weightedDerivation, o])
theorem map_weightedDerivation_mul (u v : Matrix (Fin r) (Fin r) (HahnSeries ℤ (Polynomial Ω))) : (u * v).map (weightedDerivation η) = u.map (weightedDerivation η) * v + u * v.map (weightedDerivation η) := ext fun a b => by simp [Matrix.mul_apply, weightedDerivation_mul, Finset.sum_add_distrib]
variable (d) in
def cwS : AddSubgroup (HahnSeries ℤ (Polynomial Ω)) := ⟨⟨⟨{f | ∀ m : ℤ, (∀ i : ℕ, (m + i) * η ≠ d) → f.coeff m = 0}, fun a b m o => by simp [a m o, b m o]⟩, by simp⟩, fun a m o => by simp [a m o]⟩
variable {η}
theorem mul_mem_weightSpace_add (a : f ∈ cwS η d) (b : g ∈ cwS η e) : f * g ∈ cwS η (d + e) := fun m o => HahnSeries.coeff_mul.trans (Finset.sum_eq_zero fun x u => by
  obtain ⟨u1, u2, rfl⟩ := Finset.mem_addAntidiagonal.1 u
  exact (u1 (a _ fun i p => u2 (b _ fun j q => o (i + j) (by push_cast; linear_combination p + q)))).elim)
theorem smul_eq_hahnSeries_C_mul (x : k) (f : HahnSeries ℤ (Polynomial Ω)) : x • f = HahnSeries.C (algebraMap k _ x) * f := (HahnSeries.C_mul_eq_smul.trans (HahnSeries.ext (funext fun m => by simp [Algebra.smul_def (A := Polynomial Ω)]))).symm
theorem single_mem_cwS (m : ℤ) (i : ℕ) (c : Polynomial Ω) : single m c ∈ cwS η ((m + i) * η) := fun _ o => HahnSeries.coeff_single_of_ne fun e => o i (e ▸ rfl)
def cwE {b : ℕ} (h : 0 < b) : PolynomialPowerSeries Ω →+* HahnSeries ℤ (Polynomial Ω) := (HahnSeries.embDomainRingHom ((AddMonoidHom.mulRight (b : ℤ)).comp (Nat.castAddMonoidHom ℤ)) (fun _ _ => by simp [h.ne']) fun _ _ => by simp [h]).comp HahnSeries.toPowerSeries.symm.toRingHom
theorem coeff_expandToHahnSeries {b : ℕ} (h : 0 < b) (f : PolynomialPowerSeries Ω) : (∀ j : ℕ, (cwE h f).coeff (j * b) = coeff j f) ∧ ∀ m : ℤ, (∀ j : ℕ, (j : ℤ) * b ≠ m) → (cwE h f).coeff m = 0 :=
  ⟨fun j => HahnSeries.embDomain_coeff (a := j), fun _ o => HahnSeries.embDomain_notin_range fun ⟨j, e⟩ => o j e⟩
theorem expandToHahnSeries_eq_of_coeff {b : ℕ} (h : 0 < b) {f : PolynomialPowerSeries Ω} (u : ∀ j : ℕ, g.coeff (j * b) = coeff j f) (v : ∀ m : ℤ, (∀ j : ℕ, (j : ℤ) * b ≠ m) → g.coeff m = 0) : cwE h f = g := HahnSeries.ext (funext fun m =>
  (em (∃ j : ℕ, (j : ℤ) * b = m)).elim (fun ⟨j, e⟩ => e ▸ ((coeff_expandToHahnSeries h f).1 j).trans (u j).symm) fun o => ((coeff_expandToHahnSeries h f).2 m (not_exists.1 o)).trans (v m (not_exists.1 o)).symm)
theorem expandToHahnSeries_monomial {b : ℕ} (h : 0 < b) (i : ℕ) (c : Polynomial Ω) : cwE h (monomial i c) = single (i * b : ℤ) c := expandToHahnSeries_eq_of_coeff h (fun j => by simp [HahnSeries.coeff_single, coeff_monomial, h.ne']) fun _ o => HahnSeries.coeff_single_of_ne (o i).symm
def bivariateToPowerSeries : Polynomial (Polynomial k) →+* PolynomialPowerSeries k⟦X⟧ := Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Polynomial.C.comp Polynomial.coeToPowerSeries.ringHom))
theorem coeff_bivariateToPowerSeries (P : Polynomial (Polynomial k)) (i n j) : cf i n j (bivariateToPowerSeries P) = if n = 0 then (P.coeff j).coeff i else 0 := by simp [cf, bivariateToPowerSeries, Polynomial.coeff_C, apply_ite (coeff i)]
variable [CharZero k] {α β : k} {μ : Fin r → k} {B}
theorem weight_eq_of_coeff_ne_zero {κ : k} (h : Tm α β κ μ μ B = 0) (a b i n j) (o : cf i n j (B a b) ≠ 0) : n = 0 ∧ i * α + j * β + μ a = μ b + κ := by
  let y := (coeff j (B a b)).sum fun n c => Polynomial.monomial n (coeff i c)
  have c (n) : y.coeff n = cf i n j (B a b) := by simp +contextual [y, Polynomial.sum, Polynomial.coeff_monomial, cf]
  have q : (i * α + j * β + μ a - (μ b + κ)) • y + y.derivative = 0 := Polynomial.ext fun n => by
    have := congrArg (cl i n j) (congrFun₂ h a b)
    simp only [Tm_apply₂, map_add, map_smul, a0_eq_D0, ← cf_eq_cl, cf_D0₂, smul_eq_mul, Matrix.zero_apply, map_zero] at this
    simp only [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_derivative, c, smul_eq_mul, Polynomial.coeff_zero]
    linear_combination this
  have z := by_contra fun g => o (by rw [← c, lc_z g q, Polynomial.coeff_zero])
  rw [z, zero_smul, zero_add] at q
  exact ⟨by_contra fun g => o (c n ▸ Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_eq_zero_of_derivative_eq_zero q).trans_lt (Nat.pos_of_ne_zero g))), sub_eq_zero.1 z⟩
theorem combinedWeights_pt [IsAlgClosed k] (wy : LocallyFiniteLineConnections) {s t : ℕ} (s0 : 0 < s) (t0 : 0 < t) (η0 : η ≠ 0) (j : k⟦X⟧ →ₐ[k] Ω) (h : Tm (s * η) (t * η) (t * η - s * η) μ μ B = 0) (w : PowersBoundedDegree (s * η) (t * η) μ B) : ∃ (c ν : Fin r → k) (G H : Matrix _ _ _), G * H = 1 ∧
    (∀ a b, G a b ∈ cwS η (ν b - μ a) ∧ H b a ∈ cwS η (μ a - ν b)) ∧ G.map (weightedDerivation η) = (single (-t : ℤ) (1 : Polynomial Ω) • ((j (C (s * η) * X) • B.map (mp j.toRingHom)).map (cwE t0)) - diagonal (μ · • (1 : HahnSeries ℤ (Polynomial Ω)))) * G -
      G * diagonal fun b => c b • single (-s : ℤ) (Polynomial.C (j (C (s * η) * X))) - ν b • (1 : HahnSeries ℤ (Polynomial Ω)) := by
  classical
  let ρ := fun a => (μ a : k ⧸ AddSubgroup.zmultiples η).out
  choose n hn using fun a => AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (Quotient.out_eq' (μ a : k ⧸ AddSubgroup.zmultiples η)))
  replace hn (a) : μ a = ρ a + n a * η := by rw [← zsmul_eq_mul, hn]; ring
  have hg (a b) (i m j : ℕ) (o : cf i m j (B a b) ≠ 0) : ρ a = ρ b ∧ (i * s + j * t + n a : ℤ) = n b + t - s := by
    have e := (weight_eq_of_coeff_ne_zero h a b i m j o).2
    have q : ρ a = ρ b := congrArg Quotient.out (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨i * s + j * t - t + s, by simp; linear_combination e⟩))
    exact ⟨q, Int.cast_injective (α := k) (mul_right_cancel₀ η0 (by push_cast; linear_combination e - hn a + hn b - q))⟩
  clear_value ρ
  obtain ⟨P, rfl⟩ : ∃ P : Matrix _ _ _, B = P.map bivariateToPowerSeries := ⟨of fun a b => ∑ j ∈ .range (n b + t - n a).toNat, .monomial j (trunc (n b + t - n a).toNat ((coeff j (B a b)).coeff 0)), ext fun a b => polynomialPowerSeries_ext_cf fun i m j => by
    simp only [map_apply, of_apply, coeff_bivariateToPowerSeries, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, apply_ite (Polynomial.coeff · i), Polynomial.coeff_zero, Finset.sum_ite_eq', Finset.mem_range, coeff_trunc]
    by_cases o : cf i m j (B a b) = 0
    · split_ifs <;> simp_all [cf]
    have := (hg a b i m j o).2
    have := Nat.le_mul_of_pos_right i s0
    have := Nat.le_mul_of_pos_right j t0
    rw [(weight_eq_of_coeff_ne_zero h a b i m j o).1, if_pos rfl, if_pos (by omega), if_pos (by omega)]; rfl⟩
  simp only [map_apply, coeff_bivariateToPowerSeries] at hg
  obtain ⟨D, w⟩ := w
  obtain ⟨g, c, ν, ⟨g, rfl⟩, g1, g2⟩ := wy k r ρ (P.map (Polynomial.evalRingHom 1)) D (fun a b => not_imp_comm.1 fun o => by
    rw [map_apply, show P a b = 0 from Polynomial.ext fun j => Polynomial.ext fun i => by_contra fun u => o (hg a b i 0 j u).1, map_zero]) fun N a b => by
    obtain ⟨Q, q1, q2⟩ : ∃ Q : Matrix _ _ _, (∀ a, bivariateToPowerSeries (Q a b) = (de (s * η) (t * η) μ (P.map bivariateToPowerSeries) 0)^[N] (Pi.single b 1) a) ∧ Q.map (Polynomial.evalRingHom 1) =
        (fun g : Matrix _ _ _ => g.map Polynomial.derivative + P.map (Polynomial.evalRingHom 1) * g)^[N] 1 := by
      induction N with
      | zero => exact ⟨1, fun a => by simp [Matrix.one_apply, Pi.single_apply, apply_ite bivariateToPowerSeries], by simp⟩
      | succ N I =>
        obtain ⟨Q, q1, q2⟩ := I
        simp only [Function.iterate_succ_apply', ← funext q1, ← q2]
        refine ⟨Q.map (fun q => .X * q.sum fun i c => .monomial i c.derivative) + P * Q, fun a => ?_, ext fun a b => by simp [Matrix.mul_apply, Polynomial.sum, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum (p := Q a b)]⟩
        simp only [de, Matrix.add_apply, map_add, map_apply, map_mul, Matrix.mul_apply, map_sum, Pi.add_apply, if_true, add_comm (_ *ᵥ _ <| a)]
        congr 2
        · simp [bivariateToPowerSeries]
        · exact polynomialPowerSeries_ext_cf fun i m j => by
            rw [coeff_bivariateToPowerSeries, cf, coeff_coeff_dw, coeff_derivative, ← cf, coeff_bivariateToPowerSeries]
            simp +contextual [Polynomial.sum, Polynomial.coeff_monomial, apply_ite (Polynomial.coeff · i), Polynomial.coeff_derivative]
            split_ifs <;> simp [*]
    rw [← q2, map_apply, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ => Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => by_contra fun o => l.not_ge (w N a b i 0 e (by simpa [← q1, coeff_bivariateToPowerSeries] using o))
  let κ : k →+* HahnSeries ℤ (Polynomial Ω) := HahnSeries.C.comp (algebraMap _ _)
  have sm (x : k) (f) : x • f = κ x * f := smul_eq_hahnSeries_C_mul x f
  let ε := Polynomial.eval₂RingHom κ (single (-s : ℤ) (Polynomial.C (j X)))
  have em (i : ℕ) (x : k) : ε (.monomial i x) = single (-(i * s) : ℤ) (.C (x • j X ^ i)) := by
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, ← sm, HahnSeries.single_pow]; ext1; funext m; simp [HahnSeries.coeff_single, Polynomial.smul_C, -map_pow, ← Polynomial.C_pow]
  have es (q) : ε q ∈ cwS η 0 := q.induction_on' (fun _ _ a b => map_add ε .. ▸ add_mem a b) fun i x => by simpa [em] using single_mem_cwS (η := η) (-(i * s)) (i * s) _
  have jc : j (C (s * η) * X) = (s * η) • j X := by rw [← smul_eq_C_mul, map_smul]
  obtain ⟨z, hz⟩ : ∃ z, single (-s : ℤ) (Polynomial.C (j (C (s * η) * X))) = z := ⟨_, rfl⟩
  have ed (q) : weightedDerivation η (ε q) = -z * ε q.derivative := q.induction_on' (fun _ _ a b => by simp only [map_add, a, b, mul_add]) fun i x => by
    rw [Polynomial.derivative_monomial, em, em, weightedDerivation_single_C, ← hz, jc, neg_mul, HahnSeries.single_mul_single]
    rcases i with _ | i
    · simp
    ext1; funext m; simp [HahnSeries.coeff_single, add_mul, Algebra.smul_def, pow_succ]; split_ifs <;> ring
  have eb (a b) : single (-t : ℤ) 1 * cwE t0 (j (C (s * η) * X) • mp j.toRingHom (bivariateToPowerSeries (P a b))) * single (-n b) 1 = z * single (-n a) 1 * ε ((P a b).eval 1) := by
    rw [(P a b).as_sum_support]
    simp only [map_sum, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [((P a b).coeff e).as_sum_support]
    simp only [map_sum, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i o => ?_
    have := (hg a b i 0 e (Polynomial.mem_support_iff.1 o)).2
    generalize ((P a b).coeff e).coeff i = x
    rw [show j (C (s * η) * X) • mp j.toRingHom (bivariateToPowerSeries (.monomial e (.monomial i x))) = monomial e (.C (j (C (s * η) * X)) * .C (x • j X ^ i)) by
      ext1 m; simp [mp, bivariateToPowerSeries, coeff_monomial, show j (monomial i x) = x • j X ^ i by rw [monomial_eq_C_mul_X_pow, ← smul_eq_C_mul, map_smul, map_pow], show ∀ c f, coeff m (c • f : PolynomialPowerSeries Ω) = (c : Ω) • coeff m f from fun _ _ => rfl, Polynomial.smul_eq_C_mul, apply_ite (Polynomial.map _)], expandToHahnSeries_monomial, ← hz]
    simp only [Polynomial.eval_monomial, one_pow, mul_one, em, HahnSeries.single_mul_single, one_mul]
    congr 2; omega
  have y (a) : single (-n a) (1 : Polynomial Ω) ∈ cwS η (ρ a - μ a) ∧ single (n a) (1 : Polynomial Ω) ∈ cwS η (μ a - ρ a) := ⟨by simpa [hn a] using single_mem_cwS (η := η) (-n a) 0 _, by simpa [hn a] using single_mem_cwS (η := η) (n a) 0 _⟩
  have g3 : diagonal (Polynomial.C ∘ ν) * g.inv = g.inv * diagonal (Polynomial.C ∘ ρ) := by
    rw [← mul_one (g.inv * _), ← g.val_inv, ← mul_assoc, mul_assoc g.inv, show diagonal _ * g.1 = g.1 * diagonal (Polynomial.C ∘ ν) from ext fun a b => (em' (g.1 a b = 0)).elim (by simp [g2 a b ·, mul_comm]) (by simp [·]), ← mul_assoc, g.inv_val, one_mul]
  refine ⟨c, ν, diagonal (fun a => single (-n a) 1) * g.1.map ε, g.inv.map ε * diagonal (fun a => single (n a) 1), by
    rw [mul_assoc, ← mul_assoc (g.1.map ε), ← Matrix.map_mul, g.val_inv]; simp [HahnSeries.single_mul_single], fun a b => ⟨?_, ?_⟩, ext fun a b => ?_⟩
  · exact (em' (g.1 a b = 0)).elim (fun o => by simpa [g2 a b o] using mul_mem_weightSpace_add (y a).1 (es (g.1 a b))) (by simp [·])
  · exact (em' (g.inv b a = 0)).elim (fun o => by simpa [show ν b = ρ a by simpa [mul_comm, show g⁻¹.1 b a ≠ 0 from o, -Matrix.coe_units_inv] using congrFun₂ g3 b a] using mul_mem_weightSpace_add (es (g.inv b a)) (y a).2) (by simp only [mul_diagonal, map_apply, ·]; simp)
  have q := congrArg ε (congrFun₂ g1 a b)
  have u : (ρ a - ν b) • ε (g.1 a b) = 0 := (em' (g.1 a b = 0)).elim (by simp [g2 a b ·]) (by simp [·])
  have v := weightedDerivation_single_C η (-n a) (1 : Ω)
  simp only [Matrix.add_apply, map_apply, mul_diagonal, map_add, map_mul, Matrix.mul_apply (M := P.map _), map_sum, Function.comp, show ∀ x, ε (.C x) = κ x from fun _ => Polynomial.eval₂_C .., Polynomial.coe_evalRingHom] at q
  rw [sub_mul, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply (M := _ • _)]
  simp only [map_apply, diagonal_mul, mul_diagonal, weightedDerivation_mul, ed, hz, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, eb, hn a, map_one] at v ⊢
  simp only [mul_assoc (z * _), ← Finset.mul_sum, v, sm, map_add, map_sub, map_mul, map_neg, Int.cast_neg] at u ⊢
  linear_combination (-z * single (-n a) 1) * q + single (-n a) 1 * u
omit [CharZero k]
theorem rationalLineWeightsAgree_of_weightLemma (wy : LocallyFiniteLineConnections) : RationalLineWeightsAgree := by
  rintro k _ _ _ _ _ r a0 Ω _ _ j j' μ μ' B B' u ⟨s, t, η, s0, st, rfl, rfl⟩ j0 e h h' w w' i
  have η0 := right_ne_zero_of_mul a0
  have t0 := s0.trans st
  have K (j j' : k⟦X⟧ →ₐ[k] Ω) (μ μ') (B B' : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (u) (e : j' (C (s * η) * X) = j (C (s * η) * X)) (j0 : j X ≠ 0) (h : Tm (s * η) (t * η) (t * η - s * η) μ μ B = 0) (h' : Tm (s * η) (t * η) (t * η - s * η) μ' μ' B' = 0) (w : PowersBoundedDegree (s * η) (t * η) μ B) (w' : PowersBoundedDegree (s * η) (t * η) μ' B') (i : IntertwinesResidues (t * η) μ μ' (j (C (s * η) * X) • B.map (mp j.toRingHom)) (j (C (s * η) * X) • B'.map (mp j'.toRingHom)) u) :
      ∃ (π : Equiv.Perm (Fin r)) (m : Fin r → ℕ), ∀ b, m b * η = μ b - μ' (π b) := by
    obtain ⟨c, ν, G, H, g1, g2, g3⟩ := combinedWeights_pt (μ := μ) (B := B) wy s0 t0 η0 j h w
    obtain ⟨c', ν', G', H', g1', g2', g3'⟩ := combinedWeights_pt (μ := μ') (B := B') wy s0 t0 η0 j' h' w'
    have W0 : j (C (s * η) * X) ≠ 0 := by rw [← smul_eq_C_mul, map_smul]; exact smul_ne_zero a0 j0
    rw [e] at g3'
    generalize j (C (s * η) * X) = W at *
    generalize W • B.map (mp j.toRingHom) = n at *
    generalize W • B'.map (mp j'.toRingHom) = n' at *
    have q : (u.map (cwE t0)).map (weightedDerivation η) = (single (-t : ℤ) (1 : Polynomial Ω) • n'.map (cwE t0) - diagonal (μ' · • (1 : HahnSeries ℤ (Polynomial Ω)))) * u.map (cwE t0) - u.map (cwE t0) * (single (-t : ℤ) (1 : Polynomial Ω) • n.map (cwE t0) - diagonal (μ · • (1 : HahnSeries ℤ (Polynomial Ω)))) := ext fun a b => by
      have := congrArg (single (-t : ℤ) 1 * cwE t0 ·) (i.2 a b)
      rw [map_mul, show cwE t0 X = _ from expandToHahnSeries_monomial t0 1 1, expandToHahnSeries_eq_of_coeff t0 (g := weightedDerivation η (cwE t0 (u a b)) + (μ' a - μ b) • cwE t0 (u a b)) (fun j => by
        simp [coeff_weightedDerivation, coeff_expandToHahnSeries, WeightedDerivative, show ∀ c f, coeff j (c • f : PolynomialPowerSeries Ω) = (c : Ω) • coeff j f from fun _ _ => rfl, Algebra.smul_def (A := Polynomial Ω), mul_assoc]) fun m o => by simp [coeff_weightedDerivation, (coeff_expandToHahnSeries t0 _).2 m o]] at this
      simp only [← mul_assoc, HahnSeries.single_mul_single, Nat.cast_one, one_mul, neg_add_cancel, HahnSeries.single_zero_one, Matrix.sub_apply, map_sub, mul_sub, sub_smul] at this
      simp only [map_apply, sub_mul, mul_sub, Matrix.sub_apply, diagonal_mul, mul_diagonal, ← Matrix.map_mul, Matrix.smul_apply, smul_eq_mul, smul_mul_assoc, mul_smul_comm]
      simp only [smul_eq_hahnSeries_C_mul] at this ⊢
      linear_combination this
    obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin r) (Fin r) (HahnSeries ℤ (Polynomial Ω)), G' * U = u.map (cwE t0) * G := ⟨H' * (u.map (cwE t0) * G), by rw [← mul_assoc, g1', one_mul]⟩
    have d := congrArg (·.map (weightedDerivation η)) hU
    simp only [map_weightedDerivation_mul, q, g3, g3'] at d
    generalize single (-t : ℤ) (1 : Polynomial Ω) • n'.map (cwE t0) - _ = A' at d
    generalize single (-t : ℤ) (1 : Polynomial Ω) • n.map (cwE t0) - _ = A at d
    have kk (L L' : Matrix _ _ _) (d : (A' * G' - G' * L') * U + G' * U.map (weightedDerivation η) = (A' * u.map (cwE t0) - u.map (cwE t0) * A) * G + u.map (cwE t0) * (A * G - G * L)) : U.map (weightedDerivation η) = L' * U - U * L :=
      (IsUnit.of_mul_eq_one _ g1').mul_left_cancel (by rw [eq_sub_of_add_eq' d, mul_sub G', ← mul_assoc G' U, hU, sub_mul (A' * G'), mul_assoc A', hU]; noncomm_ring)
    replace d := kk _ _ d
    have S (a b) : U a b ∈ cwS η (ν b - ν' a) := by
      have v (m : ℤ) : (m * η - (ν b - ν' a)) • (U a b).coeff m + ((U a b).coeff m).derivative = (c' a - c b) • (.C W * (U a b).coeff (m + s)) := by
        have := congrArg (fun x => (x a b).coeff m) d
        simp only [Matrix.add_apply, Matrix.sub_apply, map_apply, diagonal_mul, mul_diagonal, mul_comm (U a b), sub_mul, smul_eq_hahnSeries_C_mul, mul_one, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_sub, coeff_weightedDerivation, HahnSeries.coeff_single_mul, sub_neg_eq_add, sub_zero] at this
        simp only [Algebra.smul_def, map_sub] at this ⊢
        linear_combination this
      refine fun m o => (em (c' a - c b = 0)).elim (fun z => lc_z (γ := algebraMap k Ω _) ((map_ne_zero _).2 (sub_ne_zero.2 (by simpa using o 0))) (by rw [algebraMap_smul, v, z, zero_smul])) fun z => ?_
      have := v ((U a b).order - s)
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega)] at this
      exact congrArg (·.coeff m) (show U a b = 0 by simpa [z, W0, sub_eq_zero.not.1 z, Algebra.smul_def (A := Polynomial Ω), -map_sub] using this.symm)
    obtain ⟨π, hπ⟩ := exists_perm_constantCoeff_ne_zero i.1
    refine ⟨π, (Classical.skolem (p := fun b (m : ℕ) => m * η = μ b - μ' (π b))).1 fun b => by_contra fun o => hπ b ?_⟩
    have : (G' * U * H) (π b) b ∈ cwS η (μ b - μ' (π b)) := sum_mem fun x _ => by
      simpa using mul_mem_weightSpace_add (f := (G' * U) (π b) x) (d := ν x - μ' (π b)) (sum_mem fun y _ => by simpa using mul_mem_weightSpace_add (g2' (π b) y).1 (S y x)) (g2 b x).2
    rw [hU, mul_assoc, g1, mul_one] at this
    simpa using ((coeff_expandToHahnSeries t0 _).1 0).symm.trans (this _ (by simpa using o))
  have ea : j' (C (s * η) * X) = j (C (s * η) * X) := by simp only [← smul_eq_C_mul, map_smul, e]
  obtain ⟨π, m, a⟩ := K j j' μ μ' B B' u ea j0 h h' w w' i
  obtain ⟨u', i', -⟩ := lc_inv i
  obtain ⟨σ, m', b⟩ := K j' j μ' μ B' B u' ea.symm (e ▸ j0) h' h w' w (ea ▸ i')
  have : ((∑ x, m x + ∑ x, m' x : ℕ) : k) * η = 0 := by simp [add_mul, Finset.sum_mul, a, b, Equiv.sum_comp π, Equiv.sum_comp σ]
  rw [mul_eq_zero_iff_right η0, Nat.cast_eq_zero, add_eq_zero, Finset.sum_eq_zero_iff] at this
  exact ⟨π, funext fun x => (sub_eq_zero.1 ((a x).symm.trans (by simp [this.1 x]))).symm⟩
end ProPGrothendieck.SO.A
