import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreIsogenies.PrimeOrderSubgroupSizes
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.SmallConjugatesCount

open Complex Filter
noncomputable section
namespace MumfordTateTateForms.LG.Sd
def Big (P : ∀ (q : ℕ) [Fact q.Prime], (ℂ →+* ℂ_[q]) → Prop) : Prop := ∀ᶠ q in atTop, ∀ [Fact q.Prime] j, P q j
theorem nat_nrm {q : ℕ} [Fact q.Prime] (d : ℕ) : ‖(d : ℂ_[q])‖ = ‖(d : ℚ_[q])‖ := by
  rw [← map_natCast (algebraMap ℚ_[q] ℂ_[q]), norm_algebraMap']
theorem big_le {x : ℂ} (h : IsAlgebraic ℚ x) : Big fun _ _ j => ‖j x‖ ≤ 1 := by
  obtain ⟨d, H, d0, i, -⟩ := exists_nat_mul_isSmallAlgebraicInteger h
  filter_upwards [eventually_gt_atTop d] with q l hq j
  have := norm_le_one_of_int (x := j (d * x)) (by convert map_isIntegral_int j i; exact Subsingleton.elim _ _)
  rwa [map_mul, map_natCast, norm_mul, nat_nrm, Padic.norm_natCast_eq_one_iff.2
    (hq.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero d0) l)), one_mul] at this
theorem big_eq {x : ℂ} (h : IsAlgebraic ℚ x) : Big fun _ _ j => ‖j x‖ < 1 → x = 0 := by
  filter_upwards [big_le h.inv] with q a hq j l
  by_contra n
  have := n_mul l (a j)
  rw [← map_mul, mul_inv_cancel₀ n] at this
  simp at this
theorem pow_near {q : ℕ} [Fact q.Prime] {x : ℂ_[q]} (r : x ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) (l : ‖x‖ ≤ 1) : ‖x ^ q - x‖ < 1 := by
  obtain ⟨y, rfl⟩ := r
  rw [norm_algebraMap'] at l
  rw [← map_pow, ← map_sub, norm_algebraMap']
  obtain ⟨y, rfl⟩ : ∃ u : ℤ_[q], y = u := ⟨⟨y, l⟩, rfl⟩
  have : y ^ q - y ∈ IsLocalRing.maximalIdeal ℤ_[q] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  exact PadicInt.mem_nonunits.1 this
theorem two_sq {q : ℕ} [hq : Fact q.Prime] (j : ℂ →+* ℂ_[q]) (q2 : q ≠ 2) (r : j I ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = q ∧ Odd a ∧ Even b ∧ ‖j (a + b * I)‖ < 1 := by
  obtain ⟨y, hy⟩ := r
  have y2 : y ^ 2 = -1 := (algebraMap ℚ_[q] ℂ_[q]).injective (by rw [map_pow, hy, ← map_pow, I_sq]; simp)
  have l : ‖y‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, y2]; simp)
  obtain ⟨y, rfl⟩ : ∃ u : ℤ_[q], y = u := ⟨⟨y, l⟩, rfl⟩
  have y3 : y ^ 2 = -1 := Subtype.ext y2
  obtain ⟨a, b, e⟩ := Nat.Prime.sq_add_sq (ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := q) (y := PadicInt.toZMod y) (by rw [← map_pow, y3]; simp))
  obtain ⟨a, b, e, oa, ob⟩ : ∃ a b : ℤ, a ^ 2 + b ^ 2 = q ∧ Odd a ∧ Even b := by
    have o : Odd ((a : ℤ) ^ 2 + b ^ 2) := by exact_mod_cast e ▸ hq.out.odd_of_ne_two q2
    have e' : (a : ℤ) ^ 2 + b ^ 2 = q := by exact_mod_cast e
    rw [Int.odd_add, Int.odd_pow' two_ne_zero, Int.even_pow' two_ne_zero] at o
    by_cases k : Odd (a : ℤ)
    · exact ⟨a, b, e', k, o.1 k⟩
    · exact ⟨b, a, by rw [add_comm, e'], Int.not_even_iff_odd.1 (mt o.2 k), Int.not_odd_iff_even.1 k⟩
  by_contra! k
  have k1 := k a b e oa ob
  have k2 := k a (-b) (by rw [neg_sq, e]) oa ob.neg
  have : ‖j (a + b * I)‖ * ‖j (a + (-b : ℤ) * I)‖ < 1 := by
    have e' : (a : ℂ) ^ 2 + b ^ 2 = q := by exact_mod_cast e
    rw [← norm_mul, ← map_mul, show (a + b * I) * (a + (-b : ℤ) * I) = (q : ℂ) by push_cast; linear_combination e' - (b : ℂ) ^ 2 * I_sq, map_natCast, nat_nrm]
    exact Padic.norm_p_lt_one
  nlinarith

def xN (N : ℕ) (m : Fin 2 → ℤ) : ℂ := xc z₀ (m 0 / N * thP I 0 + m 1 / N * thP I 1)
theorem sig_I : IsSig (-1) (thS I) (thP I) (thE I) := th_I.1 ▸ th_sig (by simp)
theorem finite_range_torsion_xCoordinate (N : ℕ) [NeZero N] : (Set.range (xN N)).Finite := (Set.finite_range fun m : Fin 2 → ZMod N => xN N fun i => (m i).val).subset (by
  rintro _ ⟨m, rfl⟩
  refine ⟨fun i => m i, ?_⟩
  have N0 : (N : ℂ) ≠ 0 := NeZero.ne _
  have d : ∀ x : ℤ, (x : ℂ) / N = (x % N : ℤ) / N + (x / N : ℤ) := fun x => by
    have : ((x % N : ℤ) : ℂ) + N * (x / N : ℤ) = x := by exact_mod_cast Int.emod_add_mul_ediv x N
    field_simp; exact this.symm
  obtain ⟨ε, a, -, e⟩ := sig_I.lat 0 (m 0 / N) (m 1 / N)
  obtain ⟨ε', a', -, e'⟩ := sig_I.lat 1 (m 0 / N) (m 1 / N)
  simp only [xN, xc, z₀, ZMod.val_intCast]
  rw [d (m 0), d (m 1), add_mul, add_mul, add_add_add_comm, e, e', div_pow, div_pow]
  simp only [mul_pow, a, a', one_mul]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (exp_ne_zero _))])
theorem isIntegral_rat_torsion_xCoordinate (N : ℕ) [NeZero N] (m) : IsIntegral ℚ (xN N m) := (orbit_deg (finite_range_torsion_xCoordinate N).toFinset fun γ => by
  have ad : AddL (γ : ℂ →+* ℂ) (thS I) := fun i j =>
    let ⟨c, e⟩ := exists_sigma_addition_formula (-1 : ℤ) i j; ⟨fun p => c p, fun p => map_intCast _ _, e (Int.castRingHom ℂ) (by simpa using sig_I)⟩
  obtain ⟨U, e⟩ := sig_I.exists_galois_matrix_torsion ad (by simp) N (NeZero.ne N)
  have x : ∀ m, xN N m = (FlatForm (thS I) (thP I) (thE I) 1 (rq N m) / FlatForm (thS I) (thP I) (thE I) 0 (rq N m)) ^ 2 := fun m => by
    rw [FlatForm, FlatForm, mul_div_mul_left _ _ (exp_ne_zero _)]; rfl
  refine (Set.Finite.mem_toFinset _).2 ⟨U.mulVec m, ?_⟩
  have e1 : γ _ = _ := e m 1
  have e0 : γ _ = _ := e m 0
  rw [x, x, map_pow, map_div₀, e1, e0, one_mul, one_mul]).1

theorem legendre_endomorphism_of_moebius_of_canonicalIsogeny (M : LegendreMoebiusStatement) (Cn : CanonicalIsogenyLiftsFrobenius) : DegreeOnePrimeIsNorm := fun n => by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 3 ^ (n + 1) := ⟨_, rfl⟩
  have N1 : 1 < N := hN ▸ Nat.one_lt_pow n.succ_ne_zero (by norm_num)
  have : NeZero N := ⟨by omega⟩
  have N0 : (N : ℝ) ≠ 0 := NeZero.ne _
  have iI : IsIntegral ℚ I := IsIntegral.of_pow two_pos (by rw [I_sq]; exact isIntegral_one.neg)
  have f1 := IntermediateField.adjoin.finiteDimensional iI
  have f2 := IntermediateField.adjoin.finiteDimensional (isIntegral_rat_torsion_xCoordinate N ![1, 0])
  refine ⟨BaseSubfield₂ ⊔ .adjoin ℚ {xN N ![1, 0]}, le_sup_left, inferInstance, fun K le => ?_⟩
  obtain ⟨C, hC⟩ := eventually_atTop.1 (((eventually_gt_atTop 2).and (big_le (isIntegral_rat_torsion_xCoordinate N ![1, 0]).isAlgebraic)).and ((eventually_all_finite (finite_range_torsion_xCoordinate N)).2
    fun y ⟨m, e⟩ => big_eq ((e ▸ isIntegral_rat_torsion_xCoordinate N m : IsIntegral ℚ y).sub (isIntegral_rat_torsion_xCoordinate N ![1, 0])).isAlgebraic))
  refine ⟨C, fun q hq j l r => ?_⟩
  obtain ⟨⟨q2, le1⟩, ap⟩ := hC q l
  obtain ⟨a, b, e, oa, ob, sm⟩ := two_sq j q2.ne' (r _ (le (le_sup_left (a := BaseSubfield₂) (IntermediateField.subset_adjoin _ _ rfl))))
  refine ⟨a, b, e, IsCoprime.mul_dvd (IsCoprime.pow_right ⟨-1, 1, by norm_num⟩) ob.two_dvd ((pow_dvd_pow 3 n.le_succ).trans ?_), sm⟩
  obtain ⟨m1, m2⟩ := M.2.1 a b (by rw [e]; exact_mod_cast hq.out.ne_zero)
  have ne : thS I 0 ((1 / N : ℝ) * thP I 0 + (0 : ℝ) * thP I 1) ≠ 0 := fun k => by
    obtain ⟨x, -, k, -⟩ := sig_I.zeroR k
    have : (1 : ℤ) = x * N := by rw [div_eq_iff N0] at k; exact_mod_cast k
    have := Int.eq_one_of_mul_eq_one_left (by omega) this.symm
    omega
  have x0 : xc z₀ ((1 / N : ℝ) * thP I 0 + (0 : ℝ) * thP I 1) = xN N ![1, 0] := by simp [xN]
  have μz : (a + b * I) * ((1 / N : ℝ) * thP I 0 + (0 : ℝ) * thP I 1) = a / N * thP I 0 + b / N * thP I 1 := by simp [thP]; ring
  obtain ⟨ne', k⟩ := (Cn q j !![a, -b; b, a] z₀ (show 0 < I.im by simp) q2.ne' (by rw [← e, Matrix.det_fin_two_of]; ring) (fun i => by
    rw [show (!![a, -b; b, a] : M2 ℤ).map ((↑) : ℤ → ZMod 2) = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [oa.intCast_zmod_two, ob.intCast_zmod_two], Matrix.one_mulVec]; rfl)
    (by
      rw [tj, z₀, th_I.1, map_neg, map_one]
      refine ⟨by simp, ?_⟩
      rw [show (-1 - 1 : ℂ_[q]) = -(2 : ℕ) by norm_num, norm_neg, nat_nrm]
      exact Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hq.out Nat.prime_two).2 q2.ne')) (by rw [m2]; exact sm)).2.2 _ ne (x0 ▸ le1 j)
  rw [m1, m2] at ne' k
  replace ne' : thS I 0 ((a + b * I) * _) ≠ 0 := ne'
  replace k : ‖j (xc z₀ ((a + b * I) * _)) - _‖ < 1 := k
  rw [μz] at ne' k
  have := ap _ ⟨![a, b], rfl⟩ j (by
    have := n_add k (x0 ▸ pow_near (r _ (le (le_sup_right (a := BaseSubfield₂) (IntermediateField.subset_adjoin _ _ rfl)))) (le1 j))
    rw [sub_add_sub_cancel, x0] at this
    rw [map_sub]; exact this)
  rw [sub_eq_zero, ← x0] at this
  replace this : (thS I 1 (a / N * thP I 0 + b / N * thP I 1) / thS I 0 (a / N * thP I 0 + b / N * thP I 1)) ^ 2 = (thS I 1 _ / thS I 0 _) ^ 2 := this
  rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ ne') (pow_ne_zero _ ne)] at this
  have z := sig_I.add 0 0 (a / N * thP I 0 + b / N * thP I 1) ((1 / N : ℝ) * thP I 0 + (0 : ℝ) * thP I 1)
  replace z := z.trans (c := 0) (by simp only [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, Matrix.cons_val]; linear_combination -this)
  obtain ⟨x, hx⟩ : ∃ x : ℤ, (b / N : ℝ) = x := by
    rcases mul_eq_zero.1 z with z | z
    · obtain ⟨-, y, -, k⟩ := sig_I.zeroR (a := (a + 1) / N) (b := b / N) (by rw [← z]; congr 1; push_cast; ring)
      exact ⟨y, k⟩
    · obtain ⟨-, y, -, k⟩ := sig_I.zeroR (a := (a - 1) / N) (b := b / N) (by rw [← z]; congr 1; push_cast; ring)
      exact ⟨y, k⟩
  rw [div_eq_iff N0, hN, mul_comm] at hx
  exact ⟨x, by exact_mod_cast hx⟩

end MumfordTateTateForms.LG.Sd
