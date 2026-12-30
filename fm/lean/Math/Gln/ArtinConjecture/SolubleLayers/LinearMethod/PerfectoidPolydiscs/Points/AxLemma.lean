import Mathlib

open Polynomial

namespace ArtinSoluble.L.BerkovichSpaces.BerkovichPoints
variable {k Ω : Type} [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k] [NormedField Ω] [NormedAlgebra k Ω]
  {a b z : Ω} {r : ℝ}

theorem norm_conj (ha : IsIntegral k a) (h : aeval b (minpoly k a) = 0) (P : k[X]) : ‖aeval a P‖ = ‖aeval b P‖ := by
  let _ : NormedAlgebra k (algebraicClosure k Ω) := { norm_smul_le := fun a x => norm_smul_le a x.1 }
  have e {z : Ω} (h : IsIntegral k z) : ‖z‖ = spectralValue (minpoly k z) :=
    (NormedAlgebra.norm_eq_spectralNorm k (⟨z, h⟩ : algebraicClosure k Ω)).trans (congrArg spectralValue (IntermediateField.minpoly_eq _))
  have i : IsIntegral k (aeval a P) := adjoin_le_integralClosure ha (aeval_mem_adjoin_singleton k a)
  have z : aeval (aeval b P) (minpoly k (aeval a P)) = 0 := by
    rw [← aeval_comp]; exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd k a (by rw [aeval_comp, minpoly.aeval])) h
  rw [e i, e ⟨_, minpoly.monic i, z⟩, minpoly.eq_of_irreducible_of_monic (minpoly.irreducible i) z (minpoly.monic i)]

variable [IsAlgClosed Ω] [IsUltrametricDist Ω]

theorem dist_le (h : dist a b ≤ r) (h' : dist b z ≤ r) : dist a z ≤ r := (IsUltrametricDist.dist_triangle_max a b z).trans (max_le h h')

theorem norm_aeval (P : k[X]) (z : Ω) : ‖aeval z P‖ = ‖P.leadingCoeff‖ * ((P.aroots Ω).map (dist z)).prod := by
  rw [← eval_map_algebraMap, (IsAlgClosed.splits _).eval_eq_prod_roots, norm_mul, leadingCoeff_map, norm_algebraMap']
  exact congrArg _ ((map_multiset_prod (normHom (α := Ω)) _).trans (by simp [dist_eq_norm, aroots]))

theorem near_root {P : k[X]} (d : 0 < P.natDegree) (r0 : 0 < r) (h : ‖aeval z P‖ ≤ ‖P.leadingCoeff‖ * r ^ P.natDegree) :
    ∃ b, aeval b P = 0 ∧ dist z b ≤ r := by
  contrapose! h
  rw [norm_aeval]
  refine mul_lt_mul_of_pos_left ?_ (by simpa using ne_zero_of_natDegree_gt d)
  rw [← IsAlgClosed.card_aroots_eq_natDegree (B := Ω)] at d ⊢
  simpa using Multiset.prod_map_lt_prod_map (Multiset.card_pos.1 d) (fun _ => r) (dist z) (fun _ _ => r0) fun b hb => h b (mem_aroots.1 hb).2

theorem hasse_le {P : k[X]} (m : P.Monic) (r0 : 0 < r) (h : ∀ b, aeval b P = 0 → dist z b ≤ r) (q : ℕ) :
    ‖aeval z (hasseDeriv q P)‖ * r ^ q ≤ r ^ P.natDegree := by
  rw [← eval_map_algebraMap, show (hasseDeriv q P).map (algebraMap k Ω) = hasseDeriv q (P.map (algebraMap k Ω)) by ext; simp [hasseDeriv_coeff],
    ← taylor_coeff, (IsAlgClosed.splits _).eq_prod_roots_of_monic (m.map _), ← aroots_def, ← IsAlgClosed.card_aroots_eq_natDegree (B := Ω)]
  replace h : ∀ b ∈ P.aroots Ω, ‖z - b‖ ≤ r := fun b hb => dist_eq_norm z b ▸ h b (mem_aroots.1 hb).2
  generalize P.aroots Ω = s at h
  induction s using Multiset.induction generalizing q with
  | empty => cases q <;> simp [coeff_one]
  | cons b s ih =>
    obtain ⟨hb, h⟩ := Multiset.forall_mem_cons.1 h
    rw [Multiset.map_cons, Multiset.prod_cons, taylor_mul, map_sub, taylor_X, taylor_C, add_sub_assoc, ← C_sub, add_mul, coeff_add,
      coeff_C_mul, Multiset.card_cons]
    grw [IsUltrametricDist.norm_add_le_max, max_mul_of_nonneg _ _ (by positivity)]
    refine max_le ?_ (by grw [norm_mul, mul_assoc, ih q h, hb, pow_succ'])
    obtain _ | q := q
    · simpa using by positivity
    · grw [coeff_X_mul, pow_succ, ← mul_assoc, ih q h, pow_succ]

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def loss (n : ℕ) : ℝ := (p : ℝ) ^ (2 - 2 / 2 ^ Nat.log p n : ℝ)

theorem exists_order {n : ℕ} (h : 1 < n) : ∃ (q : ℕ) (c : ℝ), 0 < q ∧ q < n ∧ 1 ≤ c ∧ 1 ≤ ‖(n.choose q : ℚ_[p])‖ * c ^ (n - q) ∧
    ∀ m < n, 0 < m → loss p m * c ≤ loss p n := by
  have p2 := hp.out.two_le
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (by omega)
  obtain ⟨e, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) p (by omega)
  obtain rfl | m1 := eq_or_ne m 1
  · rw [mul_one] at h ⊢
    obtain _ | e := e
    · simp at h
    have lt : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_succ p2
    refine ⟨p ^ e, (p : ℝ) ^ (1 / 2 ^ e : ℝ), by positivity, lt, Real.one_le_rpow p1 (by positivity), ?_, fun m lt m0 => ?_⟩
    · rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 (Nat.choose_pos lt.le).ne'), Padic.valuation_natCast,
        ← Nat.factorization_def _ hp.out, Nat.factorization_choose_prime_pow hp.out lt.le (by positivity), Nat.factorization_pow_self hp.out,
        Nat.add_sub_cancel_left, Nat.cast_one, zpow_neg_one, one_le_inv_mul₀ (by positivity), ← Real.rpow_mul_natCast (by positivity)]
      refine Real.self_le_rpow_of_one_le p1 ?_
      have : 2 ^ e ≤ p ^ (e + 1) - p ^ e := (Nat.pow_le_pow_left p2 e).trans (Nat.le_sub_of_add_le (by rw [← mul_two, pow_succ]; gcongr))
      rw [one_div, one_le_inv_mul₀ (by positivity)]; exact_mod_cast this
    · have : Nat.log p m ≤ e := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow m0.ne' lt)
      rw [loss, loss, ← Real.rpow_add (by positivity), Nat.log_pow p2]
      exact Real.rpow_le_rpow_of_exponent_le p1 (calc _ ≤ (2 - 2 / 2 ^ e + 1 / 2 ^ e : ℝ) := by gcongr; norm_num
        _ = _ := by field_simp; ring)
  have m0 : m ≠ 0 := by rintro rfl; simp at h
  refine ⟨p ^ e, 1, by positivity, lt_mul_of_one_lt_right (by positivity) (by omega), le_rfl, ?_, fun m lt _ => ?_⟩
  · have : (p ^ e * m).choose (p ^ e * 1) ≡ m.choose 1 [MOD p] := Choose.choose_pow_mul_pow_mul_modEq_choose_nat
    rw [mul_one, Nat.choose_one_right] at this
    rwa [one_pow, mul_one, ← not_lt, Padic.norm_natCast_lt_one_iff, this.dvd_iff dvd_rfl]
  · rw [mul_one]
    exact Real.rpow_le_rpow_of_exponent_le p1 (sub_le_sub_left (div_le_div_of_nonneg_left two_pos.le (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.log_mono_right lt.le))) _)

theorem ax_lemma [NormedAlgebra ℂ_[p] k] (ha : IsIntegral k a) (r0 : 0 < r) (h : ∀ b, aeval b (minpoly k a) = 0 → dist a b ≤ r) :
    ∃ c : k, dist a (algebraMap k Ω c) ≤ p ^ 2 * r := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ_[p] k).injective
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.out.pos
  suffices ∃ c : k, dist a (algebraMap k Ω c) ≤ loss p (minpoly k a).natDegree * r from this.imp fun c h => h.trans
    (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le p1 (sub_le_self _ (by positivity))).trans_eq (Real.rpow_two _)) r0.le)
  have one (n) : 1 ≤ loss p n := Real.one_le_rpow p1 (sub_nonneg.2 (div_le_self two_pos.le (one_le_pow₀ one_le_two)))
  induction hn : (minpoly k a).natDegree using Nat.strong_induction_on generalizing a r with | h n ih =>
  have pos := minpoly.natDegree_pos ha
  have mon := minpoly.monic ha
  obtain rfl | n1 := eq_or_ne n 1
  · exact (minpoly.natDegree_eq_one_iff.1 hn).imp fun c e => by rw [e, dist_self, loss]; positivity
  obtain ⟨q, c, q0, qn, c1, big, le⟩ := exists_order p (n := n) (by omega)
  have rc : r ≤ c * r := le_mul_of_one_le_left r0.le c1
  have r1 := r0.trans_le rc
  have deg : (hasseDeriv q (minpoly k a)).natDegree = n - q := by rw [natDegree_hasseDeriv, hn]
  have pos' : 0 < (hasseDeriv q (minpoly k a)).natDegree := by omega
  obtain ⟨g, root, near⟩ := near_root (z := a) pos' r1 (by
    have := hasse_le mon r0 h q
    rw [hn, ← pow_sub_mul_pow r qn.le] at this
    rw [← norm_algebraMap' ℂ_[p], ← norm_algebraMap' k, map_natCast, map_natCast] at big
    rw [leadingCoeff, deg, hasseDeriv_coeff, Nat.sub_add_cancel qn.le, show (minpoly k a).coeff n = 1 from hn ▸ mon.coeff_natDegree,
      mul_one, mul_pow, ← mul_assoc]
    exact (le_of_mul_le_mul_right this (by positivity)).trans (le_mul_of_one_le_left (by positivity) big))
  have hg : IsIntegral k g := IsAlgebraic.isIntegral ⟨_, ne_zero_of_natDegree_gt pos', root⟩
  have lt : (minpoly k g).natDegree < n := (natDegree_le_of_dvd (minpoly.dvd k g root) (ne_zero_of_natDegree_gt pos')).trans_lt (by omega)
  have all (b hb) : dist g b ≤ c * r := dist_le (dist_comm a g ▸ near) ((h b hb).trans rc)
  obtain ⟨d, hd⟩ := ih _ lt hg r1 (fun g' hg' => by
    obtain ⟨b, hb, e⟩ := near_root (z := g') pos r1 (by rw [← norm_conj hg hg']; simpa [mon] using hasse_le mon r1 all 0)
    exact dist_le (all b hb) (dist_comm g' b ▸ e)) rfl
  exact ⟨d, by grw [dist_le (near.trans (le_mul_of_one_le_left r1.le (one _))) hd, ← mul_assoc, le _ lt (minpoly.natDegree_pos hg)]⟩

end ArtinSoluble.L.BerkovichSpaces.BerkovichPoints
