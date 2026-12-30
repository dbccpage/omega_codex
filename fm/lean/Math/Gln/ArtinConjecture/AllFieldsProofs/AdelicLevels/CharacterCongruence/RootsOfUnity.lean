import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CharacterCongruence.Embeddings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharCongruenceEmbeddings
open NumberField IsDedekindDomain
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArtinAllFieldsProofs.ResidualEigenfunction
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
open Polynomial

private theorem norm_alg (x : ℚ_[p]) : ‖algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) x‖ = ‖x‖ := PadicAlgCl.norm_extends p x

private theorem norm_intCast_eq_padic (z : ℤ) : ‖(z : AutomorphyLiftingStatement.Ql p)‖ = ‖(z : ℚ_[p])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p)), norm_alg]

private theorem norm_p_eq_inv_algClosure : ‖(p : AutomorphyLiftingStatement.Ql p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p)), norm_alg, Padic.norm_p]

theorem int_pow_near (a : ℤ) (ha : ‖(a : AutomorphyLiftingStatement.Ql p)‖ = 1) : IsNearOne₂ ((a : AutomorphyLiftingStatement.Ql p) ^ (p - 1)) := by
  have hnd : ¬ (p : ℤ) ∣ a := fun h => by
    have := (Padic.norm_intCast_lt_one_iff (p := p)).2 h
    rw [← norm_intCast_eq_padic, ha] at this
    exact lt_irrefl _ this
  have hcop : IsCoprime a (p : ℤ) :=
    (((Nat.prime_iff_prime_int.mp hp.out).irreducible.coprime_iff_not_dvd).2 hnd).symm
  have hF := Int.ModEq.pow_card_sub_one_eq_one hp.out hcop
  unfold IsNearOne₂
  have e : (a : AutomorphyLiftingStatement.Ql p) ^ (p - 1) - 1 = ((a ^ (p - 1) - 1 : ℤ) : AutomorphyLiftingStatement.Ql p) := by push_cast; ring
  rw [e, norm_intCast_eq_padic]
  exact (Padic.norm_intCast_lt_one_iff (p := p)).2 (Int.ModEq.dvd hF.symm)

theorem mem_adjoin_of_fixed (ζ u : AutomorphyLiftingStatement.Ql p) (h : ∀ g : G p, g ζ = ζ → g u = u) :
    u ∈ IntermediateField.adjoin ℚ_[p] {ζ} := by
  have : IsGalois ℚ_[p] (AutomorphyLiftingStatement.Ql p) := inferInstanceAs (IsGalois ℚ_[p] (AlgebraicClosure ℚ_[p]))
  have : IsGalois (IntermediateField.adjoin ℚ_[p] {ζ}) (AutomorphyLiftingStatement.Ql p) :=
    IsGalois.tower_top_of_isGalois ℚ_[p] (IntermediateField.adjoin ℚ_[p] {ζ}) (AutomorphyLiftingStatement.Ql p)
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := IntermediateField.adjoin ℚ_[p] {ζ}) u).2
    fun f => by
      apply h (f.restrictScalars ℚ_[p])
      have hz : ζ ∈ IntermediateField.adjoin ℚ_[p] {ζ} := IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ
      have := f.commutes ⟨ζ, hz⟩
      simpa using this
  rw [← hc]
  exact c.2

private theorem norm_zeta {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) : ‖ζ‖ = 1 := by
  have : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 this

private theorem norm_pow_sub_le {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) (a : ℕ) : ‖ζ ^ a - 1‖ ≤ ‖ζ - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_pow, norm_zeta hζ, one_pow]

private theorem norm_pow_sub_eq {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) (a : ℕ) (ha : a.Coprime p) :
    ‖ζ ^ a - 1‖ = ‖ζ - 1‖ := by
  refine le_antisymm (norm_pow_sub_le hζ a) ?_
  have hζa := hζ.pow_of_coprime a ha
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨b, -, hb⟩ := hζa.eq_pow_of_pow_eq_one hζ.pow_eq_one
  calc ‖ζ - 1‖ = ‖(ζ ^ a) ^ b - 1‖ := by rw [hb]
    _ ≤ ‖ζ ^ a - 1‖ := norm_pow_sub_le hζa b

private theorem norm_lam_pow {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) : ‖ζ - 1‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have hζ' : IsPrimitiveRoot ζ (p - 1 + 1) := by rwa [hp1]
  have h := hζ'.prod_one_sub_pow_eq_order
  have h2 : ‖∏ k ∈ Finset.range (p - 1), (1 - ζ ^ (k + 1))‖ = ‖ζ - 1‖ ^ (p - 1) := by
    rw [norm_prod, Finset.prod_congr rfl (g := fun _ => ‖ζ - 1‖), Finset.prod_const, Finset.card_range]
    intro k hk
    rw [norm_sub_rev]
    refine norm_pow_sub_eq hζ (k + 1) ?_
    exact (Nat.coprime_of_lt_prime (Nat.succ_ne_zero k) (by have := Finset.mem_range.1 hk; omega) hp.out).symm
  rw [← h2, h]
  have : ((p - 1 : ℕ) : AutomorphyLiftingStatement.Ql p) + 1 = (p : AutomorphyLiftingStatement.Ql p) := by exact_mod_cast hp1
  rw [this, norm_p_eq_inv_algClosure]

private theorem lam_ne {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) : ζ - 1 ≠ 0 := by
  intro h
  have := norm_lam_pow hζ
  rw [h, norm_zero, zero_pow (by have := hp.out.two_le; omega)] at this
  exact (inv_ne_zero (by exact_mod_cast hp.out.ne_zero : (p : ℝ) ≠ 0)) this.symm

private theorem norm_ne_of_lt {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) {i j : ℕ} (hij : i < j) (hj : j < p - 1)
    {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) a * (ζ - 1) ^ i‖ ≠ ‖algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) b * (ζ - 1) ^ j‖ := by
  intro h
  rw [norm_mul, norm_mul, norm_alg, norm_alg, norm_pow, norm_pow, Padic.norm_eq_zpow_neg_valuation ha,
    Padic.norm_eq_zpow_neg_valuation hb] at h
  set L := ‖ζ - 1‖ with hLdef
  have hP : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  have hL0 : 0 < L := norm_pos_iff.2 (lam_ne hζ)
  have hL : L ^ (p - 1) = (p : ℝ)⁻¹ := norm_lam_pow hζ
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  have hd : 0 < d := by omega
  rw [pow_add] at h
  have hi : 0 < L ^ i := pow_pos hL0 i
  have e1 : (p : ℝ) ^ (-a.valuation) = (p : ℝ) ^ (-b.valuation) * L ^ d :=
    mul_right_cancel₀ hi.ne' (by rw [h]; ring)
  have h' : L ^ d = (p : ℝ) ^ (-a.valuation + b.valuation) := by
    rw [zpow_add₀ hP0.ne', e1, zpow_neg]
    field_simp
  have e2 : (p : ℝ) ^ ((-a.valuation + b.valuation) * ((p - 1 : ℕ) : ℤ)) = (p : ℝ) ^ (-(d : ℤ)) := by
    rw [zpow_mul, ← h', zpow_natCast, ← pow_mul, mul_comm d, pow_mul, hL, zpow_neg, zpow_natCast, inv_pow]
  have e3 := zpow_right_injective₀ hP0 hP.ne' e2
  have hdvd : ((p - 1 : ℕ) : ℤ) ∣ (d : ℤ) := ⟨-(-a.valuation + b.valuation), by linear_combination e3⟩
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using (show d < p - 1 by omega))
  omega

private theorem term_le_sum {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) (N : ℕ) (hN : N ≤ p - 1) (c : ℕ → ℚ_[p])
    (i : ℕ) (hi : i < N) :
    ‖algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) (c i) * (ζ - 1) ^ i‖ ≤
      ‖∑ j ∈ Finset.range N, algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) (c j) * (ζ - 1) ^ j‖ := by
  set t : ℕ → AutomorphyLiftingStatement.Ql p := fun j => algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) (c j) * (ζ - 1) ^ j with ht
  by_cases hci : c i = 0
  · rw [hci, map_zero, zero_mul, norm_zero]; exact norm_nonneg _
  have hsum : ∑ j ∈ Finset.range N, t j = ∑ j ∈ (Finset.range N).filter (fun j => c j ≠ 0), t j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hcj : c j = 0
    · rw [if_neg (not_not.2 hcj)]; simp only [ht, hcj, map_zero, zero_mul]
    · rw [if_pos hcj]
  have hpair : (((Finset.range N).filter (fun j => c j ≠ 0) : Finset ℕ) : Set ℕ).Pairwise
      fun a b => ‖t a‖₊ ≠ ‖t b‖₊ := by
    intro a ha b hb hab hn
    have ha' := Finset.mem_filter.1 ha
    have hb' := Finset.mem_filter.1 hb
    have hn' : ‖t a‖ = ‖t b‖ := congrArg NNReal.toReal hn
    rcases lt_or_gt_of_ne hab with hl | hl
    · exact norm_ne_of_lt hζ hl (by have := Finset.mem_range.1 hb'.1; omega) ha'.2 hb'.2 hn'
    · exact norm_ne_of_lt hζ hl (by have := Finset.mem_range.1 ha'.1; omega) hb'.2 ha'.2 hn'.symm
  have hsup := IsUltrametricDist.nnnorm_sum_eq_sup_of_pairwise_ne hpair
  have hmem : i ∈ (Finset.range N).filter (fun j => c j ≠ 0) := Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hci⟩
  have : ‖t i‖₊ ≤ ‖∑ j ∈ Finset.range N, t j‖₊ := by
    rw [hsum, hsup]
    exact Finset.le_sup (f := fun j => ‖t j‖₊) hmem
  exact_mod_cast this

private theorem isIntegral_zeta {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) : IsIntegral ℚ_[p] ζ :=
  IsIntegral.of_pow hp.out.pos (by rw [hζ.pow_eq_one]; exact isIntegral_one)

private def Psi (p : ℕ) [Fact p.Prime] : ℚ_[p][X] := (cyclotomic p ℚ_[p]).comp (X + 1)

private theorem natDegree_X_add_one : (X + 1 : ℚ_[p][X]).natDegree = 1 := by
  rw [← C_1, natDegree_X_add_C]

private theorem Psi_monic : (Psi p).Monic :=
  (cyclotomic.monic p ℚ_[p]).comp (monic_X_add_C 1) (by rw [natDegree_X_add_one]; exact one_ne_zero)

private theorem Psi_natDegree : (Psi p).natDegree = p - 1 := by
  rw [Psi, natDegree_comp, natDegree_X_add_one, mul_one, natDegree_cyclotomic, Nat.totient_prime hp.out]

private theorem Psi_aeval {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) : aeval (ζ - 1) (Psi p) = 0 := by
  rw [Psi, aeval_comp]
  simp only [map_add, aeval_X, map_one, sub_add_cancel]
  have := hζ.isRoot_cyclotomic hp.out.pos
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact this

private theorem exists_coeffs {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) {u : AutomorphyLiftingStatement.Ql p}
    (hu : u ∈ IntermediateField.adjoin ℚ_[p] {ζ}) :
    ∃ c : ℕ → ℚ_[p], u = ∑ j ∈ Finset.range (p - 1), algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) (c j) * (ζ - 1) ^ j := by
  have hint := isIntegral_zeta hζ
  obtain ⟨f, -, hf⟩ := (IntermediateField.adjoin.powerBasis hint).exists_eq_aeval ⟨u, hu⟩
  have hu' : u = aeval ζ f := by
    have h1 := congrArg (fun y : IntermediateField.adjoin ℚ_[p] {ζ} => (y : AutomorphyLiftingStatement.Ql p)) hf
    simp only at h1
    rw [h1, IntermediateField.adjoin.powerBasis_gen]
    have := (aeval_algHom_apply (IntermediateField.adjoin ℚ_[p] {ζ}).val (IntermediateField.AdjoinSimple.gen ℚ_[p] ζ)
      f).symm
    simp only [IntermediateField.coe_val, IntermediateField.AdjoinSimple.coe_gen] at this
    exact this
  set g := f.comp (X + 1)
  have hg : aeval (ζ - 1) g = u := by rw [aeval_comp, hu']; simp
  set r := g %ₘ Psi p
  have hr : aeval (ζ - 1) r = u := by
    rw [show r = g - Psi p * (g /ₘ Psi p) from modByMonic_eq_sub_mul_div _ _, map_sub, map_mul, Psi_aeval hζ, zero_mul, sub_zero, hg]
  have hrd : r.natDegree < p - 1 := by
    rw [← Psi_natDegree]
    refine natDegree_modByMonic_lt _ Psi_monic fun h1 => ?_
    have := congrArg natDegree h1
    rw [Psi_natDegree, natDegree_one] at this
    have := hp.out.two_le
    omega
  refine ⟨fun j => r.coeff j, ?_⟩
  rw [← hr, aeval_eq_sum_range' hrd]
  simp only [Algebra.smul_def]

private theorem norm_sum_lt_one {ι : Type} (s : Finset ι) (f : ι → AutomorphyLiftingStatement.Ql p) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem cyc_res {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) {u : AutomorphyLiftingStatement.Ql p}
    (hu : u ∈ IntermediateField.adjoin ℚ_[p] {ζ}) (h1 : ‖u‖ = 1) : ∃ a : ℤ, ‖u - (a : AutomorphyLiftingStatement.Ql p)‖ < 1 := by
  obtain ⟨c, hc⟩ := exists_coeffs hζ hu
  set t : ℕ → AutomorphyLiftingStatement.Ql p := fun j => algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) (c j) * (ζ - 1) ^ j with ht
  have hle : ∀ j < p - 1, ‖t j‖ ≤ 1 := fun j hj => by
    have := term_le_sum hζ (p - 1) le_rfl c j hj
    rwa [← hc, h1] at this
  have hlt : ∀ j, 1 ≤ j → j < p - 1 → ‖t j‖ < 1 := fun j h0 hj => by
    refine lt_of_le_of_ne (hle j hj) fun heq => ?_
    by_cases hcj : c j = 0
    · rw [ht] at heq; simp only [hcj, map_zero, zero_mul, norm_zero] at heq; exact zero_ne_one heq
    · have := norm_ne_of_lt hζ (i := 0) (by omega) hj (one_ne_zero) hcj
      rw [map_one, pow_zero, mul_one, norm_one] at this
      exact this heq.symm
  have hp2 : p - 1 = (p - 2) + 1 := by have := hp.out.two_le; omega
  have hsplit : u - t 0 = ∑ j ∈ Finset.range (p - 2), t (j + 1) := by
    rw [hc, hp2, Finset.sum_range_succ']
    simp only [ht]
    ring
  have hu0 : ‖u - t 0‖ < 1 := by
    rw [hsplit]
    exact norm_sum_lt_one _ _ fun j hj => hlt (j + 1) (by omega) (by have := Finset.mem_range.1 hj; omega)
  have hc0 : ‖c 0‖ ≤ 1 := by
    have := hle 0 (by have := hp.out.two_le; omega)
    simp only [ht, pow_zero, mul_one, norm_alg] at this
    exact this
  obtain ⟨m, -, hm⟩ := PadicInt.exists_mem_range (⟨c 0, hc0⟩ : ℤ_[p])
  have hm' : ‖(c 0 - m : ℚ_[p])‖ < 1 := by
    have := PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 hm)
    rw [PadicInt.norm_def] at this
    exact this
  refine ⟨m, lt_of_le_of_lt (le_of_eq (by ring_nf)) (lt_of_le_of_lt
    (IsUltrametricDist.norm_add_le_max (u - t 0) (t 0 - (m : ℤ))) (max_lt hu0 ?_))⟩
  rw [ht]
  simp only [pow_zero, mul_one]
  have : algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) (c 0) - ((m : ℤ) : AutomorphyLiftingStatement.Ql p) = algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) (c 0 - m) := by
    rw [map_sub, map_natCast, Int.cast_natCast]
  rw [this, norm_alg]
  exact hm'

private theorem minpoly_eq {ζ : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) :
    minpoly ℚ_[p] ζ = cyclotomic p ℚ_[p] := by
  have hint := isIntegral_zeta hζ
  have hdvd : minpoly ℚ_[p] ζ ∣ cyclotomic p ℚ_[p] := minpoly.dvd _ _ (by
    have := hζ.isRoot_cyclotomic hp.out.pos
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact this)
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (cyclotomic.monic p _) hdvd ?_).symm
  rw [natDegree_cyclotomic, Nat.totient_prime hp.out]
  by_contra hlt
  rw [not_le] at hlt
  set m := minpoly ℚ_[p] ζ
  set g := m.comp (X + 1)
  have hgd : g.natDegree = m.natDegree := by rw [natDegree_comp, natDegree_X_add_one, mul_one]
  have hgm : g.Monic := (minpoly.monic hint).comp (monic_X_add_C 1) (by rw [natDegree_X_add_one]; exact one_ne_zero)
  have hg0 : aeval (ζ - 1) g = 0 := by rw [aeval_comp]; simp [m, minpoly.aeval]
  have hle := term_le_sum hζ (p - 1) le_rfl (fun j => g.coeff j) m.natDegree hlt
  have hs : ∑ j ∈ Finset.range (p - 1), algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) (g.coeff j) * (ζ - 1) ^ j = 0 := by
    rw [← hg0, aeval_eq_sum_range' (hgd ▸ hlt)]
    simp only [Algebra.smul_def]
  rw [hs, norm_zero] at hle
  have hlead : g.coeff m.natDegree = 1 := by rw [← hgd]; exact hgm.coeff_natDegree
  simp only [hlead, map_one, one_mul, norm_pow] at hle
  have h0 : ‖ζ - 1‖ ^ m.natDegree = 0 := le_antisymm hle (pow_nonneg (norm_nonneg _) _)
  exact pow_ne_zero _ (norm_ne_zero_iff.2 (lam_ne hζ)) h0

theorem cyc_conj {ζ η : AutomorphyLiftingStatement.Ql p} (hζ : IsPrimitiveRoot ζ p) (hη : IsPrimitiveRoot η p) : ∃ g : G p, g ζ = η := by
  have : Normal ℚ_[p] (AutomorphyLiftingStatement.Ql p) := inferInstanceAs (Normal ℚ_[p] (AlgebraicClosure ℚ_[p]))
  have h : IsConjRoot ℚ_[p] η ζ := by
    show minpoly ℚ_[p] η = minpoly ℚ_[p] ζ
    rw [minpoly_eq hη, minpoly_eq hζ]
  exact h.exists_algEquiv

end ArtinAllFieldsProofs.CharCongruenceEmbeddings
