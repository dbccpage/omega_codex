import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Norm
namespace AbsoluteGrothendieck.DeterminantFactorization.PeriodAssociativity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem periodAssoc_key {π : ℂ_[p]} {e : ℕ} (hπ : ‖π‖ ^ e = (p : ℝ)⁻¹) (Q : ℚ_[p][X]) (hQ : Q.natDegree < e) (i : ℕ) :
    ‖Q.coeff i‖ * ‖π‖ ^ i ≤ ‖aeval π Q‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have nt : ∀ i, ‖algebraMap ℚ_[p] ℂ_[p] (Q.coeff i) * π ^ i‖ = ‖Q.coeff i‖ * ‖π‖ ^ i := fun i => by
    rw [norm_mul, norm_pow, norm_algebraMap']
  have pw : ∀ i ∈ Q.support, (‖Q.coeff i‖ * ‖π‖ ^ i) ^ e = (p : ℝ) ^ (-((Q.coeff i).valuation * e + i) : ℤ) :=
    fun i hi => by
      rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hπ, Padic.norm_eq_zpow_neg_valuation (mem_support_iff.1 hi),
        ← zpow_natCast, ← zpow_mul, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by positivity)]
      congr 1
      ring
  by_cases hi : i ∈ Q.support
  · rw [aeval_def, eval₂_eq_sum, Polynomial.sum, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi⟩, ← nt]
    · exact Finset.le_sup' (fun i => ‖algebraMap ℚ_[p] ℂ_[p] (Q.coeff i) * π ^ i‖) hi
    · intro a ha b hb hab h
      rw [nt, nt] at h
      have h1 := pw a ha
      rw [h, pw b hb, zpow_right_inj₀ (by positivity) hp1.ne', neg_inj] at h1
      have la := (le_natDegree_of_mem_supp a ha).trans_lt hQ
      have lb := (le_natDegree_of_mem_supp b hb).trans_lt hQ
      have h2 := congrArg (· % (e : ℤ)) h1
      simp only [add_comm, Int.add_mul_emod_self_right] at h2
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast lb),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast la)] at h2
      exact hab (by exact_mod_cast h2.symm)
  · rw [notMem_support_iff.1 hi, norm_zero, zero_mul]
    exact norm_nonneg _

theorem aeval_algebraMap_padicAlgCl (x : PadicAlgCl p) (Q : ℚ_[p][X]) :
    aeval (algebraMap (PadicAlgCl p) ℂ_[p] x) Q = algebraMap (PadicAlgCl p) ℂ_[p] (aeval x Q) :=
  aeval_algebraMap_apply ℂ_[p] x Q

theorem exists_minpoly_primitiveRoot_sub_one {n : ℕ} (hn : 0 < n) : ∃ Ψ : ℚ_[p][X], Ψ.Monic ∧ ∀ ζ : PadicAlgCl p, IsPrimitiveRoot ζ (p ^ n) →
    minpoly ℚ_[p] (ζ - 1) = Ψ ∧ ‖algebraMap (PadicAlgCl p) ℂ_[p] (ζ - 1)‖ ^ Ψ.natDegree = (p : ℝ)⁻¹ := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  have hm : ((cyclotomic (p ^ n) ℚ_[p]).comp (X + C 1)).Monic := (cyclotomic.monic _ _).comp_X_add_C 1
  have hd : ((cyclotomic (p ^ n) ℚ_[p]).comp (X + C 1)).natDegree = (p ^ n).totient := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_cyclotomic]
  refine ⟨_, hm, fun ζ hζ => ?_⟩
  have hn1 : ‖algebraMap (PadicAlgCl p) ℂ_[p] (ζ - 1)‖ ^ (p ^ n).totient = (p : ℝ)⁻¹ := by
    rw [map_sub, map_one]
    exact AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.normRootOfUnitySubOne_holds p n hn _ (hζ.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective)
  refine ⟨?_, hd ▸ hn1⟩
  have h0 : aeval (ζ - 1) ((cyclotomic (p ^ n) ℚ_[p]).comp (X + C 1)) = 0 := by
    have := hζ.isRoot_cyclotomic hN
    rw [aeval_comp]
    simp only [map_add, aeval_X, map_one, sub_add_cancel]
    rwa [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  have hi : IsIntegral ℚ_[p] (ζ - 1) := ⟨_, hm, h0⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm (minpoly.dvd _ _ h0) ?_).symm
  by_contra hlt
  have := periodAssoc_key hn1 _ (hd ▸ not_le.1 hlt) (minpoly ℚ_[p] (ζ - 1)).natDegree
  rw [aeval_algebraMap_padicAlgCl, minpoly.aeval, map_zero, norm_zero, (minpoly.monic hi).coeff_natDegree, norm_one, one_mul] at this
  have h2 : ‖algebraMap (PadicAlgCl p) ℂ_[p] (ζ - 1)‖ = 0 :=
    (pow_eq_zero_iff'.1 (le_antisymm this (by positivity))).1
  rw [h2, zero_pow (Nat.totient_pos.2 hN).ne'] at hn1
  exact (inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)).ne hn1

theorem exists_galois_map_primitiveRoot {n : ℕ} (hn : 0 < n) {ζ ζ' : PadicAlgCl p} (h : IsPrimitiveRoot ζ (p ^ n))
    (h' : IsPrimitiveRoot ζ' (p ^ n)) : ∃ g : padicAbsGaloisGroup p, g ζ = ζ' := by
  obtain ⟨Ψ, -, hΨ⟩ := exists_minpoly_primitiveRoot_sub_one (p := p) hn
  obtain ⟨g, hg⟩ := IsConjRoot.exists_algEquiv (K := ℚ_[p]) (x := ζ' - 1) (y := ζ - 1)
    ((hΨ ζ' h').1.trans (hΨ ζ h).1.symm)
  exact ⟨g, by simpa using hg⟩

theorem exists_eq_sum_primitiveRoot_sub_one_pow {n : ℕ} (hn : 0 < n) {ζ c : PadicAlgCl p} (h : IsPrimitiveRoot ζ (p ^ n)) (hc : c ∈ ℚ_[p]⟮ζ⟯)
    (h1 : ‖c‖ = 1) : ∃ (e : ℕ) (a : ℕ → ℤ_[p]),
      c = ∑ i ∈ Finset.range e, algebraMap ℚ_[p] (PadicAlgCl p) (a i) * (ζ - 1) ^ i := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨Ψ, hm, hΨ⟩ := exists_minpoly_primitiveRoot_sub_one (p := p) hn
  obtain ⟨e1, e2⟩ := hΨ ζ h
  have hc' : c ∈ Algebra.adjoin ℚ_[p] {ζ} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic ζ)]
    exact hc
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hc'
  obtain ⟨R, hR⟩ := hc'
  have hne : Ψ ≠ 1 := e1 ▸ minpoly.ne_one _ _
  have hd := natDegree_modByMonic_lt (R.comp (X + C 1)) hm hne
  have hQ : aeval (ζ - 1) (R.comp (X + C 1) %ₘ Ψ) = c := by
    rw [aeval_modByMonic_eq_self_of_root (e1 ▸ minpoly.aeval _ _), aeval_comp]
    simpa using hR
  generalize R.comp (X + C 1) %ₘ Ψ = Q at hd hQ
  have hb : ∀ i, ‖Q.coeff i‖ ≤ 1 := fun i => by
    rcases lt_or_ge Q.natDegree i with hi | hi
    · rw [coeff_eq_zero_of_natDegree_lt hi, norm_zero]; exact zero_le_one
    have k := periodAssoc_key e2 Q hd i
    have h1' : ‖algebraMap (PadicAlgCl p) ℂ_[p] c‖ = 1 := by
      rw [← PadicComplex.coe_eq, PadicComplex.norm_extends, h1]
    rw [aeval_algebraMap_padicAlgCl, hQ, h1'] at k
    have k2 := pow_le_one₀ (n := Ψ.natDegree) (by positivity) k
    rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, e2, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul] at k2
    have k3 : ‖Q.coeff i‖ < p :=
      lt_of_pow_lt_pow_left₀ _ (by positivity) (k2.trans_lt (pow_lt_pow_right₀ hp1 (hi.trans_lt hd)))
    simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one (Q.coeff i) 0).2 (by simpa using k3)
  refine ⟨Ψ.natDegree, fun i => ⟨Q.coeff i, hb i⟩, ?_⟩
  rw [← hQ, aeval_eq_sum_range' hd]
  simp only [Algebra.smul_def]
end
end AbsoluteGrothendieck.DeterminantFactorization.PeriodAssociativity
