import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Charts
open IsLocalRing Polynomial

section Valuation
variable {K : Type} [Field K] (O : ValuationSubring K)

theorem mem_of_isIntegral {x : K} (h : IsIntegral O x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact y.2

variable [IsAlgClosed K]

theorem splits_of_monic {P : O[X]} (hP : P.Monic) : P.Splits :=
  Splits.of_splits_map_of_injective (i := algebraMap O K) Subtype.val_injective
    (IsAlgClosed.splits _) fun x hx =>
      ⟨⟨x, mem_of_isIntegral O ⟨P, hP, (eval_map ..).symm.trans (isRoot_of_mem_roots hx)⟩⟩, rfl⟩

theorem isAlgClosed_residueField : IsAlgClosed (ResidueField O) := by
  refine .of_exists_root _ fun P hP hi => ?_
  obtain ⟨Q, rfl, -, hQ⟩ := lifts_and_natDegree_eq_and_monic
    (map_surjective _ residue_surjective P) hP
  exact ((splits_of_monic O hQ).map _).exists_eval_eq_zero (degree_pos_of_irreducible hi).ne'

theorem exists_isIntegral_lift {x : ResidueField O} (h : IsIntegral ℤ x) :
    ∃ y : O, IsIntegral ℤ (y : K) ∧ residue O y = x := by
  obtain ⟨P, hP, h⟩ := h
  have hQ := hP.map (algebraMap ℤ O)
  rw [RingHom.ext_int (algebraMap ℤ _) ((residue O).comp (algebraMap ℤ O)), ← eval₂_map,
    (splits_of_monic O hQ).eq_prod_roots_of_monic hQ, eval₂_multiset_prod,
    Multiset.prod_eq_zero_iff, Multiset.map_map] at h
  obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 h
  have hy : IsIntegral ℤ y := ⟨P, hP, (eval_map ..).symm.trans (isRoot_of_mem_roots hy)⟩
  exact ⟨y, hy.algebraMap (B := K), Eq.symm (by simpa [sub_eq_zero] using e)⟩

end Valuation

variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])

def integers : ValuationSubring ℂ :=
  ((NormedField.valuation (K := ℂ_[p])).comap ι.toRingHom).valuationSubring

theorem mem_integers {x : ℂ} : x ∈ integers ι ↔ ‖ι x‖ ≤ 1 := Iff.rfl

theorem residue_eq_zero {x : integers ι} : residue _ x = 0 ↔ ‖ι x‖ < 1 :=
  (residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff _ _)

theorem residue_ne_zero {x : integers ι} : residue _ x ≠ 0 ↔ ‖ι x‖ = 1 := by
  rw [Ne, residue_eq_zero, ((mem_integers ι).1 x.2).not_lt_iff_eq]

theorem charP_residueField : CharP (ResidueField (integers ι)) p := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (residue _), residue_eq_zero]
  have := (PadicComplex.norm_extends' p p).trans_lt Padic.norm_p_lt_one
  simpa using this

theorem exists_norm_pow_sub_pow_lt {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) :
    ∃ m n : ℕ, m < n ∧ ‖y ^ n - y ^ m‖ < 1 := by
  let V := Subalgebra.toSubmodule (Algebra.adjoin ℚ_[p] {y})
  have : FiniteDimensional ℚ_[p] V :=
    Module.Finite.iff_fg.2 (Algebra.IsIntegral.isIntegral y).fg_adjoin_singleton
  have : ProperSpace V := FiniteDimensional.proper ℚ_[p] V
  let u (n : ℕ) : V := ⟨y ^ n, Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ y) n⟩
  obtain ⟨_, -, φ, hφ, h⟩ := (isCompact_closedBall (0 : V) 1).tendsto_subseq (x := u)
    fun n => by simpa [u] using pow_le_one₀ (norm_nonneg y) hy
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.1 h.cauchySeq 1 one_pos
  exact ⟨φ n, φ (n + 1), hφ n.lt_succ_self, by simpa [u, dist_eq_norm] using hn (n + 1) n.le_succ⟩

theorem isIntegral_residue (x : ResidueField (integers ι)) : IsIntegral ℤ x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt
    (ι x) one_pos
  rw [dist_eq_norm] at hy
  have hz : ι.symm y ∈ integers ι := by
    simpa using sub_mem x.2 ((mem_integers ι (x := x - ι.symm y)).2 (by simpa using hy.le))
  have e : residue _ x = residue (integers ι) ⟨_, hz⟩ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero]
    simpa using hy
  obtain ⟨m, n, hmn, h⟩ := exists_norm_pow_sub_pow_lt (y := y) (by simpa [mem_integers] using hz)
  refine ⟨X ^ n - X ^ m, monic_X_pow_sub (by simpa), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_X_pow, e, ← map_pow, ← map_pow, ← map_sub, residue_eq_zero]
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow, map_pow] at h
  simpa [PadicComplex.coe_eq] using h

end MainClauses.AnabelianReciprocity.ProP.Family.Charts
