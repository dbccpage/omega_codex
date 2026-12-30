import Gln.ForMathlib.Elimination.Integral.Growth
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial Set

namespace Size

variable {K ι τ : Type} [Field K] [CharZero K] [Fintype ι] {σ : GrowthScale} {s g : ℕ}

theorem integralGrowth_leadingCoeff_mul {L : Type} [CommRing L] {t : τ → L} {a : L}
    {P : Polynomial L} (ne : P ≠ 0)
    (small : P ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' range t)))
    (root : P.IsRoot a) : IntegralGrowth g (g + 1) t (P.leadingCoeff * a) := by
  have coeff (i) : IntegralGrowth g g t (P.coeff i) :=
    .of_mem_smallPolyValues (polynomial_coeff_mem_smallPolyValues small i)
  refine .of_monic_of_isRoot (Polynomial.monic_integralNormalization ne)
    (Polynomial.integralNormalization_eval₂_eq_zero (RingHom.id L) root fun _ ↦ id) fun i lt ↦ ?_
  rw [Polynomial.natDegree_integralNormalization] at lt ⊢
  rw [Polynomial.integralNormalization_coeff_ne_natDegree lt.ne,
    show P.natDegree - i = 1 + (P.natDegree - 1 - i) by omega, one_add_mul]
  exact (coeff i).mul ((coeff _).pow _)

variable {k : Type} [Field k] [CharZero k] [Algebra k K]

theorem IsSmallFamily.isIntegral_adjoin_rat {W Y : Set K} {a : K}
    (family : IsSmallFamily σ s (∅ : Set k) W)
    (hY : insert a Y ⊆ W) (integral : IsIntegral (Algebra.adjoin k Y) a) :
    IsIntegral (Algebra.adjoin ℚ Y) a := by
  have algebraic : factorCoeffs (σ (s + 51)) ∅ ⊆ (algebraicClosure ℚ k : Set k) :=
    fun _ hc ↦ (isIntegral_of_mem_factorCoeffs hc).tower_top
  obtain ⟨d, hd, ne, P, hP, root, leading⟩ := family.exists_isRoot_of_isIntegral
    (algebraic.trans fun _ ↦ mem_smallPolyValues_of_mem) hY integral
  replace hd : d ∈ algebraicClosure ℚ k := smallPolyValues_subset_subring subset_rfl hd
  refine isIntegral_adjoin_iff_forall_valuationSubring.2 fun O rational mem ↦ ?_
  have constant (c) (hc : c ∈ algebraicClosure ℚ k) : algebraMap k K c ∈ O :=
    O.map_mem_of_isIntegral _ (by simpa using rational) hc
  have coeff_mem (i) : P.coeff i ∈ O := smallPolyValues_subset_subring
    (union_subset (image_subset_iff.2 constant) mem) (polynomial_coeff_mem_smallPolyValues hP i)
  have unit : IsUnit (⟨_, constant d hd⟩ : O) :=
    .of_mul_eq_one ⟨_, constant _ (inv_mem hd)⟩ (Subtype.ext (by simp [ne]))
  exact O.mem_of_root_of_valuation_leadingCoeff_eq_one (φ := .id K) coeff_mem
    (leading ▸ (O.valuation_eq_one_iff _).1 unit) root

theorem IsSmallFamily.exists_integralGrowth_natCast_mul {ξ : ι → K} {t : τ → K}
    (family : IsSmallFamily σ s (∅ : Set k) (range ξ ∪ range t))
    (card_le : Fintype.card ι ≤ σ.dim s)
    (integral : ∀ i, IsIntegral (Algebra.adjoin k (range t)) (ξ i)) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ σ (s + 210) ∧
      ∀ i, IntegralGrowth (σ (s + 210)) (σ (s + 210)) t (N * ξ i) := by
  have rational : IsSmallFamily σ s (∅ : Set ℚ) (range ξ ∪ range t) :=
    family.imp fun _ ↦ .imp
      (AlgebraicIndependent.restrictScalars (RingHom.injective _)) fun h ↦ by simpa using h
  have subset (i) : insert (ξ i) (range t) ⊆ range ξ ∪ range t :=
    insert_subset (.inl ⟨i, rfl⟩) subset_union_right
  have equation (i) : ∃ d ∈ smallPolyValues (σ (s + 80)) (∅ : Set ℚ), d ≠ 0 ∧
    ∃ P ∈ smallPolyValues (σ (s + 84))
      (insert .X (Polynomial.C '' range t)), P.IsRoot (ξ i) ∧ P.leadingCoeff = d := by
    simpa using rational.exists_isRoot_of_isIntegral
      factorCoeffs_subset_smallPolyValues (subset i)
      (family.isIntegral_adjoin_rat (subset i) (integral i))
  choose d hd d_ne P small root leading using equation
  let Q := ∏ i, P i
  let q := ∏ i, d i
  have q_ne : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ d_ne i
  have Q_leading : Q.leadingCoeff = q := by simp [Q, q, Polynomial.leadingCoeff_prod, leading]
  have Q_ne : Q ≠ 0 := Polynomial.leadingCoeff_ne_zero.1 (by simpa [Q_leading])
  have growth (i) : IntegralGrowth (σ (s + 210)) (σ (s + 210)) t (Q.leadingCoeff * ξ i) :=
    (integralGrowth_leadingCoeff_mul (g := σ (s + 90)) Q_ne (by unfold Q; small)
      ((root i).dvd (Finset.dvd_prod_of_mem P (Finset.mem_univ i)))).mono (by small) (by small)
  obtain ⟨N, pos, N_le, sign⟩ :=
    exists_natCast_of_mem_smallPolyValues_empty (g := σ (s + 210)) (by unfold q; small) q_ne
  refine ⟨N, pos, N_le, fun i ↦ ?_⟩
  obtain (eq : q = N) | (eq : q = -N) := sign
  · simpa [Q_leading, eq] using growth i
  · simpa [Q_leading, eq] using (growth i).neg

end Size
