import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AbstractCountingBound
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
open NumberField Matrix Module MeasureTheory Set
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C
namespace Cl
open LocalHarmonicAnalysis.FlathNumberField

theorem closure_count {G : Type} [Group G] {S : Set G} (hS : S.Countable) : Countable (Subgroup.closure S) := by
  haveI := hS.to_subtype
  rw [FreeGroup.closure_eq_range]
  exact (Set.countable_range (FreeGroup.lift (Subtype.val : S → G))).to_subtype

theorem blockDiagonal_empty {N : ℕ} {R : Type} [Zero R] (x : Matrix (Fin N) (Fin N) R) : isBlockDiagonalFor ∅ x :=
  fun a b h => (h (by simp [bk])).elim

variable {χ : ℝ → ℝ}
theorem chi_nonneg (hχ : IsCutoffProfile χ) (t : ℝ) : 0 ≤ χ t := by
  have := hχ.anti (le_max_left t (1 / 2))
  rwa [hχ.zero _ (le_max_right _ _)] at this
theorem chi_le (hχ : IsCutoffProfile χ) (t : ℝ) : χ t ≤ 1 := by
  have := hχ.anti (min_le_left t 0)
  rwa [hχ.one _ (min_le_right _ _)] at this

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
theorem zero_le_FT (h2 : DegreeSupermodularNorthcott) (hχ : IsCutoffProfile χ) (T : ℝ) (x : AdelicGeneralLinear E N) : 0 ≤ FT h2 χ T x :=
  Finset.prod_nonneg fun _ _ => chi_nonneg hχ _
theorem FT_le_one (h2 : DegreeSupermodularNorthcott) (hχ : IsCutoffProfile χ) (T : ℝ) (x : AdelicGeneralLinear E N) : FT h2 χ T x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => chi_nonneg hχ _) fun _ _ => chi_le hχ _

theorem pol_le_of_FT_ne_zero (h2 : DegreeSupermodularNorthcott) (hχ : IsCutoffProfile χ) {T : ℝ} (hT : 1 ≤ T) (x : AdelicGeneralLinear E N) (hF : FT h2 χ T x ≠ 0) (k : ℕ) (h1 : 1 ≤ k)
    (hk : k < N) : pol h2 x k ≤ T * ((N : ℝ) ^ 2 + 1) := by
  have T0 : 0 < T := by linarith
  obtain ⟨j, j1, j2, hj⟩ : ∃ j, 1 ≤ j ∧ 2 * j ≤ N ∧ (k = j ∨ k = N - j) := by
    by_cases h : 2 * k ≤ N
    · exact ⟨k, h1, h, Or.inl rfl⟩
    · exact ⟨N - k, by omega, by omega, Or.inr (by omega)⟩
  have hlt : j - 1 < N / 2 := by omega
  let i : Fin (N / 2) := ⟨j - 1, hlt⟩
  have hi : (i : ℕ) + 1 = j := by show j - 1 + 1 = j; omega
  have hne := Finset.prod_ne_zero_iff.1 hF i (Finset.mem_univ _)
  have hv : halfPolygonVector h2 x i / T - ((i : ℝ) + 1) * ((N : ℝ) - (i + 1)) < 1 / 2 := by
    by_contra hc
    exact hne (hχ.zero _ (not_lt.1 hc))
  have hq : halfPolygonVector h2 x i = pol h2 x j + pol h2 x (N - j) := by simp only [halfPolygonVector, hi]
  have p1 := pol_nonneg h2 x (k := j) (by omega)
  have p2 := pol_nonneg h2 x (k := N - j) (by omega)
  have hpk : pol h2 x k ≤ halfPolygonVector h2 x i := by
    rw [hq]
    rcases hj with rfl | rfl <;> linarith
  have hjr : ((i : ℝ) + 1) = j := by exact_mod_cast hi
  have jN : (j : ℝ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
  have j0 : (1 : ℝ) ≤ j := by exact_mod_cast j1
  rw [hjr] at hv
  have hv2 : halfPolygonVector h2 x i / T < 1 / 2 + j * ((N : ℝ) - j) := by linarith
  rw [div_lt_iff₀ T0] at hv2
  have hb : (j : ℝ) * ((N : ℝ) - j) ≤ (N : ℝ) ^ 2 := by nlinarith
  have : (1 / 2 + j * ((N : ℝ) - j)) * T ≤ T * ((N : ℝ) ^ 2 + 1) := by nlinarith
  linarith
end Cl

open LocalHarmonicAnalysis.FlathNumberField Cl in
theorem cnt : PolynomialLatticeCount := by
  intro h1 h2 _ _ E _ _ _ N _ μ α χ U hμ hα hχ hU
  classical
  haveI := hμ
  have hall : ∀ x : AdelicGeneralLinear E N, x ∈ AdelicLevi₂ E (N := N) ∅ := fun x => Subgroup.subset_closure
    ⟨fun w => blockDiagonal_empty _, fun w => blockDiagonal_empty _, blockDiagonal_empty _⟩
  have hME : ∀ γ, γ ∈ RationalLevi E (N := N) ∅ := fun γ => Subgroup.subset_closure (blockDiagonal_empty γ.val)
  let mk : AdelicGeneralLinear E N → AdelicLeviType E N ∅ := fun x => ⟨x, hall x⟩
  have cl : Topology.IsClosedEmbedding (Subtype.val : AdelicLeviType E N ∅ → AdelicGeneralLinear E N) := by
    refine IsClosed.isClosedEmbedding_subtypeVal ?_
    have : ((AdelicLevi₂ E (N := N) ∅ : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) = univ := Set.eq_univ_of_forall hall
    rw [this]
    exact isClosed_univ
  have hle : RationalLeviTwoPowerGroup E (N := N) ∅ ≤ AdelicLevi₂ E (N := N) ∅ := fun x _ => hall x
  let eΓ := Subgroup.subgroupOfEquivOfLe hle
  haveI : Countable (RationalLeviTwoPowerGroup E (N := N) ∅) := closure_count
    (((Set.to_countable _).image _).union (Set.countable_range _))
  haveI : Countable ((RationalLeviTwoPowerGroup E (N := N) ∅).subgroupOf (AdelicLevi₂ E (N := N) ∅)) := eΓ.toEquiv.injective.countable
  obtain ⟨S, A, hS, hA0, hcov⟩ := cov h1 h2 E N
  obtain ⟨M, hM0, hM⟩ := bound μ ((RationalLeviTwoPowerGroup E (N := N) ∅).subgroupOf (AdelicLevi₂ E (N := N) ∅)) hα.1 hα.2.1 hα.2.2
    (cl.isCompact_preimage hU) (cl.isCompact_preimage hS)
  set c0 : ℝ := 2 * (A * ((N : ℝ) ^ 2 + 2)) + 3 with hc0
  have c00 : 0 ≤ c0 := by positivity
  refine ⟨M * c0 ^ N, N, fun T hT => ?_⟩
  set Q : ℝ := T * ((N : ℝ) ^ 2 + 1) with hQ
  have T0 : 0 < T := by linarith
  have Q0 : 0 ≤ Q := by positivity
  set R : ℕ := ⌈A * (Q + 1)⌉₊ with hR
  let box : Finset (Fin N → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R
  let s : Finset (AdelicLeviType E N ∅) := box.image fun m => mk (tG (aT (fun i => (m i : ℝ)) : GL (Fin N) (AdeleRingProduct E)))
  have hb := hM s (fun x => FT h2 χ T (x : AdelicGeneralLinear E N)) (fun x => zero_le_FT h2 hχ T _) (fun x => FT_le_one h2 hχ T _) ?_
  · have e1 : ∀ x : AdelicLeviType E N ∅, ∑' γ : RationalLeviTwoPowerGroup E (N := N) ∅, U.indicator (fun _ => (1 : ℝ)) ((x : AdelicGeneralLinear E N)⁻¹ * γ * x) =
        ∑' γ : (RationalLeviTwoPowerGroup E (N := N) ∅).subgroupOf (AdelicLevi₂ E (N := N) ∅),
          (Subtype.val ⁻¹' U : Set (AdelicLeviType E N ∅)).indicator (fun _ => (1 : ℝ)) (x⁻¹ * γ.1 * x) := fun x => by
      rw [← eΓ.toEquiv.tsum_eq]
      refine tsum_congr fun γ => ?_
      have hv : ((eΓ.toEquiv γ : RationalLeviTwoPowerGroup E (N := N) ∅) : AdelicGeneralLinear E N) = ((γ.1 : AdelicLeviType E N ∅) : AdelicGeneralLinear E N) := rfl
      rw [hv]
      by_cases hy : (x : AdelicGeneralLinear E N)⁻¹ * ((γ.1 : AdelicLeviType E N ∅) : AdelicGeneralLinear E N) * x ∈ U
      · rw [indicator_of_mem hy,
          indicator_of_mem (show x⁻¹ * γ.1 * x ∈ (Subtype.val ⁻¹' U : Set (AdelicLeviType E N ∅)) from hy)]
      · rw [indicator_of_notMem hy,
          indicator_of_notMem (show x⁻¹ * γ.1 * x ∉ (Subtype.val ⁻¹' U : Set (AdelicLeviType E N ∅)) from hy)]
    simp_rw [e1]
    refine hb.trans ?_
    have hcard : (s.card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ N := by
      have a1 : s.card ≤ box.card := Finset.card_image_le
      have a2 : box.card = (2 * R + 1) ^ N := by
        have a3 : ((R : ℤ) + 1 + (R : ℤ)).toNat = 2 * R + 1 := by omega
        simp [box, Fintype.card_piFinset, Int.card_Icc, a3]
      rw [a2] at a1
      exact_mod_cast a1
    have hRle : (R : ℝ) ≤ A * (Q + 1) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hQ1 : Q + 1 ≤ ((N : ℝ) ^ 2 + 2) * (1 + T) := by
      rw [hQ]
      nlinarith [sq_nonneg (N : ℝ)]
    have h2R : ((2 * R + 1 : ℕ) : ℝ) ≤ c0 * (1 + T) := by
      push_cast
      have b1 : A * (Q + 1) ≤ A * (((N : ℝ) ^ 2 + 2) * (1 + T)) := mul_le_mul_of_nonneg_left hQ1 hA0
      have b2 : c0 * (1 + T) = 2 * (A * (((N : ℝ) ^ 2 + 2) * (1 + T))) + 3 * (1 + T) := by rw [hc0]; ring
      rw [b2]
      linarith
    calc M * (s.card : ℝ) ≤ M * (c0 * (1 + T)) ^ N :=
          mul_le_mul_of_nonneg_left (hcard.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h2R N)) hM0
      _ = M * c0 ^ N * (1 + T) ^ N := by rw [mul_pow, mul_assoc]
  · intro x hF
    obtain ⟨γ, e, m, hm, z, hz, eq⟩ := hcov Q x Q0 (fun k k1 k2 => pol_le_of_FT_ne_zero h2 hχ hT _ hF k k1 k2)
    refine ⟨mk (sc2 E e * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ), ?_, mk (tG (aT (fun i => (m i : ℝ)) : GL (Fin N) (AdeleRingProduct E))), ?_, mk z, hz, ?_⟩
    · refine Subgroup.mem_subgroupOf.2 (Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨e, rfl⟩))
        (Subgroup.subset_closure (Or.inl ⟨γ, hME γ, rfl⟩)))
    · refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, rfl⟩
      have b : |(m i : ℝ)| ≤ R := (hm i).trans (Nat.le_ceil _)
      have b' : |m i| ≤ (R : ℤ) := by exact_mod_cast b
      exact abs_le.1 b'
    · refine Subtype.ext ?_
      show sc2 E e * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * (x : AdelicGeneralLinear E N) = _
      rw [mul_assoc, eq]
      rfl
end TwistedTraceFormula.C
