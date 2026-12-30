import Gln.AnabelianGeometry.SectionConjecture.RiemannRoch.FirstConsequences
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRochSpace.DimensionDifferenceBound

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.RiemannRochCurve
open scoped IntermediateField Classical Polynomial
open AlgebraicCurve Module

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_poleDivisor [IsCurveOver k F] (t : F) : ∃ A : Divisor k F, ∀ v, A v = max 0 (-v.ord t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨0, fun v => by simp⟩
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := k) t ht
  exact ⟨D.mapRange (fun n => max 0 (-n)) (by simp), fun v => by simp [hD]⟩

theorem mem_lSpace_pole {t : F} {A : Divisor k F} (hA : ∀ v, A v = max 0 (-v.ord t)) : t ∈ AlgebraicCurve.LSpace A :=
  mem_lSpace_iff_ord.2 (Or.inr fun v => by rw [hA]; omega)

theorem mul_mem_lSpace {D E : Divisor k F} {x y : F} (hx : x ∈ AlgebraicCurve.LSpace D) (hy : y ∈ AlgebraicCurve.LSpace E) :
    x * y ∈ AlgebraicCurve.LSpace (D + E) := fun v => by
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hx v) (hy v)

theorem pow_mem_lSpace {D : Divisor k F} {x : F} (hx : x ∈ AlgebraicCurve.LSpace D) (n : ℕ) :
    x ^ n ∈ AlgebraicCurve.LSpace (n • D) := by
  induction n with
  | zero => simpa using one_mem_lSpace_zero
  | succ n ih => rw [pow_succ, succ_nsmul]; exact mul_mem_lSpace ih hx

theorem aeval_mem (v : AlgebraicCurve.Place k F) {s : F} (hs : s ∈ v.toValuationSubring) (p : k[X]) :
    Polynomial.aeval s p ∈ v.toValuationSubring := by
  rw [Polynomial.aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (v.algebraMap_mem' _) (pow_mem hs _)

theorem coeff_eq_zero {t : F} (ht : t ≠ 0) {A D : Divisor k F} (hA : ∀ v, A v = max 0 (-v.ord t)) {ι : Type} [Fintype ι] (f : ι → F)
    (hf : ∀ i, f i ∈ AlgebraicCurve.LSpace (D + A))
    (hind : ∀ c : ι → k, ∑ i, c i • f i ∈ AlgebraicCurve.LSpace D → ∀ i, c i = 0) (n : ℕ) :
    ∀ p : ι → k[X], ∑ i, Polynomial.aeval t⁻¹ (p i) * f i = 0 → ∀ i, (p i).coeff n = 0 := by
  have split (p : ι → k[X]) : ∑ i, Polynomial.aeval t⁻¹ (p i) * f i =
      t⁻¹ * ∑ i, Polynomial.aeval t⁻¹ (p i).divX * f i + ∑ i, (p i).coeff 0 • f i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← (p i).X_mul_divX_add]
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.smul_def]
    ring
  have base (p : ι → k[X]) (hp : ∑ i, Polynomial.aeval t⁻¹ (p i) * f i = 0) : ∀ i, (p i).coeff 0 = 0 := by
    refine hind _ fun v => ?_
    rcases le_or_gt 0 (v.ord t) with hv | hv
    · have h1 := (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ ((p i).coeff 0) (hf i)) v
      rwa [Finsupp.add_apply, hA, max_eq_left (by omega), add_zero] at h1
    · rw [split, add_comm, add_eq_zero_iff_eq_neg] at hp
      have hs : t⁻¹ ∈ v.toValuationSubring := (mem_iff_ord v).2 (Or.inr (by rw [v.ord_inv]; omega))
      have h1 : v.adicValuation (∑ i, Polynomial.aeval t⁻¹ (p i).divX * f i) ≤ WithZero.exp ((D + A) v) :=
        Valuation.map_sum_le _ fun i _ => by
          rw [map_mul]
          exact (mul_le_mul' (v.adicValuation_le_one_of_mem (aeval_mem v hs _)) (hf i v)).trans (one_mul _).le
      rw [hp, Valuation.map_neg, map_mul, v.adicValuation_eq_exp_neg_ord (inv_ne_zero ht), v.ord_inv]
      refine (mul_le_mul' le_rfl h1).trans ?_
      rw [← WithZero.exp_add, WithZero.exp_le_exp, Finsupp.add_apply, hA]
      omega
  induction n with
  | zero => exact base
  | succ n ih =>
    intro p hp i
    have h0 := base p hp
    rw [split] at hp
    simp only [h0, zero_smul, Finset.sum_const_zero, add_zero, mul_eq_zero, inv_eq_zero, ht, false_or] at hp
    rw [← Polynomial.coeff_divX]
    exact ih _ hp i

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem card_le_finrank {t : F} (ht : t ≠ 0) [FiniteDimensional k⟮t⟯ F] {A D : Divisor k F} (hA : ∀ v, A v = max 0 (-v.ord t))
    {ι : Type} [Fintype ι] (f : ι → F) (hf : ∀ i, f i ∈ AlgebraicCurve.LSpace (D + A))
    (hind : ∀ c : ι → k, ∑ i, c i • f i ∈ AlgebraicCurve.LSpace D → ∀ i, c i = 0) : Fintype.card ι ≤ finrank k⟮t⟯ F := by
  have h1 : LinearIndependent (Algebra.adjoin k {t⁻¹}) f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hp (i) : ∃ p : k[X], Polynomial.aeval t⁻¹ p = (a i : F) := by
      have := (a i).2
      generalize (a i : F) = x at this
      rwa [Algebra.adjoin_singleton_eq_range_aeval] at this
    choose p hp using hp
    have h0 : p i = 0 := Polynomial.ext fun n => coeff_eq_zero ht hA f hf hind n p (by simp only [hp]; exact ha) i
    exact Subtype.ext (by rw [← hp, h0, map_zero]; rfl)
  have h2 : LinearIndependent k⟮t⁻¹⟯ f := (LinearIndependent.iff_fractionRing _ _).1 h1
  have he : k⟮t⁻¹⟯ = k⟮t⟯ := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
    · exact inv_mem (IntermediateField.mem_adjoin_simple_self k t)
    · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k t⁻¹)
  rw [he] at h2
  exact h2.fintype_card_le_finrank

variable [IsAlgClosed k] [Algebra.EssFiniteType k F] [IsCurveOver k F]

theorem finrank_le_degree (h : RiemannRochHypotheses) {t : F} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ F] {A : Divisor k F}
    (hA : ∀ v, A v = max 0 (-v.ord t)) : (finrank k⟮t⟯ F : ℤ) ≤ Divisor.degree A := by
  have hA0 : 0 ≤ A := fun v => by simp [hA]
  let u := finBasis k⟮t⟯ F
  choose B hB using fun i => exists_poleDivisor (k := k) (u i)
  have hB0 (i) : 0 ≤ B i := fun v => by simp [hB]
  let C : Divisor k F := ∑ i, B i
  have hu (i) : u i ∈ AlgebraicCurve.LSpace C :=
    lSpace_mono (Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_univ i)) (mem_lSpace_pole (hB i))
  let m := ell C
  let T : k⟮t⟯ := IntermediateField.AdjoinSimple.gen k t
  have hT : LinearIndependent k fun j : Fin (m + 1) => T ^ (j : ℕ) := by
    have hT' : Transcendental k T := fun hT => ht (by simpa [T] using hT.algebraMap (A := F))
    have h1 := (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval T).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hT'))
    have h2 := h1.comp (fun j : Fin (m + 1) => (j : ℕ)) Fin.val_injective
    convert h2 using 1
    ext j
    simp
  have hli := linearIndependent_smul hT u.linearIndependent
  have hmem (q : Fin (m + 1) × Fin (finrank k⟮t⟯ F)) : T ^ (q.1 : ℕ) • u q.2 ∈ AlgebraicCurve.LSpace (m • A + C) := by
    have : T ^ (q.1 : ℕ) • u q.2 = t ^ (q.1 : ℕ) * u q.2 := by simp [Algebra.smul_def, T]
    rw [this]
    exact mul_mem_lSpace (lSpace_mono (nsmul_le_nsmul_left hA0 (Nat.lt_succ_iff.1 q.1.2)) (pow_mem_lSpace (mem_lSpace_pole hA) _)) (hu _)
  have := finite_lSpace h (m • A + C)
  have hli' : LinearIndependent k fun q => (⟨_, hmem q⟩ : AlgebraicCurve.LSpace (m • A + C)) :=
    LinearIndependent.of_comp (Submodule.subtype _) hli
  have h1 := hli'.fintype_card_le_finrank
  have h2 := ell_sub_ell_le_degree_sub_degree (D₁ := C) (D₂ := m • A + C) (le_add_of_nonneg_left (nsmul_nonneg hA0 m))
  simp only [Fintype.card_prod, Fintype.card_fin] at h1
  rw [map_add, map_nsmul, nsmul_eq_mul] at h2
  have h3 : 0 < finrank k⟮t⟯ F := finrank_pos
  have h4 : ((m : ℤ) + 1) * finrank k⟮t⟯ F ≤ ell (m • A + C) := by exact_mod_cast h1
  have h5 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have h6 : (ell C : ℤ) = m := rfl
  by_contra hlt
  have h7 : Divisor.degree A + 1 ≤ finrank k⟮t⟯ F := by omega
  have h8 : (0 : ℤ) < finrank k⟮t⟯ F := by exact_mod_cast h3
  nlinarith [mul_le_mul_of_nonneg_left h7 h5]

theorem degree_poleDivisor (h : RiemannRochHypotheses) {t : F} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ F] {A : Divisor k F}
    (hA : ∀ v, A v = max 0 (-v.ord t)) : Divisor.degree A = finrank k⟮t⟯ F := by
  have hle := finrank_le_degree h ht hA
  refine le_antisymm ?_ hle
  have hA0 : 0 ≤ A := fun v => by simp [hA]
  have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ isAlgebraic_zero)
  have h8 : (0 : ℤ) < finrank k⟮t⟯ F := by exact_mod_cast finrank_pos
  let D : Divisor k F := (2 * AlgebraicCurve.genus k F) • A
  have hD : 2 * (AlgebraicCurve.genus k F : ℤ) - 1 ≤ Divisor.degree D := by
    rw [map_nsmul, nsmul_eq_mul]
    push_cast
    nlinarith [Int.natCast_nonneg (AlgebraicCurve.genus k F)]
  have h1 := ell_large h D hD
  have h2 := ell_large h (D + A) (by rw [map_add]; omega)
  rw [map_add] at h2
  have := finite_lSpace h (D + A)
  have := finite_lSpace h D
  obtain ⟨U, hU, hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (lSpace_mono (le_add_of_nonneg_right hA0) : AlgebraicCurve.LSpace D ≤ AlgebraicCurve.LSpace (D + A))
  have hUle : U ≤ AlgebraicCurve.LSpace (D + A) := hsup ▸ le_sup_right
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hUle
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (AlgebraicCurve.LSpace D) U
  rw [hsup, hU.eq_bot, finrank_bot] at h3
  let b := finBasis k U
  have h4 := card_le_finrank (D := D) ht0 hA (fun i => (b i : F)) (fun i => hUle (b i).2) fun c hc => by
    have h0 := Submodule.disjoint_def.1 hU _ hc (Submodule.sum_mem _ fun i _ => U.smul_mem _ (b i).2)
    exact Fintype.linearIndependent_iff.1 b.linearIndependent c (Subtype.ext (by simpa using h0))
  rw [Fintype.card_fin] at h4
  unfold ell at h1 h2
  omega

end SectionsAndComplements.FunctionField₂.RiemannRochCurve
