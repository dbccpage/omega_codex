import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionRationality.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.FiniteOfFinitelyGenerated

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

theorem top_fg_of_fg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω}
    (hF : F.FG) : (⊤ : IntermediateField K F).FG := by
  obtain ⟨t, ht⟩ := hF
  have htF : ∀ x ∈ (t : Set Ω), x ∈ F := fun x hx => ht ▸ IntermediateField.subset_adjoin K _ hx
  refine IntermediateField.fg_def.2 ⟨Subtype.val ⁻¹' (t : Set Ω),
    t.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  have : Subtype.val '' (Subtype.val ⁻¹' (t : Set Ω) : Set F) = (t : Set Ω) := by
    rw [Set.image_preimage_eq_inter_range, Set.inter_eq_left]
    intro x hx
    exact ⟨⟨x, htF x hx⟩, rfl⟩
  rw [this, ht]

theorem algebraicElementsBoundedDegree_holds : AlgebraicElementsBoundedDegree := by
  intro K Ω _ _ _ F hF
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K F
  set L : IntermediateField K F := IntermediateField.adjoin K (Set.range ((↑) : s → F)) with hLdef
  have halgL : Algebra.IsAlgebraic L F := hs.isAlgebraic_field
  have hfinL : FiniteDimensional L F :=
    PadicSections.G.FiniteOfFinitelyGenerated.fin_of_fg (K := K) (F := L) (M := F) (top_fg_of_fg hF) halgL
  refine ⟨Module.finrank L F, fun a ha halg => ?_⟩
  set δ := Module.finrank L F with hδ
  set a' : F := ⟨a, ha⟩ with ha'
  have halg' : IsAlgebraic K a' := (isAlgebraic_algHom_iff F.val Subtype.val_injective).1 halg
  have hdep : ¬ LinearIndependent L (fun i : Fin (δ + 1) => a' ^ (i : ℕ)) := fun hli => by
    have := hli.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  set A := Algebra.adjoin K (Set.range ((↑) : s → F)) with hA
  have hdiv : ∀ i, ∃ r ∈ A, ∃ d ∈ A, d ≠ 0 ∧ (g i : F) * d = r := by
    intro i
    obtain ⟨r, hr, d, hd, he⟩ := IntermediateField.mem_adjoin_iff_div.1 (g i).2
    by_cases hd0 : d = 0
    · refine ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, ?_⟩
      rw [he, hd0, div_zero, zero_mul]
    · exact ⟨r, hr, d, hd, hd0, by rw [he, div_mul_cancel₀ _ hd0]⟩
  choose r hr d hd hd0 hgd using hdiv
  set D := ∏ i, d i with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd0 i
  have hh : ∀ i, (g i : F) * D ∈ A := by
    intro i
    rw [hD, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i), ← mul_assoc, hgd]
    exact A.mul_mem (hr i) (A.prod_mem fun j _ => hd j)
  have hrange : ∀ i, ∃ P : MvPolynomial s K, MvPolynomial.aeval ((↑) : s → F) P = (g i : F) * D := by
    intro i
    have := hh i
    rw [hA, Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP⟩
  choose P hP using hrange
  have hsum : ∑ i, (g i : F) * D * a' ^ (i : ℕ) = 0 := by
    have e : ∀ i, (g i : F) * D * a' ^ (i : ℕ) = D * (g i • a' ^ (i : ℕ)) := by
      intro i; rw [Algebra.smul_def]; simp only [IntermediateField.algebraMap_apply]; ring
    simp only [e, ← Finset.mul_sum, hg, mul_zero]
  have hP0 : P i₀ ≠ 0 := by
    intro h0
    have := hP i₀
    rw [h0, map_zero] at this
    exact mul_ne_zero (fun h1 => hi₀ (Subtype.ext h1)) hD0 this.symm
  set S : IntermediateField K F := IntermediateField.adjoin K {a'} with hSdef
  have : FiniteDimensional K S := IntermediateField.adjoin.finiteDimensional halg'.isIntegral
  have hind : AlgebraicIndependent S ((↑) : s → F) := hs.1.extendScalars S
  set aS : S := ⟨a', IntermediateField.mem_adjoin_simple_self K a'⟩ with haS
  set Q : MvPolynomial s S := ∑ i : Fin (δ + 1),
    MvPolynomial.C (aS ^ (i : ℕ)) * MvPolynomial.map (algebraMap K S) (P i) with hQdef
  have hQ : MvPolynomial.aeval ((↑) : s → F) Q = 0 := by
    rw [hQdef, map_sum]
    simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_map_algebraMap, hP]
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [haS]
    ring
  have hQ0 : Q = 0 := hind (by rw [hQ, map_zero])
  obtain ⟨μ, hμ⟩ := CompatibilityTheory.MvPolynomial.ne_zero_iff.1 hP0
  have hcoef : ∑ i : Fin (δ + 1), aS ^ (i : ℕ) * algebraMap K S (MvPolynomial.coeff μ (P i)) = 0 := by
    have := congrArg (MvPolynomial.coeff μ) hQ0
    rw [hQdef, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_zero] at this
    simp only [CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_map] at this
    exact this
  set q : K[X] := ∑ i : Fin (δ + 1), C (MvPolynomial.coeff μ (P i)) * X ^ (i : ℕ) with hqdef
  have hqc : q.coeff i₀ = MvPolynomial.coeff μ (P i₀) := by
    rw [hqdef, Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
    · simp
    · intro b _ hb
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro h; exact hb (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hq0 : q ≠ 0 := fun h0 => hμ (by rw [← hqc, h0, Polynomial.coeff_zero])
  have hqa : Polynomial.aeval a q = 0 := by
    have := congrArg (fun z : S => ((z : F) : Ω)) hcoef
    simp only [ZeroMemClass.coe_zero] at this
    rw [← this, hqdef, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_comm]
  have hdeg : q.natDegree ≤ δ := by
    rw [hqdef]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.lt_succ_iff.1 i.2
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K a hq0 hqa)).trans hdeg

end PadicSections.G.Mv
