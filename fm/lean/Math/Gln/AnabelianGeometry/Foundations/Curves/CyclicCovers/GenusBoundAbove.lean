import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.VanishingRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero

namespace PadicSections
namespace G

open B

section
variable {k E : Type} [Field k] [Field E] [Algebra k E]

private theorem inL_of_isDivOf_of_neg_le {f : E} {Df D : HDiv k E} (hf : IsDivOf k E f Df)
    (h : ∀ V, -(D V) ≤ Df V) : InL D f := by
  intro V t ht
  rw [hf V t ht]
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le (h V)

private theorem isDivOf_mul_add₁₄ {f g : E} {A B : HDiv k E} (hf : IsDivOf k E f A)
    (hg : IsDivOf k E g B) : IsDivOf k E (f * g) (A + B) := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

private theorem isDivOf_pow_smul₂ {f : E} {A : HDiv k E} (hf : IsDivOf k E f A) (n : ℕ) :
    IsDivOf k E (f ^ n) ((n : ℤ) • A) := by
  intro V t ht
  rw [map_pow, hf V t ht, Finsupp.smul_apply, smul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

private theorem LSp_eq_bot_of_deg_neg [IsAlgClosed k] (hE : IsFunField k E) {X : HDiv k E}
    (hX : X.deg < 0) : LSp X = ⊥ := by
  have hb := PadicSections.V.CBaseT_base k E hE
  rw [LSp, Submodule.span_eq_bot]
  intro f hf
  by_contra h0
  obtain ⟨Df, hDf⟩ := hb.2.2.1 f h0
  have hd0 : Df.deg = 0 := principalDivisorDegreeZeroAlgClosed_holds k E hE Df ⟨f, h0, hDf⟩
  have hpos : (0 : HDiv k E) ≤ Df + X := by
    refine Finsupp.le_def.2 fun V => ?_
    obtain ⟨t, ht⟩ := hb.2.1 V
    have h1 := hf V t ht
    rw [hDf V t ht] at h1
    have := (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1).1 h1
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have := deg_nonneg_of_effective hb.2.2.2.2.2.1 hpos
  rw [divisor_deg_add₂] at this
  omega

private theorem deg_canonical_eq_of_riemannRoch {g : ℤ} {Kd : HDiv k E} (h : ∀ D : HDiv k E, FiniteDimensional k (LSp D) ∧
    (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (Kd - D)) = D.deg + 1 - g) :
    Kd.deg = 2 * g - 2 := by
  have h0 := (h 0).2
  have h1 := (h Kd).2
  rw [sub_zero, divisor_deg_zero] at h0
  rw [sub_self] at h1
  omega

private theorem linearIndependent_pow_of_transcendental₄ {z : E} (hz : Transcendental k z) (r : ℕ) :
    LinearIndependent k (fun i : Fin (r + 1) => z ^ (i : ℕ)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  simp_rw [Algebra.smul_def, ← Polynomial.aeval_monomial, ← map_sum] at hg
  have h0 := (transcendental_iff_injective.1 hz) (hg.trans (map_zero _).symm)
  have := congrArg (fun p => Polynomial.coeff p (i : ℕ)) h0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hj
    rw [if_neg]
    exact fun h => hj (Fin.ext h)
  · simp

private theorem functionDegree_eq_zero_of_isAlgebraic (hE : IsFunField k E) {x : E} (hx : IsAlgebraic k x) :
    FunctionFieldElementDegree k E x = 0 := by
  unfold FunctionFieldElementDegree
  apply Module.finrank_of_not_finite
  intro hfin
  have : FiniteDimensional k (IntermediateField.adjoin k ({x} : Set E)) :=
    IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : FiniteDimensional k E := Module.Finite.trans (IntermediateField.adjoin k ({x} : Set E)) E
  obtain ⟨y, hy, -⟩ := hE.2.1
  exact hy (IsAlgebraic.of_finite k y)

private theorem exists_poleDivisor_deg_eq_functionDegree [IsAlgClosed k] (hE : IsFunField k E) (hD : DegreeEqPoleDegree) {z : E}
    (hz : Transcendental k z) : ∃ (Dz P : HDiv k E), IsDivOf k E z Dz ∧ 0 ≤ P ∧
      (∀ V, -(P V) ≤ Dz V) ∧ P.deg = (FunctionFieldElementDegree k E z : ℤ) ∧ 1 ≤ FunctionFieldElementDegree k E z := by
  have hb := PadicSections.V.CBaseT_base k E hE
  have hz0 : z ≠ 0 := fun h => hz (h ▸ isAlgebraic_zero)
  obtain ⟨Dz, hDz⟩ := hb.2.2.1 z hz0
  set P : HDiv k E := (-Dz) ⊔ 0 with hPdef
  set Z : HDiv k E := Dz ⊔ 0 with hZdef
  have hPV : ∀ V, P V = max (-(Dz V)) 0 := fun V => by
    simp [hPdef, Finsupp.sup_apply]
  have hZV : ∀ V, Z V = max (Dz V) 0 := fun V => by
    simp [hZdef, Finsupp.sup_apply]
  have hP0 : 0 ≤ P := Finsupp.le_def.2 fun V => by
    rw [hPV]; simp
  have hZ0 : 0 ≤ Z := Finsupp.le_def.2 fun V => by
    rw [hZV]; simp
  have hdisj : ∀ V, Z V = 0 ∨ P V = 0 := by
    intro V; rw [hZV, hPV]; omega
  have hZP : Z - P = Dz := by
    ext V; rw [Finsupp.sub_apply, hZV, hPV]; omega
  have hzi : Transcendental k z⁻¹ := fun h => hz (IsAlgebraic.inv_iff.1 h)
  obtain ⟨Q, hQ⟩ := PadicSections.Y.exists_zero_of_transcendental₂ (K := k) hzi
  obtain ⟨t, ht⟩ := hb.2.1 Q
  have h0 := zero_lt_iff.2 (Voc_unif_ne_zero Q ht)
  have h2 : Q.1.valuation t ^ (-(Dz Q)) < Q.1.valuation t ^ (0 : ℤ) := by
    rw [zpow_zero, zpow_neg, ← hDz Q t ht, ← map_inv₀]; exact hQ
  have h3 := (zpow_right_strictAnti₀ h0 ht.1).lt_iff_gt.1 h2
  have hPne : P ≠ 0 := by
    intro h
    have := hPV Q
    rw [h] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  have hdeg0 : 0 ≤ P.deg := deg_nonneg_of_effective hb.2.2.2.2.2.1 hP0
  have hdeg1 : P.deg ≠ 0 := fun h => hPne (eq_zero_of_effective_of_deg_eq_zero hb.2.2.2.2.2.1 hP0 h)
  have hm := hD k E hE z Z P P.deg.toNat hZ0 hP0 hdisj (by omega) (by omega)
    (by rw [hZP]; exact hDz)
  refine ⟨Dz, P, hDz, hP0, fun V => ?_, ?_, ?_⟩
  · rw [hPV]; omega
  · rw [hm]; omega
  · rw [hm]; omega

end

theorem genusUpperBoundTwoFunctions_of (hD : DegreeEqPoleDegree) : GenusUpperBoundTwoFunctions := by
  intro k E _ _ _ _ hE m z w g hz hw hzw hRR
  obtain ⟨Kd, hKd⟩ := hRR
  have hbot : ∀ x : E, IsAlgebraic k x → x ∈ (⊥ : IntermediateField k E) := fun x hx =>
    IntermediateField.mem_bot.2 (hE.2.2 x hx)
  have hzt : Transcendental k z := by
    intro hza
    have hm0 : m = 0 := by rw [← hz]; exact functionDegree_eq_zero_of_isAlgebraic hE hza
    have hwa : IsAlgebraic k w := by
      by_contra hwt
      obtain ⟨_, _, _, _, _, _, h1⟩ := exists_poleDivisor_deg_eq_functionDegree hE hD hwt
      omega
    have hle : IntermediateField.adjoin k ({z, w} : Set E) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hx with rfl | hx
      · exact hbot _ hza
      · rw [Set.mem_singleton_iff.1 hx]; exact hbot _ hwa
    obtain ⟨y, hy, -⟩ := hE.2.1
    have : y ∈ (⊥ : IntermediateField k E) := hle (hzw ▸ IntermediateField.mem_top)
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 this
    exact hy (isAlgebraic_algebraMap c)
  have hwt : Transcendental k w := by
    intro hwa
    obtain ⟨_, _, _, _, _, _, h1⟩ := exists_poleDivisor_deg_eq_functionDegree hE hD hzt
    have := functionDegree_eq_zero_of_isAlgebraic hE hwa
    omega
  obtain ⟨Dz, P, hDz, hP0, hPz, hPdeg, hm1⟩ := exists_poleDivisor_deg_eq_functionDegree hE hD hzt
  obtain ⟨Dw, Q, hDw, hQ0, hQw, hQdeg, -⟩ := exists_poleDivisor_deg_eq_functionDegree hE hD hwt
  rw [hz] at hPdeg hm1
  rw [hw] at hQdeg
  set K := IntermediateField.adjoin k ({z} : Set E) with hK
  have hfr : Module.finrank K E = m := hz
  have htop : IntermediateField.adjoin K ({w} : Set E) = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      ← Set.insert_eq]
    exact hzw
  have : FiniteDimensional K E := Module.finite_of_finrank_pos (by omega)
  have hdeg : (minpoly K w).natDegree = m := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite K w), htop,
      IntermediateField.finrank_top', hfr]
  set r := (2 * g).toNat with hr
  have hr2 : 2 * g ≤ (r : ℤ) := Int.self_le_toNat _
  set D : HDiv k E := (r : ℤ) • P + ((m : ℤ) - 1) • Q with hDdef
  have hDdeg : D.deg = r * m + (m - 1) * m := by
    rw [hDdef, divisor_deg_add₂, divisor_deg_zsmul₂, divisor_deg_zsmul₂, hPdeg, hQdeg]
  have hm1' : (1 : ℤ) ≤ m := by exact_mod_cast hm1
  have hKD : LSp (Kd - D) = ⊥ := by
    apply LSp_eq_bot_of_deg_neg hE
    rw [divisor_deg_sub₂, deg_canonical_eq_of_riemannRoch hKd, hDdeg]
    nlinarith [mul_nonneg (Int.natCast_nonneg r) (sub_nonneg.2 hm1'),
      mul_nonneg (sub_nonneg.2 hm1') (Int.natCast_nonneg m)]
  have hRRD := (hKd D).2
  rw [hKD, finrank_bot, Nat.cast_zero, sub_zero] at hRRD
  let zK : K := ⟨z, IntermediateField.mem_adjoin_simple_self k z⟩
  have hb : LinearIndependent k (fun i : Fin (r + 1) => zK ^ (i : ℕ)) := by
    apply LinearIndependent.of_comp (IntermediateField.val K).toLinearMap
    convert linearIndependent_pow_of_transcendental₄ hzt r using 1
    all_goals rfl
  have hli := linearIndependent_smul hb (linearIndependent_pow (K := K) w)
  have hspan : Submodule.span k (Set.range fun p : Fin (r + 1) × Fin (minpoly K w).natDegree =>
      zK ^ (p.1 : ℕ) • w ^ (p.2 : ℕ)) ≤ LSp D := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    apply Submodule.subset_span
    have e : zK ^ (i : ℕ) • w ^ (j : ℕ) = z ^ (i : ℕ) * w ^ (j : ℕ) := by
      rw [Algebra.smul_def]; simp [zK]
    show InL D (zK ^ (i : ℕ) • w ^ (j : ℕ))
    rw [e]
    apply inL_of_isDivOf_of_neg_le (isDivOf_mul_add₁₄ (isDivOf_pow_smul₂ hDz i) (isDivOf_pow_smul₂ hDw j))
    intro V
    have hi : ((i : ℕ) : ℤ) ≤ r := by have := i.isLt; omega
    have hj : ((j : ℕ) : ℤ) ≤ (m : ℤ) - 1 := by have := j.isLt; omega
    have hPV : 0 ≤ P V := by simpa using Finsupp.le_def.1 hP0 V
    have hQV : 0 ≤ Q V := by simpa using Finsupp.le_def.1 hQ0 V
    have a1 := hPz V
    have a2 := hQw V
    simp only [hDdef, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (Int.natCast_nonneg (i : ℕ)) (by linarith : (0 : ℤ) ≤ Dz V + P V),
      mul_nonneg (Int.natCast_nonneg (j : ℕ)) (by linarith : (0 : ℤ) ≤ Dw V + Q V),
      mul_nonneg (sub_nonneg.2 hi) hPV, mul_nonneg (sub_nonneg.2 hj) hQV]
  have := (hKd D).1
  have hcount := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdeg]
    at hcount
  have hc : (((r + 1) * m : ℕ) : ℤ) ≤ (Module.finrank k (LSp D) : ℤ) := by exact_mod_cast hcount
  push_cast at hc
  rw [hDdeg] at hRRD
  nlinarith

end G
end PadicSections
