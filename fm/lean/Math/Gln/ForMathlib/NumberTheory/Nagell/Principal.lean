import Gln.ForMathlib.NumberTheory.Nagell.IdealSums
import Gln.ForMathlib.NumberTheory.Nagell.Lattice
import Gln.ForMathlib.NumberTheory.Nagell.Cone

open NumberField Module

namespace Science.Nagell

open Science.HeckeCharacters (idealsUpTo)

open mixedEmbedding in
private theorem norm_mixedEmbedding_eq_absNorm {K : Type*} [Field K] [NumberField K] (a : 𝓞 K) :
    mixedEmbedding.norm (mixedEmbedding K a) = Ideal.absNorm (Ideal.span {a}) := by
  rw [norm_eq_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs]
  push_cast
  rfl

open scoped Classical nonZeroDivisors in
open mixedEmbedding in
private theorem tsum_idealLattice_eq {K : Type*} [Field K] [NumberField K] (J : (Ideal (𝓞 K))⁰) (y : ℝ)
    (w : ℝ → ℝ) (hw : ∀ u, u = 0 ∨ y < u → w u = 0) (ψ : mixedSpace K → ℝ)
    (hψ : ∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 → HasSum (fun u : (𝓞 K)ˣ => ψ (u • x)) 1)
    (hs : Summable fun v : idealLattice K (FractionalIdeal.mk0 K J) => w (mixedEmbedding.norm (v : mixedSpace K)) * ψ v) :
    ∑' v : idealLattice K (FractionalIdeal.mk0 K J), w (mixedEmbedding.norm (v : mixedSpace K)) * ψ v =
      ∑ I ∈ (idealsUpTo K y).filter (fun I => I.IsPrincipal ∧ (J : Ideal (𝓞 K)) ∣ I), w (Ideal.absNorm I) := by
  set T := (idealsUpTo K y).filter (fun I => I.IsPrincipal ∧ (J : Ideal (𝓞 K)) ∣ I) with hT
  have hgen : ∀ I : T, ∃ a : 𝓞 K, Ideal.span {a} = I := fun I =>
    let ⟨a, ha⟩ := (Finset.mem_filter.1 I.2).2.1
    ⟨a, ha.symm⟩
  choose α hα using hgen
  have hα0 : ∀ I, α I ≠ 0 := fun I h =>
    (mem_idealsUpTo_iff.1 (Finset.mem_filter.1 I.2).1).1 (by rw [← hα I, h]; simp)
  have hmem : ∀ a : 𝓞 K, mixedEmbedding K a ∈ idealLattice K (FractionalIdeal.mk0 K J) ↔ a ∈ (J : Ideal (𝓞 K)) := by
    intro a
    rw [mem_idealLattice, FractionalIdeal.coe_mk0]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, h⟩
      have : b = a := RingOfIntegers.coe_injective (mixedEmbedding_injective K h)
      exact this ▸ hb
    · exact fun h => ⟨a, ⟨a, h, rfl⟩, rfl⟩
  have hsp : ∀ (I : T) (u : (𝓞 K)ˣ), Ideal.span {(u : 𝓞 K) * α I} = I := fun I u => by
    rw [Ideal.span_singleton_mul_left_unit u.isUnit, hα]
  let i : T × (𝓞 K)ˣ → idealLattice K (FractionalIdeal.mk0 K J) := fun p =>
    ⟨mixedEmbedding K ((p.2 : 𝓞 K) * α p.1 : 𝓞 K), (hmem _).2 (by
      rw [← Ideal.span_singleton_le_iff_mem, hsp]
      exact Ideal.le_of_dvd (Finset.mem_filter.1 p.1.2).2.2)⟩
  have hi : Function.Injective i := by
    rintro ⟨I, u⟩ ⟨I', u'⟩ h
    have h1 : (u : 𝓞 K) * α I = u' * α I' :=
      RingOfIntegers.coe_injective (mixedEmbedding_injective K (congrArg Subtype.val h))
    obtain rfl : I = I' := Subtype.ext (by rw [← hsp I u, h1, hsp])
    rw [Units.ext (mul_right_cancel₀ (hα0 I) h1)]
  have hsupp : Function.support (fun v : idealLattice K (FractionalIdeal.mk0 K J) =>
      w (mixedEmbedding.norm (v : mixedSpace K)) * ψ v) ⊆ Set.range i := by
    rintro ⟨v, hv⟩ hne
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := (mem_idealLattice K _).1 hv
    have hw' : w (Ideal.absNorm (Ideal.span {a})) ≠ 0 := by
      rw [← norm_mixedEmbedding_eq_absNorm]
      exact left_ne_zero_of_mul hne
    have hI : Ideal.span {a} ∈ T := by
      refine Finset.mem_filter.2 ⟨mem_idealsUpTo_iff.2 ⟨fun h => hw' (hw _ (Or.inl (by simp [h]))), ?_⟩, ⟨a, rfl⟩, ?_⟩
      · exact not_lt.1 fun h => hw' (hw _ (Or.inr h))
      · exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 ha)
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 (hα ⟨_, hI⟩)
    refine ⟨(⟨_, hI⟩, u), Subtype.ext ?_⟩
    change mixedEmbedding K ((u : 𝓞 K) * α ⟨_, hI⟩ : 𝓞 K) = _
    rw [mul_comm, hu]
    rfl
  rw [← hi.tsum_eq hsupp]
  refine (Summable.tsum_prod (hs.comp_injective hi)).trans ?_
  rw [tsum_fintype, ← Finset.sum_coe_sort T]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hn : mixedEmbedding.norm (mixedEmbedding K (α I)) ≠ 0 := by
    rw [norm_mixedEmbedding_eq_absNorm, Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hα0 I
  have := ((hψ _ hn).mul_left (w (Ideal.absNorm (I : Ideal (𝓞 K))))).tsum_eq
  rw [mul_one] at this
  rw [← this]
  refine tsum_congr fun u => ?_
  change w (mixedEmbedding.norm (mixedEmbedding K ((u : 𝓞 K) * α I : 𝓞 K))) *
    ψ (mixedEmbedding K ((u : 𝓞 K) * α I : 𝓞 K)) = _
  rw [norm_mixedEmbedding_eq_absNorm, hsp, unitSMul_smul, ← map_mul]
  rfl

open scoped Classical in
theorem sum_principal (K : Type*) [Field K] [NumberField K] (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥)
    (W : ℝ → ℝ) (hW : ContDiff ℝ 1 W) (h0 : ∀ u, u ≤ 1 / 2 ∨ 1 ≤ u → W u = 0) :
    ∃ c C : ℝ, ∀ y : ℝ, 1 ≤ y →
      |∑ I ∈ (idealsUpTo K y).filter (fun I => I.IsPrincipal ∧ J ∣ I), W (Ideal.absNorm I / y) - c * y| ≤
        C * y ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_partition K
  obtain ⟨A, R, hA, hR⟩ := h3 W hW h0
  let J' : nonZeroDivisors (Ideal (𝓞 K)) := ⟨J, mem_nonZeroDivisors_iff_ne_zero.2 hJ⟩
  obtain ⟨c, C, h⟩ := lattice_sum (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J')) _ hA hR
  refine ⟨c, C, fun y hy => ?_⟩
  have y0 : 0 < y := by linarith
  have n0 : finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  set t := y ^ (finrank ℚ K : ℝ)⁻¹ with ht
  have t1 : 1 ≤ t := Real.one_le_rpow hy (by positivity)
  have t0 : 0 < t := by linarith
  have tn : t ^ finrank ℚ K = y := Real.rpow_inv_natCast_pow y0.le n0
  have e : ∀ x : mixedEmbedding.mixedSpace K, W (mixedEmbedding.norm (t⁻¹ • x)) * ψ (t⁻¹ • x) =
      W (mixedEmbedding.norm x / y) * ψ x := fun x => by
    rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.2 t0), inv_pow, tn, ← div_eq_inv_mul]
    by_cases hx : mixedEmbedding.norm x = 0
    · rw [hx, h0 _ (Or.inl (by norm_num)), zero_mul, zero_mul]
    · rw [h1 _ _ (inv_pos.2 t0).ne' hx]
  have h' := h t t1
  simp only [e] at h'
  rw [mixedEmbedding.finrank, tn, tsum_idealLattice_eq J' y (fun u => W (u / y)) ?_ ψ h2 ?_] at h'
  · rw [Real.rpow_sub y0, Real.rpow_one, ← mul_div_assoc]
    exact h'
  · rintro u (rfl | hu)
    · exact h0 _ (Or.inl (by norm_num))
    · exact h0 _ (Or.inr ((one_le_div y0).2 hu.le))
  · refine summable_of_hasFiniteSupport (((CocompactLattice.finite_inter_of_isBounded
      (L := (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J')).toAddSubgroup) (inferInstanceAs (DiscreteTopology
        (mixedEmbedding.idealLattice K _))) (Metric.isBounded_closedBall (x := 0) (r := t * R))).preimage
        Subtype.val_injective.injOn).subset fun v hv => ⟨mem_closedBall_zero_iff.2 ?_, v.2⟩)
    by_contra hc'
    refine hv ((e _).symm.trans (hR _ ?_))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg t0.le, ← div_eq_inv_mul, lt_div_iff₀ t0]
    linarith [not_le.1 hc']

end Science.Nagell
