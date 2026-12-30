import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.Separation

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise

theorem finsum_eq_finsum_quotient_finsum {G A : Type} [Group G] [Finite G] [AddCommMonoid A] (J : Subgroup G) (φ : G → A) :
    ∑ᶠ g, φ g = ∑ᶠ q : G ⧸ J, ∑ᶠ j : J, φ (q.out * j) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (G ⧸ J)
  simp only [finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective (fun p : (G ⧸ J) × J => p.1.out * p.2) ⟨?_, fun g => ?_⟩ _ _ fun _ => rfl
  · rintro ⟨q, j⟩ ⟨q', j'⟩ h
    have h1 : q = q' := by
      have := congrArg (QuotientGroup.mk (s := J)) h
      simpa using this
    subst h1
    simpa using h
  · obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J g
    exact ⟨(g, j⁻¹), by simp [hj]⟩

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

theorem finsum_apply_mul_eq_finsum_quotient (H N : Subgroup (L ≃ₐ[F] L)) {e w : L} (he : ∑ᶠ j : (H ⊓ N :), j.1 e = 1) (hw : ∀ s ∈ H ⊓ N, s w = w) :
    ∑ᶠ h : H, h.1 (e * w) = ∑ᶠ q : H ⧸ N.subgroupOf H, q.out.1 w := by
  classical
  rw [finsum_eq_finsum_quotient_finsum (N.subgroupOf H)]
  refine finsum_congr fun q => ?_
  have h1 : ∑ j : N.subgroupOf H, j.1.1 e = 1 := by
    rw [← he, finsum_eq_sum_of_fintype]
    exact Fintype.sum_equiv ⟨fun j => ⟨j.1.1, j.1.2, j.2⟩, fun j => ⟨⟨j.1, j.2.1⟩, j.2.2⟩, fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  rw [finsum_eq_sum_of_fintype]
  conv_rhs => rw [← one_mul w, ← h1, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply, map_mul j.1.1, hw j.1.1 ⟨j.1.2, j.2⟩]

variable [IsGalois F L]
theorem trace_eq_finsum_fixingSubgroup (M : IntermediateField F L) (x : L) : (Algebra.trace M L x : L) = ∑ᶠ n : M.fixingSubgroup, n.1 x := by
  classical
  rw [finsum_eq_sum_of_fintype]
  refine (trace_eq_sum_automorphisms (K := M) x).trans ?_
  exact (Fintype.sum_equiv M.fixingSubgroupEquiv.toEquiv _ _ fun _ => rfl).symm

theorem exists_finsum_apply_eq_one (J : Subgroup (L ≃ₐ[F] L)) : ∃ e : L, ∑ᶠ j : J, j.1 e = 1 := by
  obtain ⟨e, he⟩ := Algebra.trace_surjective (fixedField J) L 1
  have h := trace_eq_finsum_fixingSubgroup (fixedField J) e
  rw [he, fixingSubgroup_fixedField] at h
  exact ⟨e, h.symm⟩

theorem valuation_finsum_cosets_le_one_key {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {I : Subgroup (L ≃ₐ[F] L)} (hI : ∀ s, s ∈ I ↔ ∀ x, v x ≤ 1 → v (s x - x) < 1)
    (M : IntermediateField F L) (y : M) (hy : ∀ b : M, (∀ s : L ≃ₐ[F] L, v (s b) ≤ 1) → v (algebraMap F L (Algebra.trace F M (b * y))) ≤ 1)
    {z : L} (hz : v z ≤ 1) (hf : ∀ s ∈ I ⊓ M.fixingSubgroup, s z = z) : v (∑ᶠ q : I ⧸ M.fixingSubgroup.subgroupOf I, q.out.1 (y * z)) ≤ 1 := by
  classical
  obtain ⟨e, he⟩ := exists_finsum_apply_eq_one (I ⊓ M.fixingSubgroup)
  have hT : ∀ T : Finset (L ≃ₐ[F] L), ∃ φ : (L ≃ₐ[F] L) → L, (∀ s ∈ I, φ s = 1) ∧ (∀ t ∈ T, t ∉ I → φ t = 0) ∧
      ∀ w ∈ conjugateIntegralSubring v F, (∀ s ∈ I ⊓ M.fixingSubgroup, s w = w) → v (∑ s, φ s * s (y * (e * w))) ≤ 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1, fun _ _ => rfl, by simp, fun w hw hw' => ?_⟩
      simp only [Pi.one_apply, one_mul]
      rw [← trace_eq_sum_automorphisms, ← Algebra.trace_trace (S := M), show (y : L) * (e * w) = y • (e * w) from rfl, map_smul, smul_eq_mul, mul_comm]
      refine hy _ ((mem_conjugateIntegralSubring v).1 ?_)
      rw [inf_comm] at he hw'
      rw [trace_eq_finsum_fixingSubgroup, finsum_apply_mul_eq_finsum_quotient _ I he hw', finsum_eq_sum_of_fintype]
      exact sum_mem fun q _ => algEquiv_apply_mem_separation_set v hw _
    | insert t T _ ih =>
      obtain ⟨φ, h1, h2, h3⟩ := ih
      by_cases ht : t ∈ I
      · refine ⟨φ, h1, fun s hs hs' => h2 s ((Finset.mem_insert.1 hs).resolve_left ?_) hs', h3⟩
        rintro rfl; exact hs' ht
      obtain ⟨n, a, c, g1, g2, g3⟩ := exists_separating_sum_eq_zero_and_eq_one v hI ht
      refine ⟨fun s => φ s * ∑ j ∈ Finset.range n, a j * s (c j), fun s hs => ?_, fun s hs hs' => ?_, fun w hw hw' => ?_⟩
      · simp only [h1 s hs, one_mul, (g1 _).2.2 s hs, g3]
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · simp [g2]
        · simp [h2 s hs hs']
      · simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine v.map_sum_le fun j _ => ?_
        have h := mul_le_one' (g1 j).1 (h3 _ (mul_mem (g1 j).2.1 hw) fun s hs => by rw [map_mul, hw' s hs, (g1 j).2.2 s hs.1])
        rw [← map_mul, Finset.mul_sum] at h
        convert h using 3
        simp only [map_mul]; ring
  obtain ⟨φ, h1, h2, h3⟩ := hT Finset.univ
  obtain ⟨s, s1, s2, s3⟩ := exists_fixed_mul_mem_conjugateIntegralSubring v hI hz
  have hw : ∀ t ∈ I ⊓ M.fixingSubgroup, t (z * s) = z * s := fun t ht => by rw [map_mul, hf t ht, s3 t ht.1]
  have h := h3 _ s2 hw
  have h4 : ∑ t, φ t * t (y * (e * (z * s))) = (∑ᶠ i : I, i.1 (e * (y * z))) * s := by
    rw [finsum_eq_sum_of_fintype, Finset.sum_mul, ← Finset.sum_filter_of_ne (p := (· ∈ I)), Finset.sum_subtype (p := (· ∈ I)) _ (by simp)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [h1 _ i.2, map_mul, s3 _ i.2]; ring
    · intro t _ ht
      by_contra hc
      simp [h2 t (Finset.mem_univ _) hc] at ht
  rwa [h4, map_mul, s1, mul_one, finsum_apply_mul_eq_finsum_quotient _ _ he fun t ht => by rw [map_mul, hf t ht, (mem_fixingSubgroup_iff _ _).1 ht.2 _ y.2]] at h
end

theorem traceDualSize_holds : TraceDualSize := by
  intro F L Γ _ _ _ _ _ _ v I M y hI hy
  classical
  refine ⟨fun h => ?_, fun x ϖ hx hϖ => ?_⟩
  · have k := valuation_finsum_cosets_le_one_key v hI M y hy (z := 1) (by simp) (by simp)
    rw [Subgroup.subgroupOf_eq_top.2 h] at k
    have := QuotientGroup.subsingleton_quotient_top (G := I)
    rw [finsum_eq_single _ ((1 : I) : I ⧸ ⊤) fun q hq => absurd (Subsingleton.elim _ _) hq, mul_one,
      (mem_fixingSubgroup_iff _ _).1 (h (Subtype.prop _)) _ y.2] at k
    exact k
  · by_contra hc
    rw [not_lt, ← map_mul] at hc
    have hx0 : x ≠ 0 := by
      rintro rfl
      simpa using hx.2
    have h0 : y * algebraMap F L ϖ ≠ 0 := fun h => by simp [h, hx0] at hc
    have hy0 := left_ne_zero_of_mul h0
    have hp0 := right_ne_zero_of_mul h0
    have k := valuation_finsum_cosets_le_one_key v hI M y hy (z := x / (y * algebraMap F L ϖ))
      (by rw [map_div₀]; exact div_le_one_of_le₀ hc zero_le) fun s hs => by
        rw [map_div₀, map_mul, AlgEquiv.commutes, (mem_fixingSubgroup_iff _ _).1 hs.2 _ y.2]
        exact congrArg (· / _) (hx.1 s hs)
    have h2 := hx.2
    rw [finsum_eq_sum_of_fintype] at k h2
    have h3 : y * (x / (y * algebraMap F L ϖ)) = x / algebraMap F L ϖ := by field_simp
    simp only [h3, map_div₀, AlgEquiv.commutes, ← Finset.sum_div] at k
    simp only [AlgEquiv.smul_def] at h2
    rw [h2, map_one, div_le_one₀ (zero_lt_iff.2 (by simpa using hp0))] at k
    exact absurd hϖ (not_lt.2 k)
end ProPGrothendieck.SenTheoryCharts
