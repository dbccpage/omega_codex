import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.FreeActions.CrossedMapsVanish

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
noncomputable section
open TensorProduct AbsoluteGrothendieck.SecondMomentDistributions

variable (p : ℕ) [Fact p.Prime]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def openSubgroupIndicatorModP (H : Subgroup G) (hH : IsOpen (H : Set G)) : LocallyConstant G (ZMod p) :=
  LocallyConstant.charFn (ZMod p) ⟨H.isClosed_of_isOpen hH, hH⟩

theorem fr_sum_apply {Y ι : Type} [TopologicalSpace Y] (s : Finset ι)
    (f : ι → LocallyConstant Y (ZMod p)) (x : Y) : (∑ c ∈ s, f c) x = ∑ c ∈ s, f c x :=
  map_sum (LocallyConstant.evalₗ (ZMod p) x) f s

open scoped Classical in
theorem fr_ind_apply (H : Subgroup G) (hH : IsOpen (H : Set G)) (x : G) :
    openSubgroupIndicatorModP p H hH x = if x ∈ H then 1 else 0 := by
  show Set.indicator (H : Set G) (1 : G → ZMod p) x = _
  by_cases hx : x ∈ H <;> simp [hx]

def leftTranslationMap₃ (a : G) : C(G, G) := ⟨fun x => a • x, continuous_const_smul a⟩

theorem fr_sumQ (H : Subgroup G) (hH : IsOpen (H : Set G)) [Fintype (G ⧸ H)]
    (ν : LocallyConstant G (ZMod p) →ₗ[ZMod p] ZMod p)
    (hν : ∀ (a : G) h, ν (h.comap (leftTranslationMap₃ a)) = ν h) (φ : LocallyConstant G (ZMod p))
    (hφ : ∀ x, ∀ y ∈ H, φ (x * y) = φ x) :
    ν φ = (∑ c : G ⧸ H, φ c.out) * ν (openSubgroupIndicatorModP p H hH) := by
  classical
  have hφeq : φ = ∑ c : G ⧸ H, φ c.out • (openSubgroupIndicatorModP p H hH).comap (leftTranslationMap₃ c.out⁻¹) := by
    ext x
    rw [fr_sum_apply]
    simp only [LocallyConstant.coe_smul, Pi.smul_apply,
      LocallyConstant.coe_comap, Function.comp_apply, fr_ind_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single (QuotientGroup.mk x : G ⧸ H)]
    · have hmem : (QuotientGroup.mk x : G ⧸ H).out⁻¹ * x ∈ H := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      have h2 : leftTranslationMap₃ (QuotientGroup.mk x : G ⧸ H).out⁻¹ x ∈ H := hmem
      rw [if_pos h2]
      have h3 : x⁻¹ * (QuotientGroup.mk x : G ⧸ H).out ∈ H := by
        have := H.inv_mem hmem
        simpa using this
      have := hφ x _ h3
      rw [mul_inv_cancel_left] at this
      exact this.symm
    · intro c _ hc
      rw [if_neg]
      intro h2
      apply hc
      have h2' : c.out⁻¹ * x ∈ H := h2
      rw [← QuotientGroup.eq, QuotientGroup.out_eq'] at h2'
      exact h2'
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hφeq]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, hν, smul_eq_mul]

theorem fr_sumR (N N' : Subgroup G) (hN : IsOpen (N : Set G)) (hN' : IsOpen (N' : Set G))
    (hle : N' ≤ N) [Fintype (N ⧸ N'.subgroupOf N)]
    (ν : LocallyConstant G (ZMod p) →ₗ[ZMod p] ZMod p)
    (hν : ∀ (a : G) h, ν (h.comap (leftTranslationMap₃ a)) = ν h) :
    ν (openSubgroupIndicatorModP p N hN) = (Fintype.card (N ⧸ N'.subgroupOf N) : ZMod p) * ν (openSubgroupIndicatorModP p N' hN') := by
  classical
  have heq : openSubgroupIndicatorModP p N hN =
      ∑ c : N ⧸ N'.subgroupOf N, (openSubgroupIndicatorModP p N' hN').comap (leftTranslationMap₃ ((c.out : N) : G)⁻¹) := by
    ext x
    rw [fr_sum_apply]
    simp only [LocallyConstant.coe_comap, Function.comp_apply,
      fr_ind_apply]
    by_cases hx : x ∈ N
    · rw [if_pos hx, Finset.sum_eq_single (QuotientGroup.mk ⟨x, hx⟩ : N ⧸ N'.subgroupOf N)]
      · rw [if_pos]
        have hmem : (QuotientGroup.mk ⟨x, hx⟩ : N ⧸ N'.subgroupOf N).out⁻¹ * ⟨x, hx⟩ ∈
            N'.subgroupOf N := by
          rw [← QuotientGroup.eq, QuotientGroup.out_eq']
        exact Subgroup.mem_subgroupOf.mp hmem
      · intro c _ hc
        rw [if_neg]
        intro h2
        apply hc
        have h2' : c.out⁻¹ * ⟨x, hx⟩ ∈ N'.subgroupOf N := Subgroup.mem_subgroupOf.mpr h2
        rw [← QuotientGroup.eq, QuotientGroup.out_eq'] at h2'
        exact h2'
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hx]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      rw [if_neg]
      intro h2
      apply hx
      have h2' : ((c.out : N) : G)⁻¹ * x ∈ N := hle h2
      have := N.mul_mem (c.out : N).2 h2'
      simpa using this
  rw [heq, map_sum]
  simp only [hν, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem fr_invF [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (hP : ProP p G)
    [Infinite G] (ν : LocallyConstant G (ZMod p) →ₗ[ZMod p] ZMod p)
    (hν : ∀ (a : G) h, ν (h.comap (leftTranslationMap₃ a)) = ν h) : ν = 0 := by
  classical
  apply LinearMap.ext
  intro h
  rw [LinearMap.zero_apply]
  let H2 : LocallyConstant (G × G) (ZMod p) := h.comap ⟨fun q : G × G => q.2 * q.1, by fun_prop⟩
  have hloc := (fr_sec_lc H2).eventually_eq 1
  obtain ⟨U, hU1, hUo, hU⟩ : ∃ U : Set G, (1 : G) ∈ U ∧ IsOpen U ∧ ∀ y ∈ U, ∀ x, h (x * y) = h x := by
    obtain ⟨U, hUsub, hUo, hU1⟩ := mem_nhds_iff.mp hloc
    refine ⟨U, hU1, hUo, fun y hy x => ?_⟩
    have := congrArg (fun φ : LocallyConstant G (ZMod p) => φ x) (hUsub hy)
    simpa [H2, LocallyConstant.coe_comap] using this
  obtain ⟨N0, hN0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo hU1
  let N : Subgroup G := N0.toSubgroup
  have hNo : IsOpen (N : Set G) := N0.isOpen'
  have hNn : N.Normal := N0.isNormal'
  obtain ⟨a, ha⟩ := hP N hNo hNn
  have : N.FiniteIndex := ⟨by rw [ha]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  rw [fr_sumQ p N hNo ν hν h (fun x y hy => hU y (hN0 hy) x)]
  have hNbot : N ≠ ⊥ := by
    intro hb
    have : IsOpen ({1} : Set G) := by
      have : (N : Set G) = {1} := by rw [hb]; rfl
      rw [← this]; exact hNo
    have hd : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one this
    have : Finite G := finite_of_compact_of_discrete
    exact not_finite G
  obtain ⟨n0, hn0⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp hNbot)
  have hnN : (n0 : G) ∈ N := n0.2
  have hn1 : (n0 : G) ≠ 1 := fun h => hn0 (Subtype.ext h)
  obtain ⟨N1, hN1⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := (n0 : G))) (by simpa [eq_comm] using hn1)
  let N' : Subgroup G := N ⊓ N1.toSubgroup
  have hN'o : IsOpen (N' : Set G) := hNo.inter N1.isOpen'
  have hN'n : N'.Normal := Subgroup.normal_inf_normal N N1.toSubgroup
  have hle : N' ≤ N := inf_le_left
  obtain ⟨b, hb⟩ := hP N' hN'o hN'n
  have hrel := Subgroup.relIndex_mul_index hle
  rw [ha, hb] at hrel
  have hrel0 : N'.relIndex N ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hrel
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero hrel.symm
  have : (N'.subgroupOf N).FiniteIndex := ⟨hrel0⟩
  let _ : Fintype (N ⧸ N'.subgroupOf N) := Fintype.ofFinite _
  have hcard : (Fintype.card (N ⧸ N'.subgroupOf N) : ZMod p) = 0 := by
    have hc : Fintype.card (N ⧸ N'.subgroupOf N) = N'.relIndex N := by
      rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    rw [hc]
    have hdvd : N'.relIndex N ∣ p ^ b := ⟨_, hrel.symm⟩
    obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
    have hj0 : j ≠ 0 := by
      intro hj0
      rw [hj0, pow_zero, Subgroup.relIndex_eq_one] at hjeq
      have : (n0 : G) ∈ N' := hjeq hnN
      exact hN1 (Subgroup.mem_inf.mp this).2 rfl
    rw [hjeq, Nat.cast_pow, ZMod.natCast_self, zero_pow hj0]
  rw [fr_sumR p N N' hNo hN'o hle ν hν, hcard, zero_mul, mul_zero]
end

theorem invariantMeasureEqZeroOfFree_holds : invariantMeasureEqZeroOfFree p := by
  intro F _ _ _ _ _ _ hP hInf X _ _ _ _ _ _ hfree μ hμ
  obtain ⟨π0, hπc, hπ⟩ := existsEquivariantMapOfFree_holds F X hfree
  let π : C(X, F) := ⟨π0, hπc⟩
  let I := invariantLocallyConstant p F (X := X)
  let T := tensorInvariantsMul p π
  have surj : Function.Surjective T := fr_T_surj p π hπ
  have key : ∀ (f : I) h, μ (T (h ⊗ₜ f)) = 0 := by
    intro f
    let ν : LocallyConstant F (ZMod p) →ₗ[ZMod p] ZMod p :=
      μ ∘ₗ T ∘ₗ (TensorProduct.mk (ZMod p) _ I).flip f
    have hν : ∀ (a : F) h, ν (h.comap (leftTranslationMap₃ a)) = ν h := by
      intro a h
      show μ (T ((h.comap (leftTranslationMap₃ a)) ⊗ₜ f)) = μ (T (h ⊗ₜ f))
      have h1 := fr_T_comap p π hπ a h f
      have h2 : zmodMeasureAction p a μ (T (h ⊗ₜ f)) = μ (T (h ⊗ₜ f)) := by rw [hμ a]
      rw [← h2]
      show _ = μ ((T (h ⊗ₜ f)).comap ⟨fun x => a • x, continuous_const_smul a⟩)
      rw [h1]
      rfl
    have := fr_invF p hP ν hν
    intro h
    exact LinearMap.congr_fun this h
  apply LinearMap.ext
  intro φ
  obtain ⟨t, rfl⟩ := surj φ
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul h f => rw [key f h, LinearMap.zero_apply]
  | add t1 t2 h1 h2 => rw [map_add, map_add, h1, h2]; simp

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
