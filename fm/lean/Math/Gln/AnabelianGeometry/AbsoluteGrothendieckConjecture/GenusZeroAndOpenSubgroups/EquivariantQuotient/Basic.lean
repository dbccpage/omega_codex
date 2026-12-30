import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.EigenBasis

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem relations_mem_span_fixed_single_weight (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {X : Type} {n : ℕ} (k : Fin n → ℤ)
    (r : Fin n → X → ℂ_[p])
    (hT : ∀ σ ∈ H, ∀ x : X, ∃ y : X, ∀ i, r i y = cyclotomicCharPow p σ (k i) * σ • r i x) :
    ∀ (N : ℕ) (c : Fin n → ℂ_[p]), (Finset.univ.filter fun i => c i ≠ 0).card ≤ N →
      (∀ x, ∑ i, c i * r i x = 0) →
      c ∈ Submodule.span ℂ_[p] {d : Fin n → ℂ_[p] | (∀ x, ∑ i, d i * r i x = 0) ∧
        ∃ k0 : ℤ, (∀ i, d i ≠ 0 → k i = k0) ∧ ∀ σ ∈ H, ∀ i, σ • d i = d i} := by
  intro N
  induction N with
  | zero =>
    intro c hc _
    have h0 : c = 0 := by
      funext i
      by_contra hi
      have hm : i ∈ Finset.univ.filter fun i => c i ≠ 0 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at hm
      exact absurd hm (Finset.notMem_empty i)
    rw [h0]
    exact Submodule.zero_mem _
  | succ N ih =>
    intro c hc hrel
    by_cases hc0 : c = 0
    · rw [hc0]
      exact Submodule.zero_mem _
    have hex : ∃ m : ℕ, ∃ d : Fin n → ℂ_[p], d ≠ 0 ∧ (∀ x, ∑ i, d i * r i x = 0) ∧
        (∀ i, d i ≠ 0 → c i ≠ 0) ∧ (Finset.univ.filter fun i => d i ≠ 0).card = m :=
      ⟨_, c, hc0, hrel, fun _ h => h, rfl⟩
    obtain ⟨d, hd0, hdrel, hdc, hdm⟩ := Nat.find_spec hex
    obtain ⟨i0, hi0⟩ : ∃ i0, d i0 ≠ 0 := by
      by_contra h
      exact hd0 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
    have hmin : ∀ d' : Fin n → ℂ_[p], (∀ x, ∑ i, d' i * r i x = 0) → (∀ i, d' i ≠ 0 → d i ≠ 0) →
        d' i0 = 0 → d' = 0 := by
      intro d' h1 h2 h3
      by_contra h0
      have hlt : (Finset.univ.filter fun i => d' i ≠ 0).card < Nat.find hex := by
        rw [← hdm]
        refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h2 i (Finset.mem_filter.1 hi).2⟩
        · exact (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i0, hi0⟩))).2 h3
      exact Nat.find_min hex hlt ⟨d', h0, h1, fun i hi => hdc i (h2 i hi), rfl⟩
    set e : Fin n → ℂ_[p] := fun i => (d i0)⁻¹ * d i with he
    have he0 : e i0 = 1 := inv_mul_cancel₀ hi0
    have hed : ∀ i, e i ≠ 0 → d i ≠ 0 := by
      intro i hi h
      exact hi (by rw [he]; simp only [h, mul_zero])
    have herel : ∀ x, ∑ i, e i * r i x = 0 := by
      intro x
      have : ∑ i, e i * r i x = (d i0)⁻¹ * ∑ i, d i * r i x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [this, hdrel x, mul_zero]
    have hσ : ∀ σ ∈ H, ∀ i, σ • e i = cyclotomicCharPow p σ (k i - k i0) * e i := by
      intro σ hσH i
      have hz := hmin (fun i => σ⁻¹ • (e i * cyclotomicCharPow p σ (k i)) -
        σ⁻¹ • (cyclotomicCharPow p σ (k i0)) * e i) ?_ ?_ ?_
      · have h1 := congrFun hz i
        simp only [Pi.zero_apply] at h1
        have h2 := congrArg (fun a : ℂ_[p] => σ • a) (sub_eq_zero.1 h1)
        simp only [padicInertia_smul_mul, padicInertia_smul_inv_smul] at h2
        have e1 := chiPow_add σ (-(k i0)) (k i0)
        rw [neg_add_cancel, chiPow_zero] at e1
        have e2 := chiPow_add σ (-(k i0)) (k i)
        rw [show k i - k i0 = -(k i0) + k i by ring, ← e2]
        linear_combination (-(cyclotomicCharPow p σ (-(k i0)))) * h2 - (σ • e i) * e1
      · intro x
        obtain ⟨y, hy⟩ := hT σ hσH x
        have h1 := herel y
        have h2 : ∑ i, (e i * cyclotomicCharPow p σ (k i)) * σ • r i x = 0 := by
          rw [← h1]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hy i]
          ring
        have h3 := congrArg (fun a : ℂ_[p] => σ⁻¹ • a) h2
        simp only [padicInertia_smul_sum, padicInertia_smul_mul, inertia_inv_smul_smul, padicInertia_smul_zero] at h3
        have h4 : ∑ i, (σ⁻¹ • (e i * cyclotomicCharPow p σ (k i)) -
            σ⁻¹ • (cyclotomicCharPow p σ (k i0)) * e i) * r i x =
            ∑ i, σ⁻¹ • e i * σ⁻¹ • (cyclotomicCharPow p σ (k i)) * r i x -
              σ⁻¹ • (cyclotomicCharPow p σ (k i0)) * ∑ i, e i * r i x := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [padicInertia_smul_mul]
          ring
        rw [h4, h3, herel x, mul_zero, sub_zero]
      · intro i hi h
        apply hi
        have : e i = 0 := by rw [he]; simp only [h, mul_zero]
        simp only [this, zero_mul, mul_zero, padicInertia_smul_zero, sub_zero]
      · simp only [he0, one_mul, mul_one, sub_self]
    have hwt : ∀ i, e i ≠ 0 → k i = k i0 := by
      intro i hi
      by_contra h
      exact hi (tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul hD0 H hH (k i - k i0) (sub_ne_zero.2 h) (e i) fun σ hσH => hσ σ hσH i)
    have hfix : ∀ σ ∈ H, ∀ i, σ • e i = e i := by
      intro σ hσH i
      by_cases hi : e i = 0
      · rw [hi, padicInertia_smul_zero]
      · rw [hσ σ hσH i, hwt i hi, sub_self, chiPow_zero, one_mul]
    have hmem : c - c i0 • e ∈ Submodule.span ℂ_[p] {d : Fin n → ℂ_[p] |
        (∀ x, ∑ i, d i * r i x = 0) ∧
        ∃ k0 : ℤ, (∀ i, d i ≠ 0 → k i = k0) ∧ ∀ σ ∈ H, ∀ i, σ • d i = d i} := by
      refine ih _ ?_ ?_
      · have hlt : (Finset.univ.filter fun i => (c - c i0 • e) i ≠ 0).card <
            (Finset.univ.filter fun i => c i ≠ 0).card := by
          refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
          · refine Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h => ?_⟩
            apply (Finset.mem_filter.1 hi).2
            have : e i = 0 := by
              by_contra h'
              exact hdc i (hed i h') h
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h, this, mul_zero, sub_zero]
          · apply (Finset.mem_filter.1 (hsub (Finset.mem_filter.2
              ⟨Finset.mem_univ i0, hdc i0 hi0⟩))).2
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he0, mul_one, sub_self]
        omega
      · intro x
        have : ∑ i, (c - c i0 • e) i * r i x =
            ∑ i, c i * r i x - c i0 * ∑ i, e i * r i x := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [this, hrel x, herel x, mul_zero, sub_zero]
    have hc' : c = (c - c i0 • e) + c i0 • e := by rw [sub_add_cancel]
    rw [hc']
    exact Submodule.add_mem _ hmem (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨herel, k i0, hwt, hfix⟩))

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F]
  {E : Type} [Group E] [TopologicalSpace E] [T2Space E]

omit [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [TopologicalSpace E]
  [T2Space E] in
theorem keeps_of_keeps_comap (ρ : H0 →* MulAut F) (ρ' : H0 →* MulAut E) (π : F →* E)
    (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z))
    (H : Subgroup (padicInertiaSubgroup p)) (U' : Subgroup E) (hK : actionPreservesSubgroup p ρ H (U'.comap π)) :
    actionPreservesSubgroup p ρ' H U' := by
  intro σ hσ u'
  obtain ⟨u, rfl⟩ := hs u'
  rw [← he]
  exact hK σ hσ u

theorem exists_isHom_descend_of_vanishes_on_ker (π : F →* E) (hπ : Continuous π) (hs : Function.Surjective π)
    (U' : Subgroup E) (hU' : IsOpen (U' : Set E)) (ψ : U'.comap π → ℂ_[p])
    (hψ : isContinuousHomToCp p (U'.comap π) ψ) (h0 : ∀ u : U'.comap π, π u = 1 → ψ u = 0) :
    ∃ ψ' : U' → ℂ_[p], isContinuousHomToCp p U' ψ' ∧ ∀ u : U'.comap π, ψ' ⟨π u, u.2⟩ = ψ u := by
  classical
  have hsec : ∀ u' : U', ∃ u : U'.comap π, π u = u' := by
    intro u'
    obtain ⟨u, hu⟩ := hs u'
    exact ⟨⟨u, by rw [Subgroup.mem_comap, hu]; exact u'.2⟩, hu⟩
  choose s hsπ using hsec
  have exists_place_above₆ : ∀ a b : U'.comap π, π a = π b → ψ a = ψ b := by
    intro a b hab
    have h1 : ψ (a * b⁻¹) = 0 := by
      apply h0
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hab, mul_inv_cancel]
    have h2 := hψ.2 (a * b⁻¹) b
    rw [inv_mul_cancel_right, h1, zero_add] at h2
    exact h2
  have hval : ∀ u : U'.comap π, ψ (s ⟨π u, u.2⟩) = ψ u := fun u => exists_place_above₆ _ _ (hsπ _)
  let q : U'.comap π → U' := fun u => ⟨π u, u.2⟩
  have hqc : Continuous q := (hπ.comp continuous_subtype_val).subtype_mk _
  have hqs : Function.Surjective q := fun u' => ⟨s u', Subtype.ext (hsπ u')⟩
  have hUo : IsOpen ((U'.comap π : Subgroup F) : Set F) := hU'.preimage hπ
  have : CompactSpace (U'.comap π) :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hUo).isCompact
  have hq : Topology.IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  refine ⟨fun u' => ψ (s u'), ⟨?_, ?_⟩, hval⟩
  · rw [hq.continuous_iff]
    have : (fun u' => ψ (s u')) ∘ q = ψ := funext hval
    rw [this]
    exact hψ.1
  · intro a b
    rw [← hψ.2]
    apply exists_place_above₆
    rw [Subgroup.coe_mul, map_mul, hsπ, hsπ, hsπ, Subgroup.coe_mul]

end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
