import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InfiniteFibre.IntegrallyClosed

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section FiC

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem InfiniteFibreSeparatingSections.theta_point_factor_ne_zero {T : ThetaVarietyData K Ω} (y : T.M) : T.cx y ≠ 0 := by
  unfold ThetaVarietyData.cx; split_ifs
  · exact Units.ne_zero _
  · exact one_ne_zero

theorem InfiniteFibreSeparatingSections.theta_pair_factor_ne_zero {T : ThetaVarietyData K Ω} (y X : T.M) : T.χx y X ≠ 0 := by
  unfold ThetaVarietyData.χx; split_ifs
  · unfold ThetaVarietyData.χv; exact Units.ne_zero _
  · exact one_ne_zero

theorem InfiniteFibreSeparatingSections.sep (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {x Y : T.M} (hx : T.IsFixedOverSubfield L x) (hY : Y - x ∉ T.Λ) :
    ∃ ψ₀ g : T.M → Ω, T.IsRationalPeriodicFunction L ψ₀ g ∧ g Y ≠ 0 ∧ ψ₀ Y ≠ 0 ∧
      ∀ X, X - x ∈ T.Λ → ψ₀ X ≠ 0 ∧ g X = 0 := by
  have hc0 := PadicSections.G.Products₂.c0 p K k Ω hp hU
  have hk : k0 K k Ω ≤ L := (hc0.2.1 L hL).1
  let m : ℕ := if p = 2 then 3 else 2
  have hm : m ∈ ({2, 3} : Finset ℕ) := by
    simp only [m]; split_ifs <;> simp
  have hpm : ¬ p ∣ m := by
    simp only [m]; split_ifs with h2
    · subst h2; decide
    · intro hd
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hm2 : 2 ≤ m ^ 2 := by
    have : 2 ≤ m := by simp only [m]; split_ifs <;> norm_num
    nlinarith
  obtain ⟨N, ψ, hψS, hψnz, hψsep⟩ := PadicSections.G.Products₂.ps p K k Ω hp hU h T hT m hm hpm
  have hfx0 : ∀ L' : IntermediateField K Ω, T.IsFixedOverSubfield L' (0 : T.M) := fun _ σ _ => smul_zero σ
  have hS0b := PadicSections.G.Products₂.s0b p K k Ω hp hU h T hT
  have hS0d := PadicSections.G.Products₂.s0d p K k Ω hp hU h T hT L hL (m ^ 2) 0 hm2 (hfx0 L)
  have hS0c := (PadicSections.G.Products₂.s0c p K k Ω hp hU h T hT L hL).1
  have hψL : ∀ j, ψ j ∈ T.Sec L (m ^ 2) 0 := fun j =>
    (hS0b (k0 K k Ω) hc0.1 (m ^ 2) 0 (ψ j) hm2 (hfx0 _) (hψS j)).2.1 L hL hk
  have hflx : T.fl x ≤ L := ClosedFieldValuationLemmas.fieldOfDefinition_le_of_fixed hp hU hT hL hx
  obtain ⟨j₁, hj₁⟩ := hψnz x
  obtain ⟨j₂, hj₂⟩ := hψnz Y
  have hnp : ∃ i, ψ i Y * ψ j₁ x ≠ ψ i x * ψ j₁ Y := by
    by_contra hcon
    push Not at hcon
    apply hY
    refine hψsep x Y (ψ j₁ Y / ψ j₁ x) fun i => ?_
    rw [div_mul_eq_mul_div, eq_div_iff hj₁, mul_comm (ψ j₁ Y)]
    exact hcon i
  obtain ⟨i, hi⟩ := hnp
  let c : Ω := ψ i x / ψ j₁ x
  have hcL : c ∈ L := by
    have hR := (hS0b L hL (m ^ 2) 0 (ψ i) hm2 (hfx0 L) (hψL i)).2.2.2 (ψ j₁) (hψL j₁)
    have := (hR.1 x hj₁).1
    have e : (ψ i / ψ j₁) x = c := rfl
    rw [e, sup_eq_left.mpr hflx] at this
    exact this
  let f : T.M → Ω := ψ i + (-c) • ψ j₁
  have hfS : f ∈ T.Sec L (m ^ 2) 0 :=
    hS0d.2.1 _ _ (hψL i) (hS0d.2.2 (-c) (L.neg_mem hcL) _ (hψL j₁))
  have hfx : f x = 0 := by
    show ψ i x + -c * ψ j₁ x = 0
    simp only [c]; field_simp; ring
  have hfY : f Y ≠ 0 := by
    show ψ i Y + -c * ψ j₁ Y ≠ 0
    simp only [c]
    intro h0
    apply hi
    field_simp at h0
    linear_combination h0
  have hkinf : (k0 K k Ω : Set Ω).Infinite := by
    have : IsAlgClosed (k0 K k Ω) := hc0.1.1
    exact Set.infinite_coe_iff.mp inferInstance
  obtain ⟨d, hdk, hdbad⟩ := hkinf.exists_notMem_finset
    ({-(ψ j₁ x) / ψ j₂ x, -(ψ j₁ Y) / ψ j₂ Y} : Finset Ω)
  have hdL : d ∈ L := hk hdk
  let ψ₀ : T.M → Ω := ψ j₁ + d • ψ j₂
  have hψ₀S : ψ₀ ∈ T.Sec L (m ^ 2) 0 := hS0d.2.1 _ _ (hψL j₁) (hS0d.2.2 d hdL _ (hψL j₂))
  have hψ₀x : ψ₀ x ≠ 0 := by
    show ψ j₁ x + d * ψ j₂ x ≠ 0
    intro h0
    by_cases h2 : ψ j₂ x = 0
    · rw [h2, mul_zero, add_zero] at h0; exact hj₁ h0
    · apply hdbad
      simp only [Finset.mem_insert, Finset.mem_singleton]
      left
      field_simp
      linear_combination h0
  have hψ₀Y : ψ₀ Y ≠ 0 := by
    show ψ j₁ Y + d * ψ j₂ Y ≠ 0
    intro h0
    apply hdbad
    simp only [Finset.mem_insert, Finset.mem_singleton]
    right
    field_simp
    linear_combination h0
  refine ⟨ψ₀, f / ψ₀, (hS0b L hL (m ^ 2) 0 f hm2 (hfx0 L) hfS).2.2.2 ψ₀ hψ₀S, ?_, hψ₀Y, ?_⟩
  · show f Y / ψ₀ Y ≠ 0
    exact div_ne_zero hfY hψ₀Y
  · intro X hX
    have e : X = x + (X - x) := by abel
    have h1 := (hS0c (m ^ 2) 0 0 ψ₀ hm2 (hfx0 L) (hfx0 L) hψ₀S).2.2.2 x (X - x) hX
    have h2 := (hS0c (m ^ 2) 0 0 f hm2 (hfx0 L) (hfx0 L) hfS).2.2.2 x (X - x) hX
    rw [← e] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (InfiniteFibreSeparatingSections.theta_point_factor_ne_zero _)) (InfiniteFibreSeparatingSections.theta_pair_factor_ne_zero _ _)) hψ₀x
    · show f X / ψ₀ X = 0
      rw [h2, hfx, mul_zero, zero_div]

end FiC

end PadicSections.G.Mv
