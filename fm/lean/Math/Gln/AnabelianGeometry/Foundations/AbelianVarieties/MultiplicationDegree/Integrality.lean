import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.SectionPowers

noncomputable section

open Classical

namespace PadicSections.G.SectionRatioIntegrality

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.SectionGeneratorsGradedCount PadicSections.G.NullstellensatzPoint PadicSections.G.SectionPower

theorem sectionRatioIntegral_of (hPp : MultiplicationByIntegerProperty) : SectionRatioIntegral := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT X M r g τ hM hg hg0 hnz n f hn hf
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hp2 : 2 ≤ p := hp.two_le
  have hp4 : 4 ≤ p ^ 2 := by nlinarith
  have hlev : 2 ≤ p ^ 2 * M * n :=
    le_trans (by norm_num : 2 ≤ 4 * 2 * 1) (Nat.mul_le_mul (Nat.mul_le_mul hp4 hM) hn)
  set S := Algebra.adjoin (k0 K k Ω)
    (Set.range fun i => g i (p • X) / g 0 (p • X) * τ) with hS
  by_cases hτ : τ = 0
  · rw [hτ, zero_pow (by omega), mul_zero]; exact isIntegral_zero
  set z := f X / g 0 (p • X) ^ n * τ ^ n with hz
  have key : ∀ V : ValuationSubring Ω, (S : Set Ω) ⊆ V.toSubring → z ∈ V := by
    intro V hV
    obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ
      (fun i => V.valuation (g i (p • X) / g 0 (p • X) * τ)) Finset.univ_nonempty
    have hmemS : ∀ i, g i (p • X) / g 0 (p • X) * τ ∈ V := fun i =>
      hV (Algebra.subset_adjoin ⟨i, rfl⟩)
    have hkV : ∀ c ∈ k0 K k Ω, c ∈ V := fun c hc =>
      hV (S.algebraMap_mem (⟨c, hc⟩ : k0 K k Ω))
    have hgi0 : g i0 (p • X) ≠ 0 := by
      intro h0
      have := hi0 0 (Finset.mem_univ _)
      simp only [h0, zero_div, zero_mul, map_zero, div_self hg0, one_mul] at this
      exact hτ ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
    set w := g i0 (p • X) / g 0 (p • X) * τ with hw
    have hw0 : w ≠ 0 := by
      rw [hw]; exact mul_ne_zero (div_ne_zero hgi0 hg0) hτ
    set c : Fin (r + 1) → Ω := fun j => g j (p • X) / g i0 (p • X) with hc
    have hcV : ∀ j, c j ∈ V := by
      intro j
      have e : c j = (g j (p • X) / g 0 (p • X) * τ) / w := by
        rw [hc, hw]; field_simp
      rw [← V.valuation_le_one_iff, e, map_div₀]
      have hpos : 0 < V.valuation w := (Valuation.pos_iff _).2 hw0
      exact (div_le_one₀ hpos).2 (hi0 j (Finset.mem_univ _))
    set u := f X / g i0 (p • X) ^ n with hu
    have hzu : z = u * w ^ n := by
      rw [hz, hu, hw, mul_pow, div_pow]; field_simp
    by_contra hzV
    have huV : u ∉ V := fun hh => hzV (hzu ▸ mul_mem hh (pow_mem (hmemS i0) n))
    have hu0 : u ≠ 0 := fun h0 => huV (h0 ▸ V.zero_mem)
    let VL : Subalgebra (k0 K k Ω) Ω :=
      { V.toSubring with algebraMap_mem' := fun c => hkV c.1 c.2 }
    let A := Algebra.adjoin (k0 K k Ω) (Set.range c ∪ {u⁻¹})
    have huiV : u⁻¹ ∈ V := by
      rcases V.mem_or_inv_mem u with hh | hh
      · exact absurd hh huV
      · exact hh
    have hAV : A ≤ VL := by
      rw [Algebra.adjoin_le_iff]
      rintro a (⟨j, rfl⟩ | ha)
      · exact hcV j
      · rw [Set.mem_singleton_iff] at ha; rw [ha]; exact huiV
    have hfin : (Set.range c ∪ {u⁻¹}).Finite := (Set.finite_range c).union (Set.finite_singleton _)
    have : Algebra.FiniteType (k0 K k Ω) A := Algebra.FiniteType.adjoin_of_finite hfin
    have huA : u⁻¹ ∈ A := Algebra.subset_adjoin (Or.inr rfl)
    have hnu : ¬ IsUnit (⟨u⁻¹, huA⟩ : A) := by
      rintro hh
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hh
      have hb' : u⁻¹ * (b : Ω) = 1 := congrArg Subtype.val hb
      have hbu : (b : Ω) = u := by
        field_simp at hb'; exact hb'
      exact huV (hbu ▸ hAV b.2)
    have hAC : IsAlgClosed (k0 K k Ω) := hC.1
    obtain ⟨φ, hφ⟩ := exists_algHom_eq_zero_of_not_isUnit₂ A _ hnu
    obtain ⟨s, hs1, -⟩ := ringHomExtendsToSpecialization_holds Ω A.toSubring (k0 K k Ω).toSubfield
      (((k0 K k Ω).val : k0 K k Ω →ₐ[K] Ω).toRingHom.comp φ.toRingHom) hAC (fun a => (φ a).2)
    have hsT : ∀ a (ha : a ∈ A), s.SpecializesTo₂ a (φ ⟨a, ha⟩ : Ω) := fun a ha => hs1 ⟨a, ha⟩
    have hOv : s.IsSpecializationOver (k0 K k Ω) := by
      intro c' hc'
      have := hsT c' (A.algebraMap_mem (⟨c', hc'⟩ : k0 K k Ω))
      have e : φ ⟨c', A.algebraMap_mem (⟨c', hc'⟩ : k0 K k Ω)⟩ = ⟨c', hc'⟩ :=
        φ.commutes (⟨c', hc'⟩ : k0 K k Ω)
      rw [e] at this
      exact this
    have hsu : s.SpecializesTo₂ u⁻¹ 0 := by
      have := hsT u⁻¹ huA
      rw [hφ] at this
      exact this
    obtain ⟨j, hj⟩ := hnz (T.red s (p • X))
    have hb := Products₂.s0b p K k Ω hp hU h T hT (k0 K k Ω) hC M 0 (g j) hM hF0 (hg j)
    have hgj : g j (p • X) ≠ 0 := fun h0 => hj (hb.2.2.1 s (p • X) hOv h0)
    have hb0 := Products₂.s0b p K k Ω hp hU h T hT (k0 K k Ω) hC M 0 (g i0) hM hF0 (hg i0)
    have h1 := (hb0.2.2.2 (g j) (hg j)).2 s (p • X) hOv hj
    have h2 := hsT (c j) (Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩))
    have h3 := sTo_mul s h2 h1
    have e3 : c j * (g i0 / g j) (p • X) = 1 := by
      simp only [hc, Pi.div_apply]; field_simp
    rw [e3] at h3
    have h4 := sTo_one s h3
    have hgi0' : g i0 (T.red s (p • X)) ≠ 0 := by
      intro h0
      simp only [Pi.div_apply, h0, zero_div, mul_zero] at h4
      exact zero_ne_one h4
    have hG := sec_pow hPp hp hU T hT (g i0) M hM (hg i0) n hn
    have hbf := Products₂.s0b p K k Ω hp hU h T hT (k0 K k Ω) hC (p ^ 2 * M * n) 0 f hlev hF0 hf
    have hGX : (fun Z => g i0 (p • Z) ^ n) (T.red s X) ≠ 0 := by
      show g i0 (p • T.red s X) ^ n ≠ 0
      rw [← map_nsmul]
      exact pow_ne_zero _ hgi0'
    have h5 := (hbf.2.2.2 _ hG).2 s X hOv hGX
    have h6 := sTo_mul s h5 hsu
    have e6 : (f / fun Z => g i0 (p • Z) ^ n) X * u⁻¹ = 1 := by
      simp only [Pi.div_apply, hu]
      rw [mul_inv_cancel₀ hu0]
    rw [e6, mul_zero] at h6
    exact one_ne_zero (sTo_one s h6).symm
  have hmem : z ∈ (integralClosure (Subring.closure (S : Set Ω)) Ω).toSubring := by
    rw [← iInf_valuationSubring_superset]
    exact Subring.mem_iInf.2 (fun V => key V.1 V.2)
  have hcl : Subring.closure (S : Set Ω) = S.toSubring := Subring.closure_eq S.toSubring
  rw [hcl] at hmem
  exact hmem

end PadicSections.G.SectionRatioIntegrality
