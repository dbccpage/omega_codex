import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.ValueSumsPowers
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.PBasisTermsIntegral

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem regularOfRegularOnParameter_holds : RegularOfRegularOnParameter := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ hd L D hD δ t V a hδ ht hUn hδt f hf hfV
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := hU.1
  haveI : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have hτ0 := uniformizer_ne_zero₆ hUn
  have hK := Δ.hK V _ hUn
  have hdr0 : Δ.dr (t - algebraMap Ω C.F a) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hK
    exact zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 hτ0) hK.symm
  obtain ⟨A, hA, -⟩ := hd.2.1 _ hdr0 f
  have hAV := pBasis_coeff_mem_place V _ hUn p hp.pos A f hA hfV
  obtain ⟨c, hc, hvc, hbc⟩ := exists_local_denominator_placeValue_eq_one p K k Ω hp hU C hC V p A hAV
  obtain ⟨γ, hγs, hγ⟩ := Submodule.mem_span_set.mp hc
  choose β hβs hβ using fun i => Submodule.mem_span_set.mp (hbc i)
  have hG_e : ∀ e ∈ (C.F₀ : Set C.F) ∩ (V.1 : Set C.F), IsIntegralWithDerivative C L δ V (e ^ p) := fun e he =>
    ⟨(C.FunctionSubfieldOver L).pow_mem (Subfield.subset_closure (Or.inl he.1)) p, V.1.pow_mem he.2 p, by
      rw [lift_pow₂ C L D δ hδ e (Subfield.subset_closure (Or.inl he.1)) p,
        CharP.cast_eq_zero, zero_mul, zero_mul]
      exact V.1.zero_mem⟩
  have htV : t ∈ V.1 := by
    have h1 : t - algebraMap Ω C.F a ∈ V.1 := (V.1.valuation_le_one_iff _).1 hUn.1.le
    have : t = (t - algebraMap Ω C.F a) + algebraMap Ω C.F a := by ring
    rw [this]; exact V.1.add_mem _ _ h1 (V.2.1 a)
  have h1G : IsIntegralWithDerivative C L δ V 1 := ⟨(C.FunctionSubfieldOver L).one_mem, V.1.one_mem, by
    rw [(DerivationKernelSubfield (C.FunctionSubfieldOver L) δ hδ.1).one_mem.2]; exact V.1.zero_mem⟩
  have htl : ∀ l : ℕ, IsIntegralWithDerivative C L δ V (t ^ l) := by
    intro l
    induction l with
    | zero => simpa using h1G
    | succ l ih => rw [pow_succ]; exact isIntegralWithDerivative_mul C L D δ hδ V _ _ ih ⟨ht, htV, hδt⟩
  let κ : ℕ → ℕ → Ω := fun i l => (-a) ^ (i - l) * (Nat.choose i l : Ω)
  have hτpow : ∀ i : ℕ, (t - algebraMap Ω C.F a) ^ i = ∑ l ∈ Finset.range (i + 1), κ i l • t ^ l := by
    intro i
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [κ, Algebra.smul_def, map_mul, map_pow, map_neg, map_natCast]
    ring
  have hcp : (∑ e ∈ γ.support, γ e ^ p • e ^ p) = c ^ p := by
    rw [← hγ, frobenius_finsupp_sum_smul_pow_char]; rfl
  have hbp : ∀ i, (∑ e ∈ (β i).support, (β i e) ^ p • e ^ p) = (A i * c) ^ p := fun i => by
    rw [← hβ i, frobenius_finsupp_sum_smul_pow_char]; rfl
  let W₁ : C.F →₀ Ω := ∑ e ∈ γ.support, Finsupp.single (f * e ^ p) (γ e ^ p)
  let W₂ : C.F →₀ Ω := ∑ i : Fin p, ∑ e ∈ (β i).support, ∑ l ∈ Finset.range ((i : ℕ) + 1),
    Finsupp.single (e ^ p * t ^ l) ((β i e) ^ p * κ i l)
  have hΨ : ∀ (g : Ω → Ω), g 0 = 0 → (∀ r s, g (r + s) = g r + g s) →
      (W₁ - W₂).sum (fun y s => g s • y) = f * (∑ e ∈ γ.support, g (γ e ^ p) • e ^ p) -
        ∑ i : Fin p, ∑ e ∈ (β i).support, ∑ l ∈ Finset.range ((i : ℕ) + 1),
          g ((β i e) ^ p * κ i l) • (e ^ p * t ^ l) := by
    intro g h0 ha
    rw [finsupp_sum_sub_map_smul g h0 ha, finsupp_sum_finset_sum_smul g h0 ha, finsupp_sum_finset_sum_smul g h0 ha, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [finsupp_sum_single_map_smul g h0, mul_smul_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [finsupp_sum_finset_sum_smul g h0 ha]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [finsupp_sum_finset_sum_smul g h0 ha]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [finsupp_sum_single_map_smul g h0]
  have hΦ : (W₁ - W₂).sum (fun y s => s • y) = 0 := by
    have h2 := hΨ (fun r => r) rfl (fun _ _ => rfl)
    rw [h2, sub_eq_zero, hcp]
    calc f * c ^ p = ∑ i : Fin p, (A i * c) ^ p * (t - algebraMap Ω C.F a) ^ (i : ℕ) := by
          rw [hA, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hbp i, hτpow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_mul_smul_comm]
  have hWsupp : ∀ x ∈ (W₁ - W₂).support, x ∈ C.FunctionSubfieldOver L := by
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_sub hx) with h | h
    · obtain ⟨e, he, hx1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h)
      have := Finsupp.support_single_subset hx1
      rw [Finset.mem_singleton] at this; subst this
      exact (C.FunctionSubfieldOver L).mul_mem hf (hG_e e (hγs he)).1
    · obtain ⟨i, -, h1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h)
      obtain ⟨e, he, h2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1)
      obtain ⟨l, -, h3⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2)
      have := Finsupp.support_single_subset h3
      rw [Finset.mem_singleton] at this; subst this
      exact (C.FunctionSubfieldOver L).mul_mem (hG_e e (hβs i he)).1 (htl l).1
  have hcV : c ∈ V.1 := mem_place_of_mem_span_inter C V c hc
  have hsum1 : ∑ e ∈ γ.support, γ e ^ p * C.vl V (e ^ p) = 1 := by
    have h1 := (curve_value_sum_smul p K k Ω hp hU C hC V γ.support (fun e => γ e ^ p) (fun e => e ^ p)
      (fun e he => (hG_e e (hγs he)).2.1)).1
    rw [← h1, hcp, curve_value_pow p K k Ω hp hU C hC V c hcV, hvc, one_pow]
  obtain ⟨π, hπ⟩ := exists_linearMap_sum_mul_ne_zero L γ.support (fun e => γ e ^ p) (fun e => C.vl V (e ^ p))
    (by rw [hsum1]; exact one_ne_zero)
  have hLD := finsupp_sum_projection_smul_eq_zero p K k Ω hp hU C hC L π (W₁ - W₂) hWsupp hΦ
  have h3 := hΨ (fun r => ((π r : L) : Ω)) (by simp) (fun r s => by simp)
  rw [h3, sub_eq_zero] at hLD
  have hcG : IsIntegralWithDerivative C L δ V (∑ e ∈ γ.support, ((π (γ e ^ p) : L) : Ω) • e ^ p) :=
    Finset.sum_induction _ (IsIntegralWithDerivative C L δ V) (isIntegralWithDerivative_add C L D δ hδ V)
      (isIntegralWithDerivative_zero C L D δ hδ V)
      (fun e he => isIntegralWithDerivative_smul C L D δ hδ V _ (π _).2 _ (hG_e e (hγs he)))
  have hbG : IsIntegralWithDerivative C L δ V (∑ i : Fin p, ∑ e ∈ (β i).support, ∑ l ∈ Finset.range ((i : ℕ) + 1),
      ((π ((β i e) ^ p * κ i l) : L) : Ω) • (e ^ p * t ^ l)) :=
    Finset.sum_induction _ _ (isIntegralWithDerivative_add C L D δ hδ V) (isIntegralWithDerivative_zero C L D δ hδ V)
      (fun i _ => Finset.sum_induction _ _ (isIntegralWithDerivative_add C L D δ hδ V) (isIntegralWithDerivative_zero C L D δ hδ V)
        (fun e he => Finset.sum_induction _ _ (isIntegralWithDerivative_add C L D δ hδ V) (isIntegralWithDerivative_zero C L D δ hδ V)
          (fun l _ => isIntegralWithDerivative_smul C L D δ hδ V _ (π _).2 _
            (isIntegralWithDerivative_mul C L D δ hδ V _ _ (hG_e e (hβs i he)) (htl l)))))
  have hvcπ : C.vl V (∑ e ∈ γ.support, ((π (γ e ^ p) : L) : Ω) • e ^ p) ≠ 0 := by
    rw [(curve_value_sum_smul p K k Ω hp hU C hC V γ.support (fun e => ((π (γ e ^ p) : L) : Ω))
      (fun e => e ^ p) (fun e he => (hG_e e (hγs he)).2.1)).1]
    exact hπ
  have hu := valuation_eq_one_of_placeValue_ne_zero C V _ hcG.2.1 hvcπ
  have hd1 := congrArg δ hLD
  rw [(hδ.1 _ hf _ hcG.1).2.2] at hd1
  have hm : (∑ e ∈ γ.support, ((π (γ e ^ p) : L) : Ω) • e ^ p) * δ f ∈ V.1 := by
    have e : (∑ e ∈ γ.support, ((π (γ e ^ p) : L) : Ω) • e ^ p) * δ f =
        δ (∑ i : Fin p, ∑ e ∈ (β i).support, ∑ l ∈ Finset.range ((i : ℕ) + 1),
          ((π ((β i e) ^ p * κ i l) : L) : Ω) • (e ^ p * t ^ l)) -
        f * δ (∑ e ∈ γ.support, ((π (γ e ^ p) : L) : Ω) • e ^ p) := by
      rw [← hd1]; ring
    rw [e]; exact sub_mem hbG.2.2 (V.1.mul_mem _ _ hfV hcG.2.2)
  rw [← V.1.valuation_le_one_iff] at hm ⊢
  rwa [map_mul, hu, one_mul] at hm

end PadicSections.G.Mv
