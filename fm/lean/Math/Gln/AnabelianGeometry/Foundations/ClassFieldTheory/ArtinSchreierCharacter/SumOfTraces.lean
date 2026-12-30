import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.TraceConstant

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem traceSumReciprocity_of_trace_properties (hTi : TraceIntegralAtPlace) (hTv : TraceValueAtRationalPlace) (hU : RationalPlaceUniformizer) : TraceSumReciprocity := by
  intro p hp ka K _ _ _ _ _ hK φ e he hφ a D ha hD hae n hn
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hu, -, -, -, -, hdeg0, hdegV, -⟩ := FunctionFieldLFunctionRoots.base_holds ka K hK
  have hE1 : ∀ v ∈ e.support, v.1.valuation (a - 1) < 1 := fun v hv => by
    obtain ⟨t, ht⟩ := hu v
    have := he v
    exact lt_of_le_of_lt (hae v hv t ht) (zpow_lt ht.1 (by simp at this; omega))
  have hDe : ∀ v ∈ e.support, D v = 0 := fun v hv => by
    obtain ⟨t, ht⟩ := hu v
    exact order_eq_zero_of_valuation_eq_one ht (hD v t ht) (valuation_eq_one_of_valuation_sub_one_lt_one (hE1 v hv))
  have hφint : ∀ y : B.HPlace ka K, e y = 0 → φ ∈ y.1 := fun y hy => by
    obtain ⟨t, ht⟩ := hu y
    have := (hφ y) t ht
    rw [hy, neg_zero, zpow_zero] at this
    exact (y.1.valuation_le_one_iff _).1 this
  have heD : ∀ y, D y ≠ 0 → e y = 0 := fun y hy => by
    by_contra h; exact hy (hDe y (Finsupp.mem_support_iff.2 h))
  have hφD : ∀ y, D y ≠ 0 → φ ∈ y.1 := fun y hy => hφint y (heD y hy)
  have hfil : D.support.filter (fun x => x ∉ e.support) = D.support :=
    Finset.filter_true_of_mem (fun x hx hxe => (Finsupp.mem_support_iff.1 hx) (hDe x hxe))
  rw [hfil]
  by_cases hta : Transcendental ka a
  swap
  · have halg : IsAlgebraic ka a := not_not.1 hta
    obtain ⟨c, hc⟩ := hK.2.2 a halg
    have hc0 : c ≠ 0 := by rintro rfl; exact ha (by rw [← hc, map_zero])
    have hD0 : D = 0 := Finsupp.ext fun v => by
      obtain ⟨t, ht⟩ := hu v
      exact order_eq_zero_of_valuation_eq_one ht (hD v t ht) (by rw [← hc]; exact valuation_algebraMap_const_eq_one₁₀ v hc0)
    simp [hD0]
  obtain ⟨c0, hc0⟩ := asCst_holds ka K hK _ (traceToAdjoinSimple_mem_place hTi hTv hU hK φ e he hφ a hta hae)
  have hDne : D ≠ 0 := by
    rintro rfl
    apply hta
    have hall : ∀ x : B.HPlace ka K, a ∈ x.1 := fun x => by
      obtain ⟨t, ht⟩ := hu x
      have := hD x t ht
      simp only [Finsupp.coe_zero, Pi.zero_apply, zpow_zero] at this
      exact (x.1.valuation_le_one_iff _).1 (le_of_eq this)
    obtain ⟨c, hc⟩ := asCst_holds ka K hK a hall
    rw [← hc]; exact isAlgebraic_algebraMap c
  obtain ⟨y0, hy0⟩ : D.support.Nonempty := Finsupp.support_nonempty_iff.2 hDne
  have hdegD := hdeg0 a D ha hD
  unfold B.HDiv.deg Finsupp.sum at hdegD
  have hpos : ∃ x0, 0 < D x0 := by
    by_contra hno
    push Not at hno
    have h1 : ∀ v ∈ D.support, 0 < -(D v * ((v.deg : ℕ) : ℤ)) := fun v hv => by
      have h2 := (hdegV v).1
      have h4 := Finsupp.mem_support_iff.1 hv
      have : D v < 0 := lt_of_le_of_ne (hno v) h4
      have : (1 : ℤ) ≤ (v.deg : ℤ) := by exact_mod_cast h2
      nlinarith
    have := Finset.sum_pos h1 ⟨y0, hy0⟩
    rw [Finset.sum_neg_distrib] at this
    linarith
  have hneg : ∃ x1, D x1 < 0 := by
    by_contra hno
    push Not at hno
    have h1 : ∀ v ∈ D.support, 0 < D v * ((v.deg : ℕ) : ℤ) := fun v hv => by
      have h2 := (hdegV v).1
      have h4 := Finsupp.mem_support_iff.1 hv
      have : 0 < D v := lt_of_le_of_ne (hno v) (Ne.symm h4)
      have : (1 : ℤ) ≤ (v.deg : ℤ) := by exact_mod_cast h2
      nlinarith
    have := Finset.sum_pos h1 ⟨y0, hy0⟩
    linarith
  have hval : ∀ (b : K) (hb : Transcendental ka b) (D' : B.HDiv ka K),
      B.IsDivOf ka K b D' → traceToAdjoinSimple (ka := ka) b φ = traceToAdjoinSimple (ka := ka) a φ → (∀ y, D' y ≠ 0 → φ ∈ y.1) →
      ∀ x0, 0 < D' x0 →
      ∑ y ∈ D'.support.filter (fun y => 0 < D' y), (D' y : ka) * residueTraceAtPlace y φ = c0 := by
    intro b hb D' hD' hbT hφ' x0 hx0
    have hD0 : B.IsDivOf ka K (b - algebraMap ka K 0) D' := by rw [map_zero, sub_zero]; exact hD'
    obtain ⟨hh0, hr0⟩ := hTv ka K hK b hb 0 D' hD0 φ (fun y hy => hφ' y (ne_of_gt hy)) x0 hx0
    let := PlaceResidueAlgebra x0
    have hcv : IsLocalRing.residue x0.1 ⟨traceToAdjoinSimple (ka := ka) b φ, hh0⟩ =
        algebraMap ka (IsLocalRing.ResidueField x0.1) c0 := by
      show _ = IsLocalRing.residue x0.1 (BaseToValuationRing x0 c0)
      congr 1
      apply Subtype.ext
      simp [BaseToValuationRing, hc0, hbT]
    exact (algebraMap ka (IsLocalRing.ResidueField x0.1)).injective (hr0.symm.trans hcv)
  obtain ⟨x0, hx0⟩ := hpos
  obtain ⟨x1, hx1⟩ := hneg
  have hS0 := hval a hta D hD rfl hφD x0 hx0
  have hta' : Transcendental ka a⁻¹ := fun h => hta (IsAlgebraic.inv_iff.1 h)
  have hD' : B.IsDivOf ka K a⁻¹ (-D) := by
    intro V t ht
    rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]
  have hEq : IntermediateField.adjoin ka ({a⁻¹} : Set K) = IntermediateField.adjoin ka ({a} : Set K) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self ka a)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have := inv_mem (IntermediateField.mem_adjoin_simple_self ka a⁻¹)
      rwa [inv_inv] at this
  have hTr : traceToAdjoinSimple (ka := ka) a⁻¹ φ = traceToAdjoinSimple (ka := ka) a φ := by unfold traceToAdjoinSimple; rw [hEq]
  have hS1 := hval a⁻¹ hta' (-D) hD' hTr (fun y hy => hφD y (by simpa using hy)) x1 (by simp; omega)
  have hsum : ∑ y ∈ D.support, (D y : ka) * residueTraceAtPlace y φ = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not D.support (fun y => 0 < D y), hS0]
    have : ∑ y ∈ D.support.filter (fun y => ¬ 0 < D y), (D y : ka) * residueTraceAtPlace y φ =
        - ∑ y ∈ (-D).support.filter (fun y => 0 < (-D) y), ((-D) y : ka) * residueTraceAtPlace y φ := by
      rw [Finsupp.support_neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr ?_ (fun y _ => by simp)
      ext y
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by have h3 := Finsupp.mem_support_iff.1 h1; simp only [Finsupp.coe_neg, Pi.neg_apply] at h2 ⊢; omega⟩
    rw [this, hS1]
    ring
  let T : ka →+ ka := ∑ i ∈ Finset.range (Nat.log p (Nat.card ka)), (iterateFrobenius ka p i).toAddMonoidHom
  have hT : ∀ z, T z = ∑ i ∈ Finset.range (Nat.log p (Nat.card ka)), z ^ (p ^ i) := fun z => by
    simp [T, iterateFrobenius_def]
  have hTk : ∀ (k : ℤ) (z : ka), T ((k : ka) * z) = (k : ka) * T z := fun k z => by
    rw [hT, hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← iterateFrobenius_def (R := ka) p i (k : ka), map_intCast]
  have hfin : ((∑ y ∈ D.support, D y * (n y : ℤ) : ℤ) : ka) = 0 := by
    push_cast
    have := congrArg T hsum
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy' := Finsupp.mem_support_iff.1 hy
    rw [hTk, hT, ← absoluteTraceTower_holds p hp ka K hK y φ (hφD y hy') (n y) (hn y (heD y hy'))]
  exact (CharP.intCast_eq_zero_iff ka p _).1 hfin

theorem artinSchreierReciprocity_of_trace_of_uniformizer (hTi : TraceIntegralAtPlace) (hTv : TraceValueAtRationalPlace) (hU : RationalPlaceUniformizer) : ArtinSchreierReciprocity :=
  asRec_of asSh_holds (traceSumReciprocity_of_trace_properties hTi hTv hU)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
