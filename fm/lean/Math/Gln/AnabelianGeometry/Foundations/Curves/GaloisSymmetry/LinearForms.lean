import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.NonunitPlace

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel B

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) [NeZero (qq X)]
  [Finite X.k] (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k)
  (ht : Idx X.J X.t → Kt)

theorem exists_linear_forms_cusp_valuation_ne_one (hL : IsFunField X.k Kt) (hnz : ∀ i, ht i ≠ 0) (hEy : LinearFactorProduct₃ yt Fs ≠ 0)
    (hFin : FiniteZerosAndPoles) (hq3 : 3 ≤ qq X) (ist : Idx X.J X.t)
    [Finite (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt)] :
    ∃ (ι : Type) (_ : Fintype ι) (l : ι → Idx X.J X.t → ℤ), (∀ o, l o ≠ 0) ∧
      (∀ x0 : Idx X.J X.t → ℕ, ∀ N : ℕ, (∀ o, ¬ (N : ℤ) ∣ ∑ i, l o i * (x0 i : ℤ)) →
        ¬ (N : ℤ) ∣ (x0 ist : ℤ) ∧
        (1 ≤ N → ∀ de ∉ ScalingGaloisElements X Kt yt ht, ∀ z : Kt, de (hpt X Kt ht x0) / hpt X Kt ht x0 ≠ z ^ N) ∧
        (1 ≤ N → ∀ v : ValuationSubring Kt, IsCuspValuation X Kt yt Fs ht v → ∀ u : Kt,
          v.valuation (hpt X Kt ht x0 ^ (qq X - 1) / u ^ N) ≠ 1)) := by
  classical
  have hF := hFin
  unfold FiniteZerosAndPoles at hF
  have hCS := hF X.k Kt inferInstance hL (LinearFactorProduct₃ yt Fs) hEy
  haveI := Fintype.ofFinite (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt)
  let S1 := hCS.toFinset.filter (fun v => IsCuspValuation X Kt yt Fs ht v)
  let S2 := (Finset.univ : Finset (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt)).filter
    (fun de => de ∉ ScalingGaloisElements X Kt yt ht)
  let l : Option (S1 ⊕ S2) → Idx X.J X.t → ℤ := fun o =>
    match o with
    | none => Pi.single ist 1
    | some (Sum.inl v) => fun i => ((qq X : ℤ) - 1) * OrderAtValuationSubring hL v.1 (ht i)
    | some (Sum.inr de) => fun i =>
        OrderAtValuationSubring hL (NonunitRatioPlace X Kt yt ht de.1) (de.1 (ht i) / ht i)
  have hq1 : ((qq X : ℤ) - 1) ≠ 0 := by
    have : (3 : ℤ) ≤ qq X := by exact_mod_cast hq3
    omega
  refine ⟨Option (S1 ⊕ S2), inferInstance, l, ?_, ?_⟩
  · intro o
    rcases o with _ | v | de
    · intro h
      have := congrFun h ist
      simp [l] at this
    · have hv := (Finset.mem_filter.1 v.2).2
      obtain ⟨i, hi⟩ := exists_valuation_ne_one_of_cusp X Kt yt Fs ht v.1 hv
      have hvT : v.1 ≠ ⊤ := hv.1
      have h0 := orderAtValuationSubring_one hL v.1 hvT (ht i) (hnz i) hi
      intro h
      have := congrFun h i
      simp only [l, Pi.zero_apply, mul_eq_zero] at this
      rcases this with h1 | h1
      · exact hq1 h1
      · exact h0 h1
    · have hde := (Finset.mem_filter.1 de.2).2
      obtain ⟨hPT, i, hi⟩ := nonunitRatioPlace_spec X Kt yt ht hL hnz de.1 hde
      have hr : de.1 (ht i) / ht i ≠ 0 :=
        div_ne_zero (fun h0 => hnz i (de.1.injective (h0.trans (map_zero _).symm))) (hnz i)
      have h0 := orderAtValuationSubring_one hL _ hPT _ hr hi
      intro h
      exact h0 (congrFun h i)
  · intro x0 N hN
    refine ⟨?_, ?_, ?_⟩
    · have := hN none
      simpa [l, Pi.single_apply] using this
    · intro hN1 de hde z hz
      have hmem : de ∈ S2 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hde⟩
      obtain ⟨hPT, -⟩ := nonunitRatioPlace_spec X Kt yt ht hL hnz de hde
      exact hN (some (Sum.inr ⟨de, hmem⟩))
        (dvd_sum_placeOrder_mul_of_div_eq_pow X Kt yt ht hL hnz _ hPT de x0 N hN1 z hz)
    · intro hN1 v hv u hu
      have hvT : v ≠ ⊤ := hv.1
      have hmem : v ∈ S1 := by
        refine Finset.mem_filter.2 ⟨?_, hv⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨hvT, ne_of_lt hv.2.2.1⟩
      exact hN (some (Sum.inl ⟨v, hmem⟩))
        (dvd_sum_placeOrder_of_valuation_eq_one X Kt ht hL hnz v hvT x0 N hN1 u hu)

end

end Hzk
end G
end PadicSections
