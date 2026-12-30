import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.Linearity
import Gln.AnabelianGeometry.Foundations.Curves.LinearDescent.LinearProjection
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section L

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem laurentCoeff_sub (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (V : C.CurvePlace₂)
    (t : C.F) (ht : B.IsUnif V t) (j : ℤ) (x y : C.F) :
    C.cf V t j (x - y) = C.cf V t j x - C.cf V t j y := by
  have h := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht).2.1 j (-1) y x
  rw [neg_one_smul, neg_add_eq_sub, neg_one_mul, neg_add_eq_sub] at h
  exact h

theorem laurentCoeff_sum_smul (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (V : C.CurvePlace₂)
    (t : C.F) (ht : B.IsUnif V t) (j : ℤ) {n : ℕ} (b : Fin n → Ω) (f : Fin n → C.F) :
    C.cf V t j (∑ i, b i • f i) = ∑ i, b i * C.cf V t j (f i) := by
  have hl := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht).2.1 j
  have h0 : C.cf V t j 0 = 0 := by
    have := hl 1 0 0
    rw [one_smul, add_zero, one_mul] at this
    exact left_eq_add.1 this
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hl, ih]

theorem exists_function_sub_regular_of_orthogonal_forms (hRs : ResidueStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (ξ : C.CurvePlace₂ →₀ C.F) (hξ : IsRationalRepartition k C ξ) (hperp : ∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.pr ξ h = 0) :
    ∃ φ ∈ C.FunctionSubfieldOver (k0 K k Ω), ∀ V : C.CurvePlace₂, ξ V - φ ∈ V.1 := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨F, hF⟩ := (((hRs p K k Ω hp hU C hC Δ).2.2.2 0).1 ξ).2 (by simpa using hperp)
  have hFV : ∀ V, ξ V - F ∈ V.1 := fun V => by
    apply (ValuationSubring.valuation_le_one_iff _ _).1
    have := hF V (un C V) (isUnif_chosen_uniformizer hC.1 V)
    simpa using this
  have hm : ∀ V, ∃ m : ℕ, ∀ τ : C.F, B.IsUnif V τ → V.1.valuation (ξ V) ≤ V.1.valuation τ ^ (-(m : ℤ)) := by
    intro V
    by_cases h0 : ξ V = 0
    · exact ⟨0, fun τ hτ => by rw [h0, Valuation.map_zero]; exact zero_le⟩
    obtain ⟨D, hD⟩ := PadicSections.G.CapCntZ.div_exists hC.1 h0
    refine ⟨(-(D V)).toNat, fun τ hτ => ?_⟩
    rw [hD V τ hτ]
    exact (valuation_uniformizer_zpow_le_iff₂ hτ _ _).2 (by omega)
  choose m hm using hm
  set T := ξ.support
  set Dp : C.Dv := ∑ V ∈ T, Finsupp.single V (m V : ℤ) with hDp
  have hDpapp : ∀ V, Dp V = if V ∈ T then (m V : ℤ) else 0 := by
    intro V
    rw [hDp, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hFL : F ∈ B.LSp Dp := by
    refine PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.2 (fun V τ hτ => ?_)
    have hvt := B.Voc_unif_ne_zero V hτ
    have h1 : V.1.valuation (ξ V - F) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 (hFV V)
    have h2 : V.1.valuation F ≤ max (V.1.valuation (ξ V)) (V.1.valuation (ξ V - F)) := by
      have := Valuation.map_sub V.1.valuation (ξ V) (ξ V - F)
      rwa [sub_sub_cancel] at this
    rw [hDpapp]
    split_ifs with hV
    · refine h2.trans (max_le (hm V τ hτ) (h1.trans ?_))
      exact one_le_zpow_of_nonpos₀ (zero_lt_iff.2 hvt) hτ.1.le (by omega)
    · have : ξ V = 0 := Finsupp.notMem_support_iff.1 hV
      rw [this, zero_sub, Valuation.map_neg] at h1
      simpa using h1
  have hJp := (Jp_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC (k0 K k Ω) Dp (fun V hV => hξ V |>.2 (by
    intro h0; apply Finsupp.mem_support_iff.1 hV
    rw [hDpapp]; split_ifs with h
    · exact absurd h0 (Finsupp.mem_support_iff.1 h)
    · rfl)))
  rw [hJp.1] at hFL
  obtain ⟨n, a, φs, hsum⟩ := Submodule.mem_span_set'.1 hFL
  obtain ⟨π, hπ⟩ := exists_linearMap_apply_one_eq_one (k0 K k Ω)
  have hπc : ∀ c ∈ k0 K k Ω, ((π c : k0 K k Ω) : Ω) = c := by
    intro c hc
    have : π ((⟨c, hc⟩ : k0 K k Ω) • (1 : Ω)) = (⟨c, hc⟩ : k0 K k Ω) • π 1 := π.map_smul _ _
    rw [hπ, smul_eq_mul, mul_one] at this
    have e : ((⟨c, hc⟩ : k0 K k Ω) • (1 : Ω)) = c := by rw [Algebra.smul_def, mul_one]; rfl
    calc ((π c : k0 K k Ω) : Ω) = ((π ((⟨c, hc⟩ : k0 K k Ω) • (1 : Ω)) : k0 K k Ω) : Ω) := by
          rw [e]
      _ = c := by rw [this]
  set φ : C.F := ∑ i, ((π (a i) : k0 K k Ω) : Ω) • (φs i : C.F) with hφ
  have hφL : φ ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem_functionsOver_constants _ (π (a i)).2) (φs i).2.2
  have hφD : φ ∈ B.LSp Dp := sum_mem fun i _ => Submodule.smul_mem _ _ (φs i).2.1
  refine ⟨φ, hφL, fun V => ?_⟩
  by_cases hV : V ∈ T
  · obtain ⟨t, htL, ht⟩ := (hξ V).2 (Finsupp.mem_support_iff.1 hV) |>.1
    have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht
    apply (ValuationSubring.valuation_le_one_iff _ _).1
    have key : ∀ j : ℤ, 0 < j → C.cf V t j (ξ V - φ) = 0 := by
      intro j hj
      have hFj : C.cf V t j (ξ V - F) = 0 :=
        (hcf.2.2.1 _ 0).1 (by rw [neg_zero, zpow_zero]; exact
          (ValuationSubring.valuation_le_one_iff _ _).2 (hFV V)) j hj
      rw [laurentCoeff_sub hp hU hC V t ht, ← hsum, laurentCoeff_sum_smul hp hU hC V t ht] at hFj
      rw [laurentCoeff_sub hp hU hC V t ht, hφ, laurentCoeff_sum_smul hp hU hC V t ht]
      have hk : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), C.cf V t j f ∈ k0 K k Ω := fun f hf =>
        hJp.2.1 V t f j ((hξ V).2 (Finsupp.mem_support_iff.1 hV)) htL ht hf
      have hξk := hk _ (hξ V).1
      have e := congrArg (fun z => ((π z : k0 K k Ω) : Ω)) (sub_eq_zero.1 hFj)
      rw [hπc _ hξk] at e
      rw [e, sub_eq_zero, map_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hki := hk _ (φs i).2.2
      have : a i * C.cf V t j (φs i) = (⟨_, hki⟩ : k0 K k Ω) • a i := by
        rw [Algebra.smul_def]; simp [mul_comm]
      rw [this, π.map_smul, smul_eq_mul]
      push_cast
      ring
    have := (hcf.2.2.1 (ξ V - φ) 0).2 key
    rwa [neg_zero, zpow_zero] at this
  · have h0 : ξ V = 0 := Finsupp.notMem_support_iff.1 hV
    rw [h0, zero_sub]
    refine neg_mem ((ValuationSubring.valuation_le_one_iff _ _).1 ?_)
    have := (PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hφD) V (un C V) (isUnif_chosen_uniformizer hC.1 V)
    rw [hDpapp, if_neg hV] at this
    simpa using this

end L

end PadicSections.G.Mv
