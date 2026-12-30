import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.MittagLefflerDescent
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace CoefficientLinearMap

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem unif_eq {V : C.CurvePlace₂} {t τ : C.F} (ht : B.IsUnif V t) (hτ : B.IsUnif V τ) :
    V.1.valuation t = V.1.valuation τ :=
  le_antisymm (hτ.2 t ht.1) (ht.2 τ hτ.1)

theorem const_val (V : C.CurvePlace₂) {a : Ω} (ha : a ≠ 0) : V.1.valuation (algebraMap Ω C.F a) = 1 := by
  have h := (ValuationSubring.valuation_eq_one_iff V.1 ⟨algebraMap Ω C.F a, V.2.1 a⟩).1
    (IsUnit.of_mul_eq_one (⟨algebraMap Ω C.F a⁻¹, V.2.1 _⟩ : V.1) (by
      ext; simp only [map_inv₀, Subring.coe_one]
      exact mul_inv_cancel₀ ((map_ne_zero _).2 ha)))
  exact h

theorem inL_of_mem {D : C.Dv} {f : C.F} (hf : f ∈ B.LSp D) : B.InL D f := by
  unfold B.LSp at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => intro V t ht; simp
  | add x y _ _ hx hy =>
    intro V t ht
    exact (Valuation.map_add _ _ _).trans (max_le (hx V t ht) (hy V t ht))
  | smul a x _ hx =>
    intro V t ht
    by_cases ha : a = 0
    · simp [ha]
    · rw [Algebra.smul_def, map_mul, const_val V ha, one_mul]
      exact hx V t ht

def cfL (V : C.CurvePlace₂) (t : C.F) (j : ℤ)
    (hlin : ∀ (b : Ω) (f f' : C.F), C.cf V t j (b • f + f') = b * C.cf V t j f + C.cf V t j f') :
    C.F →ₗ[Ω] Ω where
  toFun := C.cf V t j
  map_add' x y := by have := hlin 1 x y; rwa [one_smul, one_mul] at this
  map_smul' a x := by
    have h0 : C.cf V t j 0 = 0 := by
      have := hlin 1 0 0
      rw [one_smul, one_mul, add_zero] at this
      have h2 : C.cf V t j 0 + C.cf V t j 0 - C.cf V t j 0 = 0 := by rw [← this, sub_self]
      simpa using h2
    have := hlin a x 0
    rw [add_zero, h0, add_zero] at this
    rw [this]; rfl

end CoefficientLinearMap

open CoefficientLinearMap

theorem mittagLefflerDescent_holds : MittagLefflerDescent := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC ζ hζ1 hζ2 φ hφ
  have hCf := laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hτ : ∀ U ∈ ζ.support, ∃ τ ∈ C.FunctionSubfieldOver (k0 K k Ω), B.IsUnif U τ := fun U hU' => (hζ2 U hU').1
  choose! τ hτm hτu using hτ
  have hcfz : ∀ U ∈ ζ.support, ∀ f : C.F, (∀ j : ℤ, 0 < j → C.cf U (τ U) j f = 0) ↔
      U.1.valuation f ≤ 1 := by
    intro U hU' f
    have := ((hCf U (τ U) (hτu U hU')).2.2.1 f 0)
    simp only [neg_zero, zpow_zero] at this
    exact this.symm
  have hM : ∀ U ∈ ζ.support, ∃ M : ℕ, ∀ j : ℤ, (M : ℤ) < j → C.cf U (τ U) j (ζ U) = 0 := by
    intro U hU'
    have hex := (hCf U (τ U) (hτu U hU')).1 (ζ U)
    have h1 : ∃ a, C.IsExp U (τ U) (ζ U) a := hex.exists
    obtain ⟨M₀, hM₀, -⟩ := Classical.choose_spec h1
    refine ⟨M₀.toNat, fun j hj => ?_⟩
    unfold Cv.cf
    rw [dif_pos h1]
    exact hM₀ j (lt_of_le_of_lt (Int.self_le_toNat M₀) hj)
  choose! M hMc using hM
  let D : C.Dv := Finsupp.onFinset ζ.support (fun V => if V ∈ ζ.support then (M V : ℤ) else 0)
    (by intro V h; by_contra h'; exact h (if_neg h'))
  have hDV : ∀ V, D V = if V ∈ ζ.support then (M V : ℤ) else 0 := fun V => Finsupp.onFinset_apply
  have hφreg : ∀ V, ∀ t, B.IsUnif V t → V.1.valuation (φ - ζ V) ≤ 1 := by
    intro V t ht
    have h := hφ V t ht
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero] at h
    rwa [← Valuation.map_neg, neg_sub]
  have hφD : φ ∈ B.LSp D := by
    refine Submodule.subset_span (fun V t ht => ?_)
    rw [hDV]
    by_cases hV : V ∈ ζ.support
    · rw [if_pos hV, unif_eq ht (hτu V hV)]
      have hb := (hCf V (τ V) (hτu V hV)).2.2.1 φ (M V)
      refine hb.2 fun j hj => ?_
      have h0 : 0 < j := lt_of_le_of_lt (Int.natCast_nonneg _) hj
      have h1 := (hcfz V hV (φ - ζ V)).2 (hφreg V t ht) j h0
      have h2 := hMc V hV j hj
      have hl := (hCf V (τ V) (hτu V hV)).2.1 j 1 (φ - ζ V) (ζ V)
      rw [one_smul, sub_add_cancel] at hl
      rw [hl, h1, h2, mul_zero, zero_add]
    · rw [if_neg hV, neg_zero, zpow_zero]
      have h := hφreg V t ht
      rwa [Finsupp.notMem_support_iff.1 hV, sub_zero] at h
  have hDpt : ∀ V ∈ D.support, C.IsRationalPointOver (k0 K k Ω) V := by
    intro V hV
    rw [Finsupp.mem_support_iff, hDV] at hV
    by_contra h'
    exact hV (if_neg fun h => h' (hζ2 V h))
  have hJp := Jp_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC (k0 K k Ω) D hDpt
  have hφS : φ ∈ Submodule.span Ω ((B.LSp D : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)) := hJp.1 ▸ hφD
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hφS
  let L0 := ↥(k0 K k Ω)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L0 Ω)
    (LinearMap.ker_eq_bot.2 (algebraMap L0 Ω).injective)
  have hπb : ∀ b : L0, π (b : Ω) = b := fun b => by
    have := LinearMap.congr_fun hπ b
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.id_apply] at this
    exact this
  refine ⟨∑ i, ((π (f i) : L0) : Ω) • ((g i : C.F)), ?_, ?_⟩
  · refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (Or.inr ⟨_, (π (f i)).2, rfl⟩)) (g i).2.2
  · intro V t ht
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    by_cases hV : V ∈ ζ.support
    · rw [← Valuation.map_neg, neg_sub]
      refine (hcfz V hV _).1 fun j hj => ?_
      let Lc := cfL V (τ V) j ((hCf V (τ V) (hτu V hV)).2.1 j)
      have hφ0 : Lc (φ - ζ V) = 0 := (hcfz V hV (φ - ζ V)).2 (hφreg V t ht) j hj
      have hJc := fun (h : C.F) (hh : h ∈ C.FunctionSubfieldOver (k0 K k Ω)) =>
        hJp.2.1 V (τ V) h j (hζ2 V hV) (hτm V hV) (hτu V hV) hh
      let a : Fin n → L0 := fun i => ⟨Lc (g i), hJc _ (g i).2.2⟩
      let b : L0 := ⟨Lc (ζ V), hJc _ (hζ1 V)⟩
      have h0 : ∑ i, f i * ((a i : L0) : Ω) = (b : Ω) := by
        rw [← hfg, map_sub, map_sum] at hφ0
        simp only [map_smul, smul_eq_mul] at hφ0
        exact sub_eq_zero.1 hφ0
      have h1 := congrArg π h0
      rw [hπb, map_sum] at h1
      have h2 : ∑ i, a i * π (f i) = b := by
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show f i * ((a i : L0) : Ω) = a i • f i by rw [mul_comm, Algebra.smul_def]; rfl,
          map_smul, smul_eq_mul]
      show Lc (∑ i, ((π (f i) : L0) : Ω) • ((g i : C.F)) - ζ V) = 0
      rw [map_sub, map_sum]
      simp only [map_smul, smul_eq_mul]
      have h3 : ((∑ i, a i * π (f i) : L0) : Ω) = ∑ i, ((π (f i) : L0) : Ω) * Lc (g i) := by
        rw [IntermediateField.coe_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [IntermediateField.coe_mul, mul_comm]
      rw [← h3, h2]
      exact sub_self _
    · rw [Finsupp.notMem_support_iff.1 hV, zero_sub, Valuation.map_neg]
      have hmem : ∑ i, ((π (f i) : L0) : Ω) • ((g i : C.F)) ∈ B.LSp D :=
        sum_mem fun i _ => Submodule.smul_mem _ _ (g i).2.1
      have h := inL_of_mem hmem V t ht
      rwa [hDV, if_neg hV, neg_zero, zpow_zero] at h

end PadicSections.G.Mv
