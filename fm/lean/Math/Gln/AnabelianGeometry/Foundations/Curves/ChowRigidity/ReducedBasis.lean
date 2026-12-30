import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.IntegralBasisStatement
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Uniformizers
import Gln.AnabelianGeometry.Foundations.Curves.LinearDescent.LinearProjection
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Descent
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.RegularFunctionsConstant

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem principalRiemannRochSpanDescent_holds : PrincipalRiemannRochSpanDescent := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L Z N hZ hOvr
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  obtain ⟨ψ, hψ0, hψ⟩ := hZ
  have hPt0 : C.IsRationalPointOver ⊥ C.inf := hC.2.2.2.2.2.2.2.1
  have hPtL : C.IsRationalPointOver L C.inf :=
    (placeDivisorSecondStatement_holds p K k Ω hp hU C hC L C.inf).2 fun f hf hfV =>
      (bot_le : (⊥ : IntermediateField K Ω) ≤ L) ((placeDivisorSecondStatement_holds p K k Ω hp hU C hC ⊥ C.inf).1 hPt0 f hf hfV)
  obtain ⟨τ, hτF, hτ⟩ := hPt0.1
  have hτL : τ ∈ C.FunctionSubfieldOver L := FL_mono₂ C bot_le hτF
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC C.inf τ hτ
  have hjp := (JacobianConstruction.jp p K k Ω hp hU C hC L 0 (by simp)).2.1
  have hline : ∀ f ∈ B.LSp Z, ∃ a : Ω, f = a • ψ⁻¹ := by
    intro f hf
    have hin := mem_riemannRochSpace_iff_inL₃.1 hf
    have hreg : ∀ V : C.CurvePlace₂, f * ψ ∈ V.1 := by
      intro V
      obtain ⟨t, ht⟩ := hbase.2.1 V
      rw [← V.1.valuation_le_one_iff, map_mul, hψ V t ht]
      have h1 := hin V t ht
      have hpos : 0 < V.1.valuation t ^ (Z V) := zpow_pos (zero_lt_iff.2 (valuation_ne_zero_of_isUnif₆ V ht)) _
      calc V.1.valuation f * V.1.valuation t ^ (Z V)
          ≤ V.1.valuation t ^ (-(Z V)) * V.1.valuation t ^ (Z V) := by gcongr
        _ = 1 := by rw [← zpow_add₀ (valuation_ne_zero_of_isUnif₆ V ht), neg_add_cancel, zpow_zero]
    obtain ⟨a, ha⟩ := PadicSections.V.regularEverywhereConstant_holds Ω C.F hF (f * ψ) hreg
    refine ⟨a, ?_⟩
    rw [Algebra.smul_def, ha, mul_assoc, mul_inv_cancel₀ hψ0, mul_one]
  have hψi : ψ⁻¹ ∈ B.LSp Z := by
    refine mem_riemannRochSpace_iff_inL₃.2 fun V t ht => ?_
    rw [map_inv₀, hψ V t ht, ← zpow_neg]
  have hZN : ∀ f ∈ B.LSp Z, f ∈ B.LSp (Z + C.nInf N) := by
    intro f hf
    have hin := mem_riemannRochSpace_iff_inL₃.1 hf
    refine mem_riemannRochSpace_iff_inL₃.2 fun V t ht => le_trans (hin V t ht) ?_
    refine (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (valuation_ne_zero_of_isUnif₆ V ht)) ht.1).2 ?_
    simp only [Finsupp.add_apply, Cv.nInf, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs <;> omega
  set W := B.LSp (Z + C.nInf N)
  set S : Set C.F := (W : Set C.F) ∩ C.FunctionSubfieldOver L
  obtain ⟨bs, hbS, hbspan, hbli⟩ := exists_linearIndependent Ω S
  have hψW : ψ⁻¹ ∈ Submodule.span Ω bs := by
    rw [hbspan, ← hOvr]; exact hZN _ hψi
  have hψW' : ψ⁻¹ ∈ Submodule.span Ω (Set.range ((↑) : bs → C.F)) := by
    rwa [Subtype.range_coe]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hψW'
  have hcne : c ≠ 0 := by
    intro h0
    rw [h0, Finsupp.sum_zero_index] at hc
    exact inv_ne_zero hψ0 hc.symm
  obtain ⟨v₀, hv₀⟩ := Finsupp.ne_iff.1 hcne
  obtain ⟨π₀, hπ₀⟩ := exists_linearMap_apply_one_eq_one L
  set π : Ω →ₗ[L] L := π₀.comp ((c v₀)⁻¹ • LinearMap.id) with hπdef
  have hπ : ∀ x : Ω, π x = π₀ ((c v₀)⁻¹ * x) := fun x => rfl
  have hπv : π (c v₀) = 1 := by rw [hπ, inv_mul_cancel₀ hv₀, hπ₀]
  set w' : C.F := ∑ v ∈ c.support, ((π (c v) : L) : Ω) • (v : C.F) with hw'
  have hvS : ∀ v : bs, (v : C.F) ∈ S := fun v => hbS v.2
  have hw'L : w' ∈ C.FunctionSubfieldOver L := by
    refine sum_mem fun v _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (Or.inr ⟨_, (π (c v)).2, rfl⟩)) (hvS v).2
  have hw'W : w' ∈ W := sum_mem fun v _ => W.smul_mem _ (hvS v).1
  have hw'0 : w' ≠ 0 := by
    intro h0
    have hli' := (linearIndependent_iff.1 hbli) (Finsupp.mapRange (fun a => ((π a : L) : Ω))
      (by simp) c) (by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
        exact h0)
    have := congrArg (fun g => g v₀) hli'
    simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply, hπv] at this
    simp at this
  have hψcf : ∀ j, Z C.inf < j → C.cf C.inf τ j ψ⁻¹ = 0 :=
    (hcf.2.2.1 ψ⁻¹ (Z C.inf)).1 (by
      have := mem_riemannRochSpace_iff_inL₃.1 hψi C.inf τ hτ
      exact this)
  have hlin : ∀ j : ℤ, C.cf C.inf τ j w' = π (C.cf C.inf τ j ψ⁻¹) := by
    intro j
    have hcfsum : ∀ (s : Finset bs) (e : bs → Ω), C.cf C.inf τ j (∑ v ∈ s, e v • (v : C.F)) =
        ∑ v ∈ s, e v * C.cf C.inf τ j v := by
      intro s e
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have := hcf.2.1 j 1 0 0
        simp only [one_smul, add_zero, one_mul] at this
        linear_combination -this
      | insert v s hv ih =>
        rw [Finset.sum_insert hv, Finset.sum_insert hv, hcf.2.1 j, ih]
    have hval : ∀ v : bs, C.cf C.inf τ j v ∈ L := fun v => hjp C.inf τ (v : C.F) j hPtL hτL hτ (hvS v).2
    rw [hw', hcfsum, ← hc, Finsupp.sum, hcfsum, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : c v * C.cf C.inf τ j v = (⟨C.cf C.inf τ j v, hval v⟩ : L) • c v := by
      rw [Algebra.smul_def]; exact mul_comm _ _
    rw [e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul]
    exact mul_comm _ _
  have hw'Z : w' ∈ B.LSp Z := by
    have hinW := mem_riemannRochSpace_iff_inL₃.1 hw'W
    refine mem_riemannRochSpace_iff_inL₃.2 fun V t ht => ?_
    by_cases hV : V = C.inf
    · subst hV
      have h1 : C.inf.1.valuation w' ≤ C.inf.1.valuation τ ^ (-(Z C.inf)) :=
        (hcf.2.2.1 w' (Z C.inf)).2 fun j hj => by rw [hlin j, hψcf j hj, map_zero, ZeroMemClass.coe_zero]
      have hτt : C.inf.1.valuation τ = C.inf.1.valuation t :=
        le_antisymm (ht.2 _ hτ.1) (hτ.2 _ ht.1)
      rwa [hτt] at h1
    · have := hinW V t ht
      simpa [Finsupp.add_apply, Cv.nInf, Finsupp.smul_apply, Finsupp.single_apply, Ne.symm hV] using this
  unfold Cv.IsSpannedOverSubfield
  apply le_antisymm
  · intro f hf
    obtain ⟨a, rfl⟩ := hline f hf
    obtain ⟨b', hb'⟩ := hline w' hw'Z
    have hb0 : b' ≠ 0 := by rintro rfl; rw [zero_smul] at hb'; exact hw'0 hb'
    have : a • ψ⁻¹ = (a / b') • w' := by rw [hb', smul_smul, div_mul_cancel₀ _ hb0]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hw'Z, hw'L⟩)
  · exact Submodule.span_le.2 fun x hx => hx.1

end PadicSections.G.Mv
