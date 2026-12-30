import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LocalQuotientStatement
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.RegularAwayFromPoint
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.PolesAtOnePoint
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03

noncomputable section

open Classical

namespace PadicSections.G.ValueSumLinearDisjoint

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.RegularFunctionValues

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem value_sum_smul [IsAlgClosed Ω] (C : Cv k Ω) (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) {n : ℕ}
    (a : Fin n → Ω) (f : Fin n → C.F) (hf : ∀ i, f i ∈ V.1) :
    C.vl V (∑ i, a i • f i) = ∑ i, a i * C.vl V (f i) := by
  have key : ∀ s : Finset (Fin n), C.vl V (∑ i ∈ s, a i • f i) = ∑ i ∈ s, a i * C.vl V (f i) ∧
      (∑ i ∈ s, a i • f i) ∈ V.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, V.1.zero_mem⟩
      simp only [Finset.sum_empty]
      exact PadicSections.G.RiemannRochSpaceRational.curveValue_eq_of_valuation_sub_lt_one C V 0 0 (by simp)
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      have hmem : a j • f j ∈ V.1 := by
        rw [Algebra.smul_def]
        exact V.1.mul_mem _ _ (V.2.1 _) (hf j)
      refine ⟨?_, V.1.add_mem _ _ hmem ih.2⟩
      rw [curveValue_add C hF V _ _ hmem ih.2, curveValue_smul C hF V _ _ (hf j), ih.1]
  simpa using (key Finset.univ).1

theorem exists_mul_unit_eq_mem_adjoin_inter (p : ℕ) (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (C : Cv k Ω) (hC : C.IsCurveModel)
    (F1 P : Subfield C.F) (hyp249 : P ≤ F1) (hPK : P ≤ C.FunctionSubfieldOver (k0 k k Ω)) (V : C.CurvePlace₂)
    (hV : C.IsRationalPointOver (k0 k k Ω) V) (h : C.F) (hh : h ∈ C.FunctionSubfieldOver (k0 k k Ω)) (b₂ c₂ : C.F)
    (hb : b₂ ∈ Submodule.span Ω ((P : Set C.F) ∩ (V.1 : Set C.F)))
    (hc : c₂ ∈ Submodule.span Ω ((P : Set C.F) ∩ (V.1 : Set C.F)))
    (hvl : C.vl V c₂ = 1) (hhc : h * c₂ = b₂) :
    ∃ b c : C.F, b ∈ Algebra.adjoin k ((F1 : Set C.F) ∩ (V.1 : Set C.F)) ∧
      c ∈ Algebra.adjoin k ((F1 : Set C.F) ∩ (V.1 : Set C.F)) ∧
      V.1.valuation c = 1 ∧ h * c = b := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  obtain ⟨nb, β, bb, hbb⟩ := Submodule.mem_span_set'.1 hb
  obtain ⟨nc, γ, cc, hcc⟩ := Submodule.mem_span_set'.1 hc
  set K0 := k0 k k Ω
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K0 Ω)
    (LinearMap.ker_eq_bot.2 (algebraMap K0 Ω).injective)
  have hπ1 : ∀ z : K0, π (algebraMap K0 Ω z) = z := fun z => by
    have := congrArg (fun g => g z) hπ
    simpa using this
  let a : Fin (nb + nc) → Ω := Fin.append β (fun j => -γ j)
  let x : Fin (nb + nc) → C.F := Fin.append (fun i => (bb i : C.F)) (fun j => h * (cc j : C.F))
  have hx : ∀ i, x i ∈ C.FunctionSubfieldOver K0 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [x, Fin.append_left]
      exact hPK (bb i).2.1
    · simp only [x, Fin.append_right]
      exact Subfield.mul_mem _ hh (hPK (cc j).2.1)
  have hsum : ∑ i, a i • x i = 0 := by
    rw [Fin.sum_univ_add]
    simp only [a, x, Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib]
    rw [hbb]
    have : ∑ j, γ j • (h * (cc j : C.F)) = h * c₂ := by
      rw [← hcc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm]
    rw [this, hhc, add_neg_cancel]
  have hLD := PadicSections.G.ThetaVarieties.placeDivisorFirstStatement_holds p k k Ω hp hU C hC K0 π (nb + nc) a x hx hsum
  set b' := ∑ i, ((π (β i) : K0) : Ω) • (bb i : C.F) with hb'
  set c' := ∑ j, ((π (γ j) : K0) : Ω) • (cc j : C.F) with hc'
  have hhc' : h * c' = b' := by
    rw [Fin.sum_univ_add] at hLD
    simp only [a, x, Fin.append_left, Fin.append_right, map_neg, IntermediateField.coe_neg,
      neg_smul, Finset.sum_neg_distrib] at hLD
    have e1 : ∑ j, ((π (γ j) : K0) : Ω) • (h * (cc j : C.F)) = h * c' := by
      rw [hc', Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm]
    rw [e1] at hLD
    exact (eq_of_sub_eq_zero (by rw [← sub_eq_add_neg] at hLD; exact hLD)).symm
  have hccV : ∀ j, (cc j : C.F) ∈ V.1 := fun j => (cc j).2.2
  have hvlc' : C.vl V c' = 1 := by
    rw [hc', value_sum_smul C hF V _ _ hccV]
    have hw : ∀ j, C.vl V (cc j) ∈ K0 := fun j =>
      PadicSections.G.GeneratorsFromValues.value_mem_of_rationalPoint C K0 V hV _ (hPK (cc j).2.1) (hccV j)
    have h2 : C.vl V c₂ = ∑ j, γ j * C.vl V (cc j) := by
      rw [← hcc, value_sum_smul C hF V _ _ hccV]
    have h3 : ∀ j, ((π (γ j) : K0) : Ω) * C.vl V (cc j) =
        ((π (C.vl V (cc j) * γ j) : K0) : Ω) := by
      intro j
      let w : ↥K0 := ⟨C.vl V (cc j), hw j⟩
      have e : C.vl V (cc j) * γ j = w • γ j := rfl
      rw [e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, mul_comm]
    simp_rw [h3]
    rw [← IntermediateField.coe_sum, ← map_sum]
    have h4 : ∑ j, C.vl V (cc j) * γ j = algebraMap K0 Ω 1 := by
      rw [map_one, ← hvl, h2]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h4, hπ1]
    rfl
  have hcv : V.1.valuation c' = 1 := by
    have h1 := valuation_sub_curveValue_lt_one C hF V c' (V.1.sum_mem fun j _ => by
      rw [Algebra.smul_def]; exact V.1.mul_mem _ _ (V.2.1 _) (hccV j))
    rw [hvlc', map_one] at h1
    have := Valuation.map_eq_of_sub_lt V.1.valuation (h := h1)
    rw [this, map_one]
  have hmem : ∀ (n : ℕ) (μ : Fin n → Ω) (y : Fin n → C.F), (∀ i, μ i ∈ K0) →
      (∀ i, y i ∈ P ∧ y i ∈ V.1) →
      ∑ i, μ i • y i ∈ Algebra.adjoin k ((F1 : Set C.F) ∩ (V.1 : Set C.F)) := by
    intro n μ y hμ hy
    refine Subalgebra.sum_mem _ fun i _ => ?_
    obtain ⟨κ, hκ⟩ := hμ i
    rw [← hκ, show (IsScalarTower.toAlgHom k k Ω).toRingHom κ = algebraMap k Ω κ from rfl,
      algebraMap_smul]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin
      (show y i ∈ (F1 : Set C.F) ∩ (V.1 : Set C.F) from ⟨hyp249 (hy i).1, (hy i).2⟩)) κ
  refine ⟨b', c', hmem _ _ _ (fun i => (π (β i)).2) (fun i => (bb i).2),
    hmem _ _ _ (fun j => (π (γ j)).2) (fun j => (cc j).2), hcv, hhc'⟩

end PadicSections.G.ValueSumLinearDisjoint
