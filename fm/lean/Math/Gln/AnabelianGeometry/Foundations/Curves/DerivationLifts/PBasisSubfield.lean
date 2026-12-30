import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.PBasisSpanInverse

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def PBasisSpanSubfield {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) {p : ℕ}
    (hp : p.Prime) {t : C.F} {L : IntermediateField K Ω} (ht : t ∈ C.FunctionSubfieldOver L) : Subfield C.F where
  carrier := {x | IsPBasisCombination C p t L x}
  mul_mem' := fun ha hb => isPBasisCombination_mul ht ha hb
  one_mem' := by
    have := isPBasisCombination_algebraMap (C := C) (t := t) (L := L) 1 L.one_mem hp.pos
    simpa using this
  add_mem' := fun ha hb => isPBasisCombination_add ha hb
  zero_mem' := isPBasisCombination_zero
  neg_mem' := fun ha => isPBasisCombination_neg ha
  inv_mem' := fun _ ha => isPBasisCombination_inv hp ht ha

theorem isPBasisCombination_of_mem_functionField {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (hd : HasDerivationPBasis p Δ) (L : IntermediateField K Ω) :
    ∀ x ∈ C.FunctionSubfieldOver L, IsPBasisCombination C p Δ.t₀ L x := by
  have ht : Δ.t₀ ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inl Δ.h₀)
  have hle : C.FunctionSubfieldOver L ≤ PBasisSpanSubfield C hp ht := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · intro f hf
      exact isPBasisCombination_of_mem_baseFunctionField hp hU hC Δ hd L hf
    · rintro _ ⟨c, hc, rfl⟩
      exact isPBasisCombination_algebraMap c hc hp.pos
  exact fun x hx => hle hx

def CoefficientDerivationLift {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (p : ℕ) (t : C.F)
    (L : IntermediateField K Ω) (D : Ω → Ω) (x : C.F) : C.F :=
  if h : ∃ v : C.F, ∃ (ι : Type) (_ : Fintype ι) (a : ι → Ω) (y : ι → C.F) (j : ι → Fin p),
      (∀ i, a i ∈ L) ∧ (∀ i, y i ∈ C.FunctionSubfieldOver L) ∧ x = PBasisCombinationValue p t a y j ∧
        v = PBasisCombinationValue p t (fun i => D (a i)) y j
  then Classical.choose h else 0

theorem pBasisCombinationValue_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {p : ℕ}
    {t : C.F} {ι : Type} [Fintype ι] (c c' : ι → Ω) (y : ι → C.F) (j : ι → Fin p) :
    PBasisCombinationValue p t (fun i => c i + c' i) y j =
      PBasisCombinationValue p t c y j + PBasisCombinationValue p t c' y j := by
  unfold PBasisCombinationValue
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_add]; ring

theorem derivation_pBasisCombinationValue {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (hd : HasDerivationPBasis p Δ) (L : IntermediateField K Ω)
    {D : Ω → Ω} (hD : DerOn L.toSubfield D) {ι : Type} [Fintype ι] (a : ι → Ω) (y : ι → C.F)
    (j : ι → Fin p) (ha : ∀ i, a i ∈ L) (hy : ∀ i, y i ∈ C.FunctionSubfieldOver L) :
    CoefficientDerivationLift C p Δ.t₀ L D (PBasisCombinationValue p Δ.t₀ a y j) =
      PBasisCombinationValue p Δ.t₀ (fun i => D (a i)) y j := by
  have hD0 : D 0 = 0 := by
    have := (hD 0 L.zero_mem 0 L.zero_mem).2.1
    rw [add_zero] at this
    linear_combination (-1 : Ω) * this
  have hDneg : ∀ c ∈ L, D (-c) = -D c := by
    intro c hc
    have := (hD c hc (-c) (L.neg_mem hc)).2.1
    rw [add_neg_cancel, hD0] at this
    linear_combination (-1 : Ω) * this
  have h : ∃ v : C.F, ∃ (ι : Type) (_ : Fintype ι) (a' : ι → Ω) (y' : ι → C.F) (j' : ι → Fin p),
      (∀ i, a' i ∈ L) ∧ (∀ i, y' i ∈ C.FunctionSubfieldOver L) ∧
        PBasisCombinationValue p Δ.t₀ a y j = PBasisCombinationValue p Δ.t₀ a' y' j' ∧
        v = PBasisCombinationValue p Δ.t₀ (fun i => D (a' i)) y' j' :=
    ⟨_, ι, inferInstance, a, y, j, ha, hy, rfl, rfl⟩
  unfold CoefficientDerivationLift
  rw [dif_pos h]
  obtain ⟨ι₀, _, a₀, y₀, j₀, ha₀, hy₀, hx₀, hv₀⟩ := Classical.choose_spec h
  rw [hv₀]
  have hw := pBasisCombinationValue_derivation_eq_zero hp hU hC Δ hd L hD (ι := ι₀ ⊕ ι) (Sum.elim a₀ (fun i => -a i))
    (Sum.elim y₀ y) (Sum.elim j₀ j) (by rintro (i | i) <;> simp [ha₀, ha, L.neg_mem])
    (by rintro (i | i) <;> simp [hy₀, hy]) (by
      unfold PBasisCombinationValue at hx₀ ⊢
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, map_neg, neg_mul, Finset.sum_neg_distrib]
      rw [← hx₀, add_neg_cancel])
  unfold PBasisCombinationValue at hw ⊢
  rw [Fintype.sum_sum_type] at hw
  simp only [Sum.elim_inl, Sum.elim_inr] at hw
  have e5 : ∑ i : ι, algebraMap Ω C.F (D (-a i)) * y i ^ p * Δ.t₀ ^ (j i : ℕ) =
      -∑ i : ι, algebraMap Ω C.F (D (a i)) * y i ^ p * Δ.t₀ ^ (j i : ℕ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hDneg _ (ha i), map_neg, neg_mul, neg_mul]
  rw [e5] at hw
  linear_combination hw

end PadicSections.G.Mv
