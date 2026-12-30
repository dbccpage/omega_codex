import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialization.DivisorFromRiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.IndependentRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.CartierRankReduction.IndependentReductions
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem functionsOver_bot_le_baseFunctionField₂ (C : Cv K Ω) (hC : C.IsCurveModel) : C.FunctionSubfieldOver ⊥ ≤ C.F₀ := by
  refine Subfield.closure_le.2 ?_
  rintro x (hx | ⟨a, ha, rfl⟩)
  · exact hx
  · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
    rw [← IsScalarTower.algebraMap_apply]
    exact hC.2.2.2.1 c

theorem specialization_residue_eq_of_to_iff {s₁ s₂ : Sp Ω} {E : IntermediateField K Ω}
    (hTo : ∀ a ∈ E, ∀ b, s₁.SpecializesTo₂ a b ↔ s₂.SpecializesTo₂ a b) {a : Ω} (ha : a ∈ E) (h₁ : a ∈ s₁.w) :
    ∃ h₂ : a ∈ s₂.w, s₂.ρ ⟨a, h₂⟩ = s₁.ρ ⟨a, h₁⟩ :=
  (hTo a ha _).mp ⟨h₁, rfl⟩

theorem exists_div_mem_valuationSubring (w : ValuationSubring Ω) {ι : Type} [Fintype ι] (a : ι → Ω)
    (h : ∃ i, a i ≠ 0) : ∃ j, a j ≠ 0 ∧ ∀ i, a i / a j ∈ w := by
  obtain ⟨i₀, hi₀⟩ := h
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => w.valuation (a i))
    ⟨i₀, Finset.mem_univ _⟩
  have hj0 : a j ≠ 0 := by
    intro h0
    have := hj i₀ (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hi₀ ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  refine ⟨j, hj0, fun i => ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff]
  have hv : w.valuation (a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hj0
  calc w.valuation (a i / a j) = w.valuation (a i) * (w.valuation (a j))⁻¹ := by
        rw [map_div₀, div_eq_mul_inv]
    _ ≤ w.valuation (a j) * (w.valuation (a j))⁻¹ := by
        gcongr
        exact hj i (Finset.mem_univ _)
    _ = 1 := mul_inv_cancel₀ hv

theorem reduction_inv₂ {C : Cv K Ω} {u : ValuationSubring C.F} {rd : u →+* C.F} {y : C.F}
    (h : y ∈ u) (hu : IsUnit (⟨y, h⟩ : u)) :
    ∃ h' : y⁻¹ ∈ u, rd ⟨y⁻¹, h'⟩ = (rd ⟨y, h⟩)⁻¹ := by
  obtain ⟨v, hv⟩ := hu
  have e1 : (y : C.F) * ((v⁻¹ : uˣ) : u) = 1 := by
    have := congrArg (fun z : u => (z : C.F)) v.mul_inv
    simpa [hv] using this
  have e2 : ((v⁻¹ : uˣ) : u) = (y⁻¹ : C.F) := (eq_inv_of_mul_eq_one_right e1)
  refine ⟨e2 ▸ ((v⁻¹ : uˣ) : u).2, ?_⟩
  have e3 : (⟨y⁻¹, e2 ▸ ((v⁻¹ : uˣ) : u).2⟩ : u) = ((v⁻¹ : uˣ) : u) := Subtype.ext e2.symm
  rw [e3]
  have e4 : rd (v : u) * rd ((v⁻¹ : uˣ) : u) = 1 := by rw [← map_mul, v.mul_inv, map_one]
  rw [show (⟨y, h⟩ : u) = (v : u) from hv.symm]
  exact eq_inv_of_mul_eq_one_right e4

theorem normalized_combination_isUnit {C : Cv K Ω} {L0 : IntermediateField K Ω} {s : Sp Ω}
    {u : ValuationSubring C.F} {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp)
    {ι : Type} [Fintype ι] (b : ι → Ω) (x : ι → C.F) (hx : ∀ i, x i ∈ C.F₀)
    (hli : LinearIndependent Ω x) (hb : ∀ i, b i ∈ s.w) (j : ι) (hbj : b j = 1) :
    ∃ h : (∑ i, algebraMap Ω C.F (b i) * x i) ∈ u,
      rd ⟨_, h⟩ = ∑ i, algebraMap Ω C.F (s.ρ ⟨b i, hb i⟩) * x i ∧ IsUnit (⟨_, h⟩ : u) := by
  obtain ⟨h, e⟩ := reduction_sum_const_mul hR x hx b hb
  refine ⟨h, e, ?_⟩
  have hne : rd ⟨_, h⟩ ≠ 0 := by
    rw [e]
    intro h0
    have h0' : ∑ i, s.ρ ⟨b i, hb i⟩ • x i = 0 := by simpa [Algebra.smul_def] using h0
    have := Fintype.linearIndependent_iff.mp hli _ h0' j
    have h1 : (⟨b j, hb j⟩ : s.w) = 1 := Subtype.ext hbj
    rw [h1, map_one] at this
    exact one_ne_zero this
  have := hR.2.1
  exact isUnit_of_map_unit rd _ (Ne.isUnit hne)

end

end PadicSections.G.Mv
