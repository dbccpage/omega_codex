import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.ValueCriterion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem reduction_eq_self_of_mem_functionSubfieldOver {L0 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
    {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp) {L : IntermediateField K Ω}
    (hsL : ∀ c ∈ L, s.SpecializesTo₂ c c) : ∀ f ∈ C.FunctionSubfieldOver L, ∃ h : f ∈ u, rd ⟨f, h⟩ = f := by
  obtain ⟨-, hloc, h3, h4, -⟩ := hR
  intro f hf
  induction hf using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, hc, rfl⟩
    · exact h4 x (Subfield.subset_closure (Or.inl hx))
    · obtain ⟨hw, hρ⟩ := hsL c hc
      obtain ⟨h', hr⟩ := h3 c hw
      exact ⟨h', by rw [hr, hρ]⟩
  | one => exact ⟨u.one_mem, map_one rd⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨u.add_mem _ _ hx1 hy1, ?_⟩
    have := map_add rd ⟨x, hx1⟩ ⟨y, hy1⟩
    rw [hx2, hy2] at this
    exact this
  | neg x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨u.neg_mem _ hx1, ?_⟩
    have := map_neg rd ⟨x, hx1⟩
    rw [hx2] at this
    exact this
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨u.mul_mem _ _ hx1 hy1, ?_⟩
    have := map_mul rd ⟨x, hx1⟩ ⟨y, hy1⟩
    rw [hx2, hy2] at this
    exact this
  | inv x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    by_cases h0 : x = 0
    · subst h0
      simp only [inv_zero]
      exact ⟨u.zero_mem, map_zero rd⟩
    · have hunit : IsUnit (⟨x, hx1⟩ : u) := by
        have := hloc
        refine (isUnit_map_iff rd (⟨x, hx1⟩ : u)).1 ?_
        rw [hx2]; exact (Ne.isUnit h0)
      obtain ⟨w, hw⟩ := hunit
      have hmul : (x : C.F) * (((w⁻¹ : uˣ) : u) : C.F) = 1 := by
        have := congrArg (fun z : u => (z : C.F)) w.mul_inv
        rw [hw] at this
        simpa using this
      have hinv : (((w⁻¹ : uˣ) : u) : C.F) = x⁻¹ := eq_inv_of_mul_eq_one_right hmul
      refine ⟨hinv ▸ ((w⁻¹ : uˣ) : u).2, ?_⟩
      have e : (⟨x⁻¹, hinv ▸ ((w⁻¹ : uˣ) : u).2⟩ : u) = ((w⁻¹ : uˣ) : u) := Subtype.ext hinv.symm
      rw [e]
      have h1 : rd (w : u) * rd ((w⁻¹ : uˣ) : u) = 1 := by rw [← map_mul, w.mul_inv, map_one]
      rw [hw, hx2] at h1
      exact eq_inv_of_mul_eq_one_right h1

theorem value_specializes_along_reduction (hc : C.HasLaurentCoefficients) (hunif : ∀ V : C.CurvePlace₂, ∃ π : C.F, B.IsUnif V π)
    {L0 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
    {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp) {L : IntermediateField K Ω}
    (hsL : ∀ c ∈ L, s.SpecializesTo₂ c c) (hfixP : ∀ V : C.CurvePlace₂, C.IsRationalPointOver L V → rp V = V)
    (hpole : ∀ f ∈ C.FunctionSubfieldOver L, ∀ V : C.CurvePlace₂, f ∉ V.1 → C.IsRationalPointOver L V) :
    ∀ f ∈ C.FunctionSubfieldOver L, ∀ x : C.CurvePlace₂, (f ∈ (rp x).1 ↔ f ∈ x.1 ∧ C.vl x f ∈ s.w) ∧
      (f ∈ (rp x).1 → s.SpecializesTo₂ (C.vl x f) (C.vl (rp x) f)) := by
  have hfix := reduction_eq_self_of_mem_functionSubfieldOver hR hsL
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hR
  have reg : ∀ f ∈ C.FunctionSubfieldOver L, ∀ x' : C.CurvePlace₂, f ∈ (rp x').1 → f ∈ x'.1 := by
    intro f hf x' h
    by_contra hn
    have e := hfixP x' (hpole f hf x' hn)
    rw [e] at h
    exact hn h
  have fwd : ∀ f ∈ C.FunctionSubfieldOver L, ∀ x : C.CurvePlace₂, f ∈ (rp x).1 → s.SpecializesTo₂ (C.vl x f) (C.vl (rp x) f) := by
    intro f hf x hy
    obtain ⟨hu, hrd⟩ := hfix f hf
    have := (h8 ⟨f, hu⟩ (rp x) fun x' hx' => reg f hf x' (by rw [hx']; exact hy)).2 x rfl
    simp only [hrd] at this
    exact this
  intro f hf x
  refine ⟨⟨fun hy => ⟨reg f hf x hy, (fwd f hf x hy).1⟩, fun ⟨hx, hwf⟩ => ?_⟩, fwd f hf x⟩
  by_contra hn
  have hf0' : f ≠ 0 := fun h => hn (h ▸ (rp x).1.zero_mem)
  have hinv : f⁻¹ ∈ (rp x).1 := ((rp x).1.mem_or_inv_mem f).resolve_left hn
  have hinvL : f⁻¹ ∈ C.FunctionSubfieldOver L := (C.FunctionSubfieldOver L).inv_mem hf
  have hlt : (rp x).1.valuation f⁻¹ < 1 := by
    rw [map_inv₀]
    have : 1 < (rp x).1.valuation f := by
      rw [← not_le, (rp x).1.valuation_le_one_iff]; exact hn
    exact inv_lt_one_of_one_lt₀ this
  have hv0 : C.vl (rp x) f⁻¹ = 0 := by
    apply placeValue_eq_of_valuation_sub_lt_one; rw [map_zero, sub_zero]; exact hlt
  obtain ⟨hwi, hρi⟩ := fwd f⁻¹ hinvL x hinv
  have hinvx := reg f⁻¹ hinvL x hinv
  rw [hv0] at hρi
  obtain ⟨π, hπ⟩ := hunif x
  have hm := placeValue_mul hc hπ hx hinvx
  rw [mul_inv_cancel₀ hf0', placeValue_one₂] at hm
  have h1 : s.ρ ⟨C.vl x f * C.vl x f⁻¹, s.w.mul_mem _ _ hwf hwi⟩ = 1 := by
    have : (⟨C.vl x f * C.vl x f⁻¹, s.w.mul_mem _ _ hwf hwi⟩ : s.w) = 1 := Subtype.ext hm.symm
    rw [this, map_one]
  have h2 : s.ρ ⟨C.vl x f * C.vl x f⁻¹, s.w.mul_mem _ _ hwf hwi⟩ =
      s.ρ ⟨_, hwf⟩ * s.ρ ⟨_, hwi⟩ := by
    rw [← map_mul]; rfl
  rw [h2, hρi, mul_zero] at h1
  exact zero_ne_one h1

end Cv

end PadicSections.G.ThetaVarieties
