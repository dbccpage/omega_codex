import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.IntegralLattice

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {L0 : IntermediateField K Ω}
  {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem exists_eq_const_add_mul_reduction_nonconstant (hRj : C.IsCurveReductionAlong L0 s u rd rp) (f : C.F) (hfu : f ∈ u) (κ : Ω) (hκ : κ ≠ 0)
    (hrdf : rd ⟨f, hfu⟩ = algebraMap Ω C.F κ) (hnc : f ∉ Set.range (algebraMap Ω C.F)) :
    ∃ (c a : Ω) (hcw : c ∈ s.w), s.ρ ⟨c, hcw⟩ ≠ 0 ∧ a ≠ 0 ∧ ∃ h : u,
      f = algebraMap Ω C.F c + algebraMap Ω C.F a * (h : C.F) ∧
        rd h ∉ Set.range (algebraMap Ω C.F) := by
  have h9 := hRj.2.2.2.2.2.2.2.2
  obtain ⟨n, b, hspan, -, hli⟩ := h9 (Submodule.span Ω {1, f})
    (FiniteDimensional.span_of_finite Ω (Set.toFinite _))
  have hmem : ∀ x ∈ Submodule.span Ω ({1, f} : Set C.F),
      ∃ α : Fin n → Ω, ∑ i, algebraMap Ω C.F (α i) * (b i : C.F) = x := by
    intro x hx
    rw [← hspan] at hx
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx
    exact ⟨α, by simpa [Algebra.smul_def] using hα⟩
  obtain ⟨α, hα⟩ := hmem 1 (Submodule.subset_span (by simp))
  obtain ⟨γ, hγ⟩ := hmem f (Submodule.subset_span (by simp))
  have hαw := coeff_mem_valuationRing_of_sum_mem_of_linearIndependent hRj b hli α (hα ▸ u.one_mem)
  have hγw := coeff_mem_valuationRing_of_sum_mem_of_linearIndependent hRj b hli γ (hγ ▸ hfu)
  obtain ⟨hα', hrdα⟩ := reduction_sum_algebraMap_mul hRj b α hαw
  obtain ⟨hγ', hrdγ⟩ := reduction_sum_algebraMap_mul hRj b γ hγw
  have e1 : (⟨_, hα'⟩ : u) = 1 := Subtype.ext hα
  have e2 : (⟨_, hγ'⟩ : u) = ⟨f, hfu⟩ := Subtype.ext hγ
  rw [e1, map_one] at hrdα
  rw [e2, hrdf] at hrdγ
  have hli' := Fintype.linearIndependent_iff.1 hli
  have hcoef : ∀ i, s.ρ ⟨γ i, hγw i⟩ = κ * s.ρ ⟨α i, hαw i⟩ := by
    intro i
    have := hli' (fun i => s.ρ ⟨γ i, hγw i⟩ - κ * s.ρ ⟨α i, hαw i⟩) (by
      have e : ∑ i, (s.ρ ⟨γ i, hγw i⟩ - κ * s.ρ ⟨α i, hαw i⟩) • rd (b i) =
          (∑ i, algebraMap Ω C.F (s.ρ ⟨γ i, hγw i⟩) * rd (b i)) -
            algebraMap Ω C.F κ * ∑ i, algebraMap Ω C.F (s.ρ ⟨α i, hαw i⟩) * rd (b i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_sub, map_mul]; ring
      rw [e, ← hrdγ, ← hrdα, mul_one, sub_self]) i
    exact sub_eq_zero.1 this
  obtain ⟨i0, hi0⟩ : ∃ i0, s.ρ ⟨α i0, hαw i0⟩ ≠ 0 := by
    by_contra hz
    push Not at hz
    apply one_ne_zero (α := C.F)
    rw [hrdα]; simp [hz]
  have hα0 : α i0 ≠ 0 := by
    intro h0; apply hi0
    have : (⟨α i0, hαw i0⟩ : s.w) = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hinv : (α i0)⁻¹ ∈ s.w := by
    by_contra h'; exact hi0 (specialization_eq_zero_of_inv_notMem s (hαw i0) h')
  have hρinv : s.ρ ⟨α i0, hαw i0⟩ * s.ρ ⟨(α i0)⁻¹, hinv⟩ = 1 := by
    rw [← map_mul]
    have : (⟨α i0, hαw i0⟩ : s.w) * ⟨(α i0)⁻¹, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hα0)
    rw [this, map_one]
  set c := γ i0 * (α i0)⁻¹ with hcdef
  have hcw : c ∈ s.w := s.w.mul_mem _ _ (hγw i0) hinv
  have hρc : s.ρ ⟨c, hcw⟩ = κ := by
    have : (⟨c, hcw⟩ : s.w) = ⟨γ i0, hγw i0⟩ * ⟨_, hinv⟩ := rfl
    rw [this, map_mul, hcoef, mul_assoc, hρinv, mul_one]
  set δ : Fin n → Ω := fun i => γ i - c * α i with hδdef
  have hδw : ∀ i, δ i ∈ s.w := fun i => sub_mem (hγw i) (mul_mem hcw (hαw i))
  have hδi0 : δ i0 = 0 := by
    simp only [hδdef, hcdef]; rw [mul_assoc, inv_mul_cancel₀ hα0, mul_one, sub_self]
  have hfδ : f - algebraMap Ω C.F c = ∑ i, algebraMap Ω C.F (δ i) * (b i : C.F) := by
    rw [← hγ]
    conv_lhs => rw [← mul_one (algebraMap Ω C.F c), ← hα]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hδdef, map_sub, map_mul]; ring
  obtain ⟨j1, hj1⟩ : ∃ j1, δ j1 ≠ 0 := by
    by_contra hz
    push Not at hz
    apply hnc
    refine ⟨c, ?_⟩
    have : f - algebraMap Ω C.F c = 0 := by rw [hfδ]; simp [hz]
    exact (sub_eq_zero.1 this).symm
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => s.w.valuation (δ i))
    ⟨j1, Finset.mem_univ _⟩
  have ha0 : δ j ≠ 0 := by
    intro h0
    have := hj j1 (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hj1 this
  have hβ : ∀ i, δ i / δ j ∈ s.w := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le
  obtain ⟨hy, hrdy⟩ := reduction_sum_algebraMap_mul hRj b (fun i => δ i / δ j) hβ
  refine ⟨c, δ j, hcw, by rw [hρc]; exact hκ, ha0, ⟨_, hy⟩, ?_, ?_⟩
  · rw [Finset.mul_sum]
    have : f = algebraMap Ω C.F c + (f - algebraMap Ω C.F c) := by ring
    rw [this, hfδ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ ha0]
  · rintro ⟨lam, hlam⟩
    rw [hrdy] at hlam
    have hz := hli' (fun i => s.ρ ⟨δ i / δ j, hβ i⟩ - lam * s.ρ ⟨α i, hαw i⟩) (by
      have e : ∑ i, (s.ρ ⟨δ i / δ j, hβ i⟩ - lam * s.ρ ⟨α i, hαw i⟩) • rd (b i) =
          (∑ i, algebraMap Ω C.F (s.ρ ⟨δ i / δ j, hβ i⟩) * rd (b i)) -
            algebraMap Ω C.F lam * ∑ i, algebraMap Ω C.F (s.ρ ⟨α i, hαw i⟩) * rd (b i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_sub, map_mul]; ring
      rw [e, ← hlam, ← hrdα, mul_one, sub_self])
    have z0 : (⟨δ i0 / δ j, hβ i0⟩ : s.w) = 0 := Subtype.ext (by simp [hδi0])
    have z1 : (⟨δ j / δ j, hβ j⟩ : s.w) = 1 := Subtype.ext (div_self ha0)
    have hz0 := hz i0
    have hz1 := hz j
    simp only [z0, z1, map_zero, map_one, zero_sub, neg_eq_zero, mul_eq_zero] at hz0 hz1
    rcases hz0 with h' | h'
    · rw [h', zero_mul, sub_zero] at hz1; exact one_ne_zero hz1
    · exact hi0 h'

end PadicSections.G.ThetaVarieties
