import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.FractionField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ResidueMap

noncomputable section

namespace PadicSections.G.ThetaVarieties

def ResidueFieldEmbedding₂ {Ω : Type} [Field Ω] (s : Sp Ω) : IsLocalRing.ResidueField s.w →+* Ω :=
  Ideal.Quotient.lift _ s.ρ (fun a ha => by
    by_contra h
    have hu : IsUnit (s.ρ a) := (isUnit_iff_ne_zero).2 h
    haveI := s.loc
    exact ha (isUnit_of_map_unit s.ρ a hu))

theorem residueFieldEmbedding₂_res {Ω : Type} [Field Ω] (s : Sp Ω) (o : s.w) :
    ResidueFieldEmbedding₂ s (IsLocalRing.residue s.w o) = s.ρ o := by
  unfold ResidueFieldEmbedding₂
  exact Ideal.Quotient.lift_mk _ _ _

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F] [Algebra K F]
  [IsScalarTower K Ω F]

theorem exists_sum_eq_algebraMap_mul_integral_coeff {F₀ : Subfield F} {s : Sp Ω} {M : Subring F} {red : M →+* F}
    (hH : IsCoefficientwiseReduction F₀ s M red) {n : ℕ} (b : Fin n → F) (c : Fin n → Ω)
    (hb : ∀ i, b i ∈ F₀) (hbi : LinearIndependent Ω b) (hne : ∃ i, c i ≠ 0) :
    ∃ (a : Ω) (m : M), red m ≠ 0 ∧ (∑ i, algebraMap Ω F (c i) * b i) = algebraMap Ω F a * m ∧
      ∀ i, ∃ d ∈ s.w, c i = a * d := by
  classical
  obtain ⟨i0, hi0⟩ := hne
  have hnon : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => s.w.valuation (c i)) hnon
  have hj0 : c j ≠ 0 := by
    intro h0
    have := hj i0 (Finset.mem_univ _)
    rw [h0, Valuation.map_zero] at this
    exact hi0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le'))
  let c' : Fin n → Ω := fun i => c i / c j
  have hc' : ∀ i, c' i ∈ s.w := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff]
    simp only [c', map_div₀]
    exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le'
  obtain ⟨hm, hred⟩ := hH n b c' hb hc'
  refine ⟨c j, ⟨_, hm⟩, ?_, ?_, fun i => ⟨c' i, hc' i, by simp [c', mul_div_cancel₀ _ hj0]⟩⟩
  · rw [hred]
    intro h0
    have := (Fintype.linearIndependent_iff.1 hbi)
      (fun i => s.ρ ⟨c' i, hc' i⟩) (by simpa [Algebra.smul_def] using h0) j
    have h1 : (⟨c' j, hc' j⟩ : s.w) = 1 := Subtype.ext (by simp [c', div_self hj0])
    rw [h1, map_one] at this
    exact one_ne_zero this
  · simp only [c']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hj0]

theorem exists_mul_eq_algebraMap_mul_reduction_ne_zero {F₀ : Subfield F} {s : Sp Ω} {M : Subring F} {red : M →+* F}
    (hH : IsCoefficientwiseReduction F₀ s M red) (hK0 : ∀ c : K, algebraMap K F c ∈ F₀)
    (hli : ∀ (n : ℕ) (b : Fin n → F), (∀ i, b i ∈ F₀) → LinearIndependent K b →
      LinearIndependent Ω b)
    (htop : ∀ x : F, x ∈ Subfield.closure ((F₀ : Set F) ∪ Set.range (algebraMap Ω F))) :
    ∀ f : F, f ≠ 0 → ∃ (c : Ω) (m n : M), red m ≠ 0 ∧ red n ≠ 0 ∧
      f * (n : F) = algebraMap Ω F c * (m : F) := by
  intro f hf
  obtain ⟨a, ha, b, hb, hb0, e⟩ := exists_mul_eq_mem_span_subfield F₀ htop f
  have ha0 : a ≠ 0 := by rw [← e]; exact mul_ne_zero hf hb0
  have key : ∀ x ∈ Submodule.span Ω (F₀ : Set F), x ≠ 0 →
      ∃ (α : Ω) (m : M), red m ≠ 0 ∧ x = algebraMap Ω F α * m := by
    intro x hx hx0
    obtain ⟨n, bb, c, hbb, hbi, rfl⟩ := exists_linearIndependent_sum_repr_of_mem_span F₀ hK0 hx
    have hne : ∃ i, c i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hx0 (by simp [hall])
    exact exists_sum_eq_algebraMap_mul_reduction_ne_zero hH bb c hbb (hli n bb hbb hbi) hne
  obtain ⟨α, m, hm, rfl⟩ := key a ha ha0
  obtain ⟨β, m', hm', rfl⟩ := key b hb hb0
  have hβ : β ≠ 0 := by rintro rfl; simp at hb0
  refine ⟨α / β, m, m', hm, hm', ?_⟩
  have hβF : algebraMap Ω F β ≠ 0 := (map_ne_zero _).2 hβ
  apply mul_left_cancel₀ hβF
  rw [map_div₀]
  field_simp
  linear_combination e

end PadicSections.G.ThetaVarieties
