import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.IntegralCoefficients

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem reduction_mem_span_and_value_specialises (H : IsReductionSetting k p C s u rd rp) {n : ℕ} (e : Fin n → C.F)
    (he : ∀ i, e i ∈ C.FunctionSubfieldOver (k0 K k Ω)) (hei : LinearIndependent Ω e) {a : C.F}
    (ha : a ∈ Submodule.span Ω (Set.range e)) (hau : a ∈ u) :
    rd ⟨a, hau⟩ ∈ Submodule.span Ω (Set.range e) ∧ ∀ x, (∀ i, e i ∈ (rp x).1) →
      a ∈ x.1 ∧ s.SpecializesTo₂ (C.vl x a) (C.vl (rp x) (rd ⟨a, hau⟩)) := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 ha
  have hc' : a = ∑ i, algebraMap Ω C.F (c i) * e i := by
    rw [← hc]; simp [Algebra.smul_def]
  have hcw := gauss_coeff_mem_of_sum_algebraMap_mul_mem H e he hei c (hc' ▸ hau)
  obtain ⟨hm, hrm⟩ := gauss_reduction_sum_algebraMap_mul_of_coeff_mem H e he c hcw
  have hrd : rd ⟨a, hau⟩ = ∑ i, algebraMap Ω C.F (s.ρ ⟨c i, hcw i⟩) * e i := by
    rw [show (⟨a, hau⟩ : u) = ⟨_, hm⟩ from Subtype.ext hc']; exact hrm
  refine ⟨?_, fun x hx => ?_⟩
  · rw [hrd]
    exact Submodule.sum_mem _ fun i _ => by
      rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hat := fun i => H.2.2.2.2.2 x (e i) (he i) (hx i)
  obtain ⟨hax, hvx⟩ := C.placeValue_sum_algebraMap_mul hF hΩ x c e (fun i => (hat i).1)
  obtain ⟨-, hvy⟩ := C.placeValue_sum_algebraMap_mul hF hΩ (rp x) (fun i => s.ρ ⟨c i, hcw i⟩) e hx
  refine ⟨hc' ▸ hax, ?_⟩
  rw [hrd, hvy, hc', hvx]
  have hmem : ∀ i, c i * C.vl x (e i) ∈ s.w := fun i => mul_mem (hcw i) (hat i).2.1
  refine ⟨sum_mem fun i _ => hmem i, ?_⟩
  have e1 : (⟨∑ i, c i * C.vl x (e i), sum_mem fun i _ => hmem i⟩ : s.w) =
      ∑ i, (⟨c i, hcw i⟩ * ⟨C.vl x (e i), (hat i).2.1⟩ : s.w) := by
    apply Subtype.ext
    rw [show ((∑ i, (⟨c i, hcw i⟩ * ⟨C.vl x (e i), (hat i).2.1⟩ : s.w) : s.w) : Ω) =
      ∑ i, ((⟨c i, hcw i⟩ * ⟨C.vl x (e i), (hat i).2.1⟩ : s.w) : Ω) from map_sum s.w.subtype _ _]
    rfl
  rw [e1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  congr 1
  exact (hat i).2.2

end

end PadicSections.G.ThetaVarieties
