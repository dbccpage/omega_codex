import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.Commutation

noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

def SpanOverSubfield (k : FinitePadicSubfield l) {n : Type} (v : n → ℂ_[l]) : Submodule ℚ_[l] ℂ_[l] :=
  haveI : FiniteDimensional ℚ_[l] k.1 := k.2
  Submodule.span ℚ_[l] (Set.range fun p : Fin (Module.finrank ℚ_[l] k.1) × n =>
    ((Module.finBasis ℚ_[l] k.1 p.1 : k.1) : ℂ_[l]) * v p.2)

theorem finiteDimensional_spanOverSubfield (k : FinitePadicSubfield l) {n : Type} [Fintype n] (v : n → ℂ_[l]) :
    FiniteDimensional ℚ_[l] (SpanOverSubfield k v) :=
  FiniteDimensional.span_of_finite _ (Set.finite_range _)

theorem mem_span_of_mem_spanOverSubfield (k : FinitePadicSubfield l) {n : Type} [Fintype n] (v : n → ℂ_[l]) (x : ℂ_[l])
    (hx : x ∈ SpanOverSubfield k v) : x ∈ Submodule.span k.1 (Set.range v) := by
  have : FiniteDimensional ℚ_[l] k.1 := k.2
  unfold SpanOverSubfield at hx
  refine Submodule.span_induction (fun y hy => ?_) (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) (fun q y _ h => ?_) hx
  · obtain ⟨p, rfl⟩ := hy
    simp only
    have : ((Module.finBasis ℚ_[l] k.1 p.1 : k.1) : ℂ_[l]) * v p.2 =
        (Module.finBasis ℚ_[l] k.1 p.1 : k.1) • v p.2 := by rw [Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.2, rfl⟩)
  · have : q • y = (algebraMap ℚ_[l] k.1 q) • y := by rw [algebraMap_smul]
    rw [this]
    exact Submodule.smul_mem _ _ h

theorem mem_spanOverSubfield_of_mem_span (k : FinitePadicSubfield l) {n : Type} [Fintype n] (v : n → ℂ_[l]) (x : ℂ_[l])
    (hx : x ∈ Submodule.span k.1 (Set.range v)) : x ∈ SpanOverSubfield k v := by
  have : FiniteDimensional ℚ_[l] k.1 := k.2
  obtain ⟨c, hc, rfl⟩ := exists_coeffs_of_mem_span_range k v x hx
  refine Submodule.sum_mem _ fun i _ => ?_
  set e := Module.finBasis ℚ_[l] k.1
  have hci := congrArg (fun y : k.1 => (y : ℂ_[l])) (e.sum_repr ⟨c i, hc i⟩)
  simp only at hci
  rw [← hci, IntermediateField.coe_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun a _ => ?_
  have : ((e.repr ⟨c i, hc i⟩ a • e a : k.1) : ℂ_[l]) * v i =
      e.repr ⟨c i, hc i⟩ a • (((e a : k.1) : ℂ_[l]) * v i) := by
    rw [IntermediateField.coe_smul, smul_mul_assoc]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, i), rfl⟩)

end PadicSections.G.SectionDatumSenTheory
