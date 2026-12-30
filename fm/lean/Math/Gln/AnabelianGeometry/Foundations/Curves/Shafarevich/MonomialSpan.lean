import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.IsomorphicReductions

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.B _root_.PadicSections.V IsLocalRing

variable {E L : Type} [Field E] [Field L] [Algebra E L] {T : Finset L}

def mono (D : DegreeOnePlaceMulTable E L T) (a : ℕ × Fin (D.m + 1)) : L := D.x ^ a.1 * D.om a.2

def MonomialSpanSubmodule (D : DegreeOnePlaceMulTable E L T) : Submodule E L := Submodule.span E (Set.range (mono D))

theorem mono_mem (D : DegreeOnePlaceMulTable E L T) (a : ℕ × Fin (D.m + 1)) : mono D a ∈ MonomialSpanSubmodule D :=
  Submodule.subset_span ⟨a, rfl⟩

theorem om_mem_Sp (D : DegreeOnePlaceMulTable E L T) (k : Fin (D.m + 1)) : D.om k ∈ MonomialSpanSubmodule D := by
  have : mono D (0, k) = D.om k := by simp [mono]
  rw [← this]; exact mono_mem D _

theorem x_pow_mul_mem_monomialSpan (D : DegreeOnePlaceMulTable E L T) (n : ℕ) {y : L} (hy : y ∈ MonomialSpanSubmodule D) : D.x ^ n * y ∈ MonomialSpanSubmodule D := by
  induction hy using Submodule.span_induction with
  | mem y hy' =>
    obtain ⟨a, rfl⟩ := hy'
    have : D.x ^ n * mono D a = mono D (n + a.1, a.2) := by simp only [mono]; ring
    rw [this]; exact mono_mem D _
  | zero => simp
  | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem eval_mul_mem (D : DegreeOnePlaceMulTable E L T) (P : Polynomial (UnitsClosureSubring D.Z)) {y : L} (hy : y ∈ MonomialSpanSubmodule D) :
    P.eval₂ ((algebraMap E L).comp (UnitsClosureSubring D.Z).subtype) D.x * y ∈ MonomialSpanSubmodule D := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_mul]
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [mul_assoc, RingHom.comp_apply, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (x_pow_mul_mem_monomialSpan D n hy)

theorem mono_mul_mem (D : DegreeOnePlaceMulTable E L T) (a b : ℕ × Fin (D.m + 1)) : mono D a * mono D b ∈ MonomialSpanSubmodule D := by
  have h : mono D a * mono D b = D.x ^ (a.1 + b.1) * (D.om a.2 * D.om b.2) := by simp only [mono]; ring
  rw [h, D.rel.2]
  exact x_pow_mul_mem_monomialSpan D _ (Submodule.sum_mem _ fun k _ => eval_mul_mem D _ (om_mem_Sp D k))

theorem mul_mem (D : DegreeOnePlaceMulTable E L T) {y z : L} (hy : y ∈ MonomialSpanSubmodule D) (hz : z ∈ MonomialSpanSubmodule D) : y * z ∈ MonomialSpanSubmodule D := by
  induction hy using Submodule.span_induction with
  | mem y hy' =>
    obtain ⟨a, rfl⟩ := hy'
    induction hz using Submodule.span_induction with
    | mem z hz' => obtain ⟨b, rfl⟩ := hz'; exact mono_mul_mem D a b
    | zero => simp
    | add z w _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul r z _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | zero => simp
  | add y w _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul r y _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

theorem one_mem (D : DegreeOnePlaceMulTable E L T) : (1 : L) ∈ MonomialSpanSubmodule D := by
  rw [← D.rel.1]; exact om_mem_Sp D 0

def MonomialSpanSubalgebra (D : DegreeOnePlaceMulTable E L T) : Subalgebra E L :=
  (MonomialSpanSubmodule D).toSubalgebra (one_mem D) (fun _ _ => mul_mem D)

theorem adj_le (D : DegreeOnePlaceMulTable E L T) : Algebra.adjoin E (insert D.x (Set.range D.om)) ≤ MonomialSpanSubalgebra D := by
  rw [Algebra.adjoin_le_iff]
  rintro _ (rfl | ⟨i, rfl⟩)
  · show D.x ∈ MonomialSpanSubmodule D
    have : mono D (1, 0) = D.x := by simp [mono, D.rel.1]
    rw [← this]; exact mono_mem D _
  · exact om_mem_Sp D i

theorem quot (D : DegreeOnePlaceMulTable E L T) (f : L) : ∃ r ∈ MonomialSpanSubmodule D, ∃ s ∈ MonomialSpanSubmodule D, f = r / s := by
  have hf : f ∈ IntermediateField.adjoin E (insert D.x (Set.range D.om)) := by rw [D.gen]; trivial
  obtain ⟨r, hr, s, hs, h⟩ := (IntermediateField.mem_adjoin_iff_div).1 hf
  exact ⟨r, adj_le D hr, s, adj_le D hs, h⟩

end PadicSections.G.ReductionWithoutDefect
