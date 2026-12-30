import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.GeneratorProducts
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q
section S
variable {K : Type} [CommRing K] (A : Subring K)

theorem forall_mul_mem_iff_forall_span_mul_mem {ι : Type} (v : ι → K) (s : K) :
    (∀ i, s * v i ∈ A) ↔ ∀ m ∈ Submodule.span A (Set.range v), s * m ∈ A := by
  refine ⟨fun h m hm => ?_, fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx =>
    have : s * (c • x) = (c : K) * (s * x) := by rw [Subring.smul_def]; ring
    rw [this]; exact mul_mem c.2 hx

theorem forall_mul_mem_iff_of_span_eq_mul_span {ι ι' : Type} (t : ι → K) (t' : ι' → K) (e : K)
    (h : Submodule.span A (Set.range t) = Submodule.span A {e} * Submodule.span A (Set.range t')) (s : K) :
    (∀ i, s * t i ∈ A) ↔ ∀ i, s * e * t' i ∈ A := by
  have h2 : Submodule.span A {e} * Submodule.span A (Set.range t') = Submodule.span A (Set.range fun i => e * t' i) := by
    rw [Submodule.span_mul_span, Set.singleton_mul, ← Set.range_comp]; rfl
  rw [forall_mul_mem_iff_forall_span_mul_mem A t s, h, h2, ← forall_mul_mem_iff_forall_span_mul_mem A _ s]
  simp only [mul_assoc]

theorem span_factorProducts_eq_prod {n : ℕ} (N : ℕ) (F : Fin n → Fin 4 → K) (h0 : ∀ i, F i 0 = 1) :
    Submodule.span A (Set.range (FactorProducts N F)) = ∏ p : Fin n × Fin N, Submodule.span A (Set.range (F p.1)) := by
  rw [Submodule.prod_span]
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨q, rfl⟩
    refine Submodule.subset_span ((Set.mem_fintype_prod _ _).2 ?_)
    refine Fin.cases ?_ (fun q => ?_) q
    · exact ⟨fun p => 1, fun p => ⟨0, h0 p.1⟩, by simp [FactorProducts]⟩
    · exact ⟨fun p => F p.1 ((Fintype.equivFin _).symm q p), fun p => ⟨_, rfl⟩, by simp [FactorProducts]⟩
  · refine Submodule.span_mono ?_
    intro v hv
    obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_prod _ _).1 hv
    choose c hc using hg
    refine ⟨Fin.succ (Fintype.equivFin _ c), ?_⟩
    simp [FactorProducts, hc]

theorem span_four_eq_span_pair_mul_span_pair (g₁ g₂ : K) :
    Submodule.span A (Set.range ![1, g₁, g₂, g₁ * g₂]) =
      Submodule.span A (Set.range ![1, g₁]) * Submodule.span A (Set.range ![1, g₂]) := by
  rw [Submodule.span_mul_span]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨q, rfl⟩
    refine Submodule.subset_span ?_
    fin_cases q
    · exact ⟨1, ⟨0, rfl⟩, 1, ⟨0, rfl⟩, by simp⟩
    · exact ⟨g₁, ⟨1, rfl⟩, 1, ⟨0, rfl⟩, by simp⟩
    · exact ⟨1, ⟨0, rfl⟩, g₂, ⟨1, rfl⟩, by simp⟩
    · exact ⟨g₁, ⟨1, rfl⟩, g₂, ⟨1, rfl⟩, by simp⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨i', rfl⟩, rfl⟩
    refine Submodule.subset_span ?_
    fin_cases i <;> fin_cases i'
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨3, by simp⟩

end S
end PadicSections.G.LocalCurveModels.Q
