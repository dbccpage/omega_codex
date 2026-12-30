import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineData.GeneratorProducts
noncomputable section
open Classical Filter Pointwise
namespace PadicSections.G.LocalCurveModels.Q
section A
variable {K : Type} [CommRing K] (A : Subring K)

theorem forall_mul_mem_iff_span {ι : Type} (v : ι → K) (s : K) :
    (∀ q, s * v q ∈ A) ↔ ∀ x ∈ Submodule.span A (Set.range v), s * x ∈ A := by
  constructor
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨q, rfl⟩ := hx; exact h q
    | zero => rw [mul_zero]; exact A.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact A.add_mem hx hy
    | smul a x _ hx => rw [Algebra.smul_def, mul_left_comm]; exact A.mul_mem a.2 hx
  · intro h q; exact h _ (Submodule.subset_span ⟨q, rfl⟩)

theorem forall_mul_mem_iff_of_span_eq {ι ι' : Type} (v : ι → K) (w : ι' → K)
    (h : Submodule.span A (Set.range v) = Submodule.span A (Set.range w)) (s : K) :
    (∀ q, s * v q ∈ A) ↔ ∀ q, s * w q ∈ A := by
  rw [forall_mul_mem_iff_span, forall_mul_mem_iff_span, h]

theorem span_range_prod_eq_prod_span {ι : Type} [Fintype ι] {m : ℕ} (F : ι → Fin m → K) :
    Submodule.span A (Set.range fun σ : ι → Fin m => ∏ i, F i (σ i)) = ∏ i, Submodule.span A (Set.range (F i)) := by
  rw [Submodule.prod_span]
  congr 1
  ext x
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨fun i => F i (σ i), fun _ => ⟨σ _, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose σ hσ using fun i => hg (Finset.mem_univ i)
    exact ⟨σ, Finset.prod_congr rfl fun i _ => hσ i⟩

theorem span_factorProducts_eq_prod_pow {n m : ℕ} (N : ℕ) (F : Fin n → Fin m → K) (hm : 0 < m) (h1 : ∀ i, F i ⟨0, hm⟩ = 1) :
    Submodule.span A (Set.range (FactorProducts N F)) = ∏ i, Submodule.span A (Set.range (F i)) ^ N := by
  have hr : Set.range (FactorProducts N F) = Set.range fun σ : Fin n × Fin N → Fin m => ∏ p, F p.1 (σ p) := by
    unfold FactorProducts
    rw [Fin.range_cons]
    have e := (Fintype.equivFin (Fin n × Fin N → Fin m)).symm.surjective.range_comp (fun σ : Fin n × Fin N → Fin m => ∏ p, F p.1 (σ p))
    simp only [Function.comp_def] at e
    rw [e]
    refine Set.insert_eq_of_mem ⟨fun _ => ⟨0, hm⟩, ?_⟩
    simp [h1]
  rw [hr, span_range_prod_eq_prod_span A (fun p : Fin n × Fin N => F p.1), Fintype.prod_prod_type]
  simp [Finset.prod_const]

theorem forall_mul_factorProducts_mem_iff {n : ℕ} (N : ℕ) (α : Fin n → K) (F1 : Fin n → Fin 2 → K) (F2 : Fin n → Fin 4 → K)
    (h1 : ∀ i, F1 i 0 = 1) (h2 : ∀ i, F2 i 0 = 1)
    (hs : ∀ i, Submodule.span A (Set.range fun q => α i * F1 i q) = Submodule.span A (Set.range (F2 i))) (s : K) :
    (∀ q, s * FactorProducts N F2 q ∈ A) ↔ ∀ q, s * (∏ i, α i) ^ N * FactorProducts N F1 q ∈ A := by
  simp_rw [mul_assoc s]
  refine forall_mul_mem_iff_of_span_eq A _ (fun q => (∏ i, α i) ^ N * FactorProducts N F1 q) ?_ s
  have hw : Set.range (fun q => (∏ i, α i) ^ N * FactorProducts N F1 q) = {(∏ i, α i) ^ N} * Set.range (FactorProducts N F1) := by
    rw [Set.singleton_mul, ← Set.range_comp]; rfl
  have hP : Submodule.span A {(∏ i, α i) ^ N} = ∏ i, Submodule.span A {α i} ^ N := by
    rw [← Set.singleton_pow, ← Submodule.span_pow, Finset.prod_pow, Submodule.prod_span]
    congr 2
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [Set.singleton_one]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, Set.singleton_mul_singleton]
  rw [hw, ← Submodule.span_mul_span, span_factorProducts_eq_prod_pow A N F2 (by norm_num) h2, span_factorProducts_eq_prod_pow A N F1 (by norm_num) h1, hP,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_pow, Submodule.span_mul_span, ← hs i, Set.singleton_mul, ← Set.range_comp]
  rfl
end A
