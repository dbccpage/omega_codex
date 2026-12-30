import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.PointwiseRecurrence

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def effectiveDivisorsVanishingOn (f : Finset (B.HPlace ka K)) (n : ℤ) : Set (B.HDiv ka K) :=
  {E | 0 ≤ E ∧ E.deg = n ∧ ∀ w ∈ f, E w = 0}

theorem hDiv_deg_sub₂ (E D : B.HDiv ka K) : (E - D).deg = E.deg - D.deg := by
  have := PadicSections.K.RiemannRochDimensionChain.deg_add (E - D) D
  rw [sub_add_cancel] at this; linarith

theorem finsum_effectiveDivisorsVanishingOn_sub_single (hfinE : ∀ n : ℤ, {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = n}.Finite)
    (f : Finset (B.HPlace ka K)) (v : B.HPlace ka K) (hvf : v ∉ f) (k : ℤ) (hk : 0 ≤ k)
    (G : B.HDiv ka K → PadicAlgCl l) (n : ℤ) :
    ∑ᶠ E ∈ effectiveDivisorsVanishingOn f n, (if k ≤ E v then G (E - Finsupp.single v k) else 0) =
      ∑ᶠ E ∈ effectiveDivisorsVanishingOn f (n - k * v.deg), G E := by
  have hS : ∀ m, (effectiveDivisorsVanishingOn f m).Finite := fun m =>
    (hfinE m).subset fun E hE => ⟨hE.1, hE.2.1⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ (hS n), finsum_mem_eq_finite_toFinset_sum _ (hS _),
    ← Finset.sum_filter]
  have hfv : ∀ w ∈ f, w ≠ v := fun w hw h => hvf (h ▸ hw)
  refine Finset.sum_nbij' (fun E => E - Finsupp.single v k) (fun E => E + Finsupp.single v k)
    ?_ ?_ ?_ ?_ ?_
  · intro E hE
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, effectiveDivisorsVanishingOn, Set.mem_ofPred_eq] at hE ⊢
    obtain ⟨⟨h0, hd, hf⟩, hkv⟩ := hE
    refine ⟨fun w => ?_, ?_, fun w hw => ?_⟩
    · by_cases hw : w = v
      · subst hw; simp; omega
      · simp [Finsupp.single_eq_of_ne hw]; exact h0 w
    · rw [hDiv_deg_sub₂, hd, hDiv_deg_single]
    · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (hfv w hw), sub_zero, hf w hw]
  · intro E hE
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, effectiveDivisorsVanishingOn, Set.mem_ofPred_eq] at hE ⊢
    obtain ⟨h0, hd, hf⟩ := hE
    refine ⟨⟨fun w => ?_, ?_, fun w hw => ?_⟩, ?_⟩
    · by_cases hw : w = v
      · subst hw; simp; have := h0 w; simp at this; omega
      · simp [Finsupp.single_eq_of_ne hw]; exact h0 w
    · rw [PadicSections.K.RiemannRochDimensionChain.deg_add, hd, hDiv_deg_single]; ring
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (hfv w hw), add_zero, hf w hw]
    · have := h0 v; simp at this; simp; omega
  · intro E _; simp
  · intro E _; simp
  · intro E _; rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem weightedDivisorSum_recurrence : WeightedDivisorSumRecurrence := by
  intro l _ ka K _ _ _ pi la ch hla _ hfinE f T v hvT hvf n
  have hS : ∀ m, (effectiveDivisorsVanishingOn f m).Finite := fun m =>
    (hfinE m).subset fun E hE => ⟨hE.1, hE.2.1⟩
  have hA : ∀ (T' : Finset (B.HPlace ka K)) (m : ℤ),
      weightedDivisorSum pi la ch f T' m = ∑ᶠ E ∈ effectiveDivisorsVanishingOn f m, weightedDivisorSummand pi la ch T' E := fun _ _ => rfl
  have h1 := finsum_effectiveDivisorsVanishingOn_sub_single hfinE f v hvf 1 zero_le_one (weightedDivisorSummand pi la ch T) n
  have h2 := finsum_effectiveDivisorsVanishingOn_sub_single hfinE f v hvf 2 (by norm_num) (weightedDivisorSummand pi la ch T) n
  rw [one_mul] at h1
  rw [hA, hA, hA, hA, ← h1, ← h2, finsum_mem_eq_finite_toFinset_sum _ (hS n),
    finsum_mem_eq_finite_toFinset_sum _ (hS n), finsum_mem_eq_finite_toFinset_sum _ (hS n),
    finsum_mem_eq_finite_toFinset_sum _ (hS n), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun E hE => ?_
  simp only [Set.Finite.mem_toFinset, effectiveDivisorsVanishingOn, Set.mem_ofPred_eq] at hE
  have hE0 : 0 ≤ E v := hE.1 v
  have hg : weightedDivisorSummand pi la ch (insert v T) E = weightedDivisorSummand pi la ch T E * placeWeightAtOrder v (E v) := by
    unfold weightedDivisorSummand; rw [Finset.prod_insert hvT]; ring
  rw [hg]
  exact whittakerZeta_pointwise_recurrence hla pi ch T v hvT E hE0

end FunctionFieldLFunctionRoots
end G
end PadicSections
