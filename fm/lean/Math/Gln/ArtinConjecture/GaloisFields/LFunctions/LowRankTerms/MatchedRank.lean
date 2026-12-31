import Gln.ArtinConjecture.GaloisFields.LFunctions.LowRankTerms.ResidueIntegral
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowRankBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl

theorem matched_rank {m k₀ : ℕ} (rk : Fin m → ℕ) (rk' : Fin k₀ → ℕ) (μ : Fin m → Option (Fin k₀))
    (hE : ∀ a b, μ a = some b → rk a = rk' b) (hI : ∀ a a', μ a = μ a' → (μ a).isSome → a = a') :
    ∑ a ∈ Finset.univ.filter (fun a => (μ a).isSome), rk a ≤ ∑ b, rk' b := by
  let F : Option (Fin k₀) → ℕ := fun o => Option.elim o 0 rk'
  have h1 : ∑ a ∈ Finset.univ.filter (fun a => (μ a).isSome), rk a =
      ∑ a ∈ Finset.univ.filter (fun a => (μ a).isSome), F (μ a) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 ha).2
    simp [F, hb, hE a b hb]
  rw [h1, ← Finset.sum_image (g := μ) (f := F)]
  · calc ∑ o ∈ (Finset.univ.filter (fun a => (μ a).isSome)).image μ, F o ≤ ∑ o, F o :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ b, rk' b := by simp [F, Fintype.sum_option]
  · intro a ha a' ha' h
    exact hI a a' h (Finset.mem_filter.1 ha).2

theorem exp_sum {m k₀ : ℕ} (rk : Fin m → ℕ) (μ : Fin m → Option (Fin k₀)) (re : Fin m → ℝ) (σθ y : ℝ) (r r' : ℕ)
    (hsum : ∑ a, rk a = r + 1) (hMr : ∑ a ∈ Finset.univ.filter (fun a => (μ a).isSome), rk a ≤ r') (hr' : r' ≤ r)
    (hy : 0 ≤ y) (hσθ : 0 ≤ σθ) (hnone : ∀ a, μ a = none → re a = -y) (hsome : ∀ a, (μ a).isSome → re a ≤ σθ) :
    ∑ a, (rk a : ℝ) * re a ≤ r' * σθ - y := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => (μ a).isSome = true)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => (μ a).isSome = true)] at hsum
  set A := ∑ a ∈ Finset.univ.filter (fun a => (μ a).isSome), rk a with hA
  set B := ∑ a ∈ Finset.univ.filter (fun a => ¬ (μ a).isSome = true), rk a with hB
  have h1 : ∑ a ∈ Finset.univ.filter (fun a => (μ a).isSome = true), (rk a : ℝ) * re a ≤ σθ * A := by
    rw [hA, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have := hsome a (Finset.mem_filter.1 ha).2
    nlinarith [(Nat.cast_nonneg (rk a) : (0 : ℝ) ≤ rk a)]
  have h2 : ∑ a ∈ Finset.univ.filter (fun a => ¬ (μ a).isSome = true), (rk a : ℝ) * re a = -y * B := by
    rw [hB, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hn : μ a = none := by simpa using (Finset.mem_filter.1 ha).2
    rw [hnone a hn]; ring
  rw [h2]
  have hAB : (A : ℝ) + B = r + 1 := by exact_mod_cast hsum
  have hA' : (A : ℝ) ≤ r' := by exact_mod_cast hMr
  have hr'' : (r' : ℝ) ≤ r := by exact_mod_cast hr'
  nlinarith

end ArtinGaloisProofs.LowRankBound
