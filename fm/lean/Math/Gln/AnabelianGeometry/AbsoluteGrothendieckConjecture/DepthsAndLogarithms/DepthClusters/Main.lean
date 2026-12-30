import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.DepthClusters.LayerCake
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.DepthClusters.LaminarFamilies
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.DepthClusters.DepthClasses

namespace AbsoluteGrothendieck.ConfigurationProductFibres.TA

noncomputable def positiveDepthValues {e m : ℕ} (g : Fin e → Fin m → Fin m → ℝ) : Finset ℝ :=
  ((Finset.univ : Finset (Fin e × Fin m × Fin m)).image (fun x => g x.1 x.2.1 x.2.2)).filter (0 < ·)

theorem pos_of_mem_positiveDepthValues {e m : ℕ} (g : Fin e → Fin m → Fin m → ℝ) {τ : ℝ} (h : τ ∈ positiveDepthValues g) : 0 < τ :=
  (Finset.mem_filter.1 h).2

theorem depth_mem_insert_zero_positiveDepthValues {e m : ℕ} (g : Fin e → Fin m → Fin m → ℝ) (s : Fin e) (i j : Fin m)
    (h0 : 0 ≤ g s i j) : g s i j ∈ insert 0 (positiveDepthValues g) := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨(s, i, j), Finset.mem_univ _, rfl⟩, h⟩)

def isDepthClusterTriple {e m : ℕ} (g : Fin e → Fin m → Fin m → ℝ) (x : Fin e × positiveDepthValues g × Finset (Fin m)) : Prop :=
  2 ≤ x.2.2.card ∧ ∃ k, x.2.2 = depthClass (g x.1) x.2.1 k

theorem depthSystemClusterDecomposition_holds : DepthSystemClusterDecomposition := by
  intro e m g c hs hm
  classical
  obtain ⟨hd, hc, hsum⟩ := hs
  obtain ⟨w, hw0, hw⟩ := exists_layer_cake_weights (positiveDepthValues g) (fun τ hτ => pos_of_mem_positiveDepthValues g hτ)
  have h3 : ∀ k : {x // isDepthClusterTriple g x}, k.1.2.2 ≠ Finset.univ := by
    rintro ⟨⟨s, τ, F⟩, _, i, hi⟩
    simp only at hi ⊢
    rw [hi]
    exact depthClass_ne_univ (hd s) (pos_of_mem_positiveDepthValues g τ.2) i
  have hl : ∀ k k' : {x // isDepthClusterTriple g x}, k.1.1 = k'.1.1 →
      Disjoint k.1.2.2 k'.1.2.2 ∨ k.1.2.2 ⊆ k'.1.2.2 ∨ k'.1.2.2 ⊆ k.1.2.2 := by
    rintro ⟨⟨s, τ, F⟩, _, i, hi⟩ ⟨⟨s', τ', F'⟩, _, i', hi'⟩ hcol
    simp only at hi hi' hcol ⊢
    subst hcol
    rw [hi, hi']
    rcases le_total τ.1 τ'.1 with hle | hle
    · rcases depthClass_disjoint_or_subset (hd s) hle i i' with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
    · rcases depthClass_disjoint_or_subset (hd s) hle i' i with h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl h1)
  have hp : ∀ i j : Fin m, i ≠ j → jointMembershipWeight (fun k : {x // isDepthClusterTriple g x} => k.1.2.2) (fun k => w k.1.2.1) i j = c := by
    intro i j hij
    unfold jointMembershipWeight
    rw [← Finset.sum_subtype (Finset.univ.filter (isDepthClusterTriple g)) (by simp)
      (fun x => if i ∈ x.2.2 ∧ j ∈ x.2.2 then w x.2.1 else 0)]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans (hsum i j hij)
    rw [Fintype.sum_prod_type]
    have key : ∀ τ : positiveDepthValues g, ∑ F : Finset (Fin m),
        (if isDepthClusterTriple g (s, τ, F) then (if i ∈ F ∧ j ∈ F then w τ else 0) else 0) =
        if τ.1 ≤ g s i j then w τ else 0 := by
      intro τ
      have : ∀ F : Finset (Fin m),
          (if isDepthClusterTriple g (s, τ, F) then (if i ∈ F ∧ j ∈ F then w τ else 0) else 0) =
          if F = depthClass (g s) τ i then (if τ.1 ≤ g s i j then w τ else 0) else 0 := by
        intro F
        rw [← ite_and, ← ite_and]
        exact if_congr (pair_mem_depthClass_iff (hd s) hij F) rfl rfl
      simp_rw [this]
      simp
    simp_rw [key]
    rw [Finset.sum_coe_sort (positiveDepthValues g) (fun τ => if τ ≤ g s i j then w τ else 0), ← Finset.sum_filter]
    exact hw _ (depth_mem_insert_zero_positiveDepthValues g s i j ((hd s).2.1 i j hij))

  obtain ⟨I', lam, h⟩ := exists_isLaminarWeightedFamily (ι := {x // isDepthClusterTriple g x}) (fun k => k.1.1) (fun k => k.1.2.2)
    (fun k => w k.1.2.1) c hm hc (fun k => hw0 _ k.1.2.1.2) (fun k => k.2.1) h3 hl hp
  exact ⟨{x // isDepthClusterTriple g x}, inferInstance, fun k => k.1.1, I', fun k => w k.1.2.1, lam, h⟩

end AbsoluteGrothendieck.ConfigurationProductFibres.TA
