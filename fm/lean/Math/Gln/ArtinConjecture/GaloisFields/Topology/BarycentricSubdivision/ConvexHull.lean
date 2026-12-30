import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.AlexanderSpanierSubdivision
import Mathlib.Analysis.Convex.Combination
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace ArtinGaloisProofs.SubdivisionConvexHull
open ArtinGalois.FineTriangulation
variable {V : Type} [AddCommGroup V] [Module ℝ V]

lemma bary_mem {k : ℕ} (t : Fin (k + 1) → V) : bary t ∈ convexHull ℝ (Set.range t) := by
  unfold bary
  rw [Finset.smul_sum]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => by positivity) ?_ (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

def ChainVerticesIn (H : Set V) {k : ℕ} (c : (Fin (k + 1) → V) →₀ ℤ) : Prop := ∀ s ∈ c.support, ∀ i, s i ∈ H

lemma in_single {H : Set V} {k : ℕ} {t : Fin (k + 1) → V} (h : ∀ i, t i ∈ H) (m : ℤ) :
    ChainVerticesIn H (Finsupp.single t m) := by
  intro s hs i
  have := Finsupp.support_single_subset hs
  rw [Finset.mem_singleton] at this
  rw [this]; exact h i

lemma in_sub {H : Set V} {k : ℕ} {c d : (Fin (k + 1) → V) →₀ ℤ} (hc : ChainVerticesIn H c) (hd : ChainVerticesIn H d) : ChainVerticesIn H (c - d) := by
  intro s hs i
  rcases Finset.mem_union.1 (Finsupp.support_sub hs) with h | h
  · exact hc s h i
  · exact hd s h i

lemma in_smul {H : Set V} {k : ℕ} {c : (Fin (k + 1) → V) →₀ ℤ} (m : ℤ) (hc : ChainVerticesIn H c) : ChainVerticesIn H (m • c) :=
  fun s hs i => hc s (Finsupp.support_smul hs) i

lemma in_sum {H : Set V} {k : ℕ} {ι : Type} (S : Finset ι) (c : ι → (Fin (k + 1) → V) →₀ ℤ)
    (hc : ∀ j, ChainVerticesIn H (c j)) : ChainVerticesIn H (∑ j ∈ S, c j) := by
  intro s hs i
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hs)
  exact hc j s hj i

lemma in_cone {H : Set V} {k : ℕ} {b : V} {c : (Fin (k + 1) → V) →₀ ℤ} (hb : b ∈ H) (hc : ChainVerticesIn H c) :
    ChainVerticesIn H (coneC b c) := by
  intro s hs i
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hb
  · simpa using hc u hu j

lemma face_mono {k : ℕ} (t : Fin (k + 2) → V) (j : Fin (k + 2)) {m : ℕ} {c : (Fin (m + 1) → V) →₀ ℤ}
    (hc : ChainVerticesIn (convexHull ℝ (Set.range (t ∘ j.succAbove))) c) : ChainVerticesIn (convexHull ℝ (Set.range t)) c :=
  fun s hs i => convexHull_mono (Set.range_comp_subset_range _ _) (hc s hs i)

lemma vert {k : ℕ} (t : Fin (k + 1) → V) (i : Fin (k + 1)) : t i ∈ convexHull ℝ (Set.range t) :=
  subset_convexHull ℝ _ (Set.mem_range_self i)

lemma both : ∀ (k : ℕ) (t : Fin (k + 1) → V),
    ChainVerticesIn (convexHull ℝ (Set.range t)) (sdS k t) ∧ ChainVerticesIn (convexHull ℝ (Set.range t)) (hoS k t)
  | 0, t => by
      refine ⟨?_, ?_⟩
      · rw [sdS]; exact in_single (fun i => vert t i) 1
      · rw [hoS]; intro s hs; simp at hs
  | k + 1, t => by
      have hsd : ChainVerticesIn (convexHull ℝ (Set.range t)) (sdS (k + 1) t) := by
        rw [sdS]
        exact in_cone (bary_mem t) (in_sum _ _ fun j => in_smul _ (face_mono t j (both k _).1))
      refine ⟨hsd, ?_⟩
      rw [hoS]
      exact in_cone (bary_mem t) (in_sub (in_sub hsd (in_single (fun i => vert t i) 1))
        (in_sum _ _ fun j => in_smul _ (face_mono t j (both k _).2)))

end ArtinGaloisProofs.SubdivisionConvexHull

theorem ArtinGalois.FineTriangulation.sdHull_holds : ArtinGalois.FineTriangulation.SdHull := by
  unfold ArtinGalois.FineTriangulation.SdHull
  intro V _ _ k t
  exact ArtinGaloisProofs.SubdivisionConvexHull.both k t
