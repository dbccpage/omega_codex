import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexCone
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexRank
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.MappingCone
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.IteratedConeRank
open CategoryTheory Limits ArtinAllFields.EF.Sh

theorem rankAt_iso {R : Type} [CommRing R] {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} (e : Y ≅ Y') {a : R} {n : ℤ} {r : ℕ}
    (h : ArtinAllFields.OperatorCalculus.RankAt (.id R) (a • 𝟙 Y) n r) : ArtinAllFields.OperatorCalculus.RankAt (.id R) (a • 𝟙 Y') n r :=
  by simpa using (h.postcomp e.hom).precomp e.inv

theorem sum_window_le (r : ℤ → ℕ) (c c' m : ℕ) (n : ℤ) :
    c' * ∑ j ∈ Finset.Icc (n - 2) (n + 2),
        ((c * ∑ i ∈ Finset.Icc (j - m) (j + m), r i) + (c * ∑ i ∈ Finset.Icc (j - m) (j + m), r i)) ≤
      (10 * (c' * c)) * ∑ i ∈ Finset.Icc (n - ((m + 2 : ℕ) : ℤ)) (n + ((m + 2 : ℕ) : ℤ)), r i := by
  set S := ∑ i ∈ Finset.Icc (n - ((m + 2 : ℕ) : ℤ)) (n + ((m + 2 : ℕ) : ℤ)), r i with hS
  have hj : ∀ j ∈ Finset.Icc (n - 2) (n + 2),
      ((c * ∑ i ∈ Finset.Icc (j - m) (j + m), r i) + (c * ∑ i ∈ Finset.Icc (j - m) (j + m), r i)) ≤ 2 * (c * S) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hs : ∑ i ∈ Finset.Icc (j - m) (j + m), r i ≤ S :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by push_cast; omega) (by push_cast; omega))
    have := Nat.mul_le_mul_left c hs
    omega
  calc _ ≤ c' * ((Finset.Icc (n - 2) (n + 2)).card • (2 * (c * S))) :=
        Nat.mul_le_mul_left c' (Finset.sum_le_card_nsmul _ _ _ hj)
    _ = (10 * (c' * c)) * S := by
      rw [Int.card_Icc, show (n + 2 + 1 - (n - 2)).toNat = 5 by omega, smul_eq_mul]
      ring

theorem rankAt_cones {ι : Type} {R : ℕ → Type} [∀ j, CommRing (R j)] {P : Filter StageIndex₂}
    {𝒞 : StageIndex₂ → Type 1} [∀ i, Category.{0} (𝒞 i)] [∀ i, Preadditive (𝒞 i)] [∀ i, HasBinaryBiproducts (𝒞 i)]
    (Φ : ∀ i : StageIndex₂, 𝒞 i ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)) [∀ i, (Φ i).Additive] (A : ∀ i, Kos ι (𝒞 i))
    (u : ∀ i : StageIndex₂, R i.1) (k : ℕ) (r : ℤ → ℕ)
    (h : ∀ᶠ i in P, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1)) ((u i ^ k) • 𝟙 ((tot (Φ i)).obj (A i).C)) n (r n)) (l : List ι) :
    ∃ k' c m : ℕ, ∀ᶠ i in P, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      ((u i ^ k') • 𝟙 ((tot (Φ i)).obj ((Kos.cones l).obj (A i)).C)) n (c * ∑ j ∈ Finset.Icc (n - m) (n + m), r j) := by
  induction l with
  | nil => exact ⟨k, 1, 0, h.mono fun i hi n => (hi n).mono (by simp)⟩
  | cons a l ih =>
    obtain ⟨k₁, c, m, h₁⟩ := ih
    obtain ⟨k₂, c', h₂⟩ := ArtinAllFieldsProofs.BlockStagewiseFiniteness.rankAt_cone k₁
    refine ⟨k₂, 10 * (c' * c), m + 2, h₁.mono fun i hi n => ?_⟩
    exact (rankAt_iso ((AsCone.std (((Kos.cones l).obj (A i)).U a)).tot (Φ i)).iso.symm
      (h₂ (R i.1) _ _ ((tot (Φ i)).map (((Kos.cones l).obj (A i)).U a)) (u i) _ _ hi hi n)).mono
      (sum_window_le r c c' m n)

end ArtinAllFieldsProofs.IteratedConeRank
