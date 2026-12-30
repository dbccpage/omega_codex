import Gln.ArtinConjecture.GaloisFields.Statements.SymmetricSpaceMinors.QuadraticConjugation
set_option autoImplicit false
open Matrix
namespace ArtinGaloisProofs.NoncontributingOrbits
variable {k : Type} [Field k] {N : ℕ}

theorem unitri_mul {u w : Matrix (Fin N) (Fin N) k} (hu : ArtinGalois.KA.IsUpperUnitriangular₆ u) (hw : ArtinGalois.KA.IsUpperUnitriangular₆ w) :
    ArtinGalois.KA.IsUpperUnitriangular₆ (u * w) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [hu.1 i, hw.1 i]
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with h | h
      · simp [hu.2 i b h]
      · simp [hw.2 b i h]
    · simp
  · rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    rcases lt_or_ge l i with h | h
    · simp [hu.2 i l h]
    · simp [hw.2 l j (lt_of_lt_of_le hij h)]

theorem unitri_inv {u v : Matrix (Fin N) (Fin N) k} (hu : ArtinGalois.KA.IsUpperUnitriangular₆ u) (hvu : v * u = 1) :
    ArtinGalois.KA.IsUpperUnitriangular₆ v := by
  have hv : v = u⁻¹ := (Matrix.inv_eq_left_inv hvu).symm
  have hbt : u.BlockTriangular id := fun i j h => hu.2 i j h
  have hbv : v.BlockTriangular id := by
    letI : Invertible u := invertibleOfLeftInverse u v hvu
    rw [hv]; exact Matrix.blockTriangular_inv_of_blockTriangular hbt
  refine ⟨fun i => ?_, fun i j h => hbv h⟩
  have := congrFun (congrFun hvu i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at this
  · simpa [hu.1 i] using this
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with h | h
    · simp [hbv h]
    · simp [hu.2 b i h]
  · simp

theorem unitri_map {u : Matrix (Fin N) (Fin N) k} (σ : k →+* k) (hu : ArtinGalois.KA.IsUpperUnitriangular₆ u) :
    ArtinGalois.KA.IsUpperUnitriangular₆ (u.map σ) :=
  ⟨fun i => by simp [hu.1 i], fun i j h => by simp [hu.2 i j h]⟩

theorem lowMinor_mul_left {v X : Matrix (Fin N) (Fin N) k} (hv : ArtinGalois.KA.IsUpperUnitriangular₆ v) (r : ℕ) (hr : r ≤ N) :
    ArtinGalois.KA.lowMinor (v * X) r hr = ArtinGalois.KA.lowMinor X r hr := by
  unfold ArtinGalois.KA.lowMinor
  let e : Fin r ↪ Fin N := ⟨fun i => ⟨N - r + i.val, by omega⟩, fun a b h => by
    simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
  have he : ∀ i, (e i).val = N - r + i.val := fun i => rfl
  have key : (of fun i j : Fin r => (v * X) ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩) =
      (of fun i i' : Fin r => v (e i) (e i')) *
        (of fun i j : Fin r => X ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩) := by
    ext i j
    simp only [of_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) ?_]
    · rw [Finset.sum_map]; rfl
    · intro l _ hl
      have hlt : l.val < N - r := by
        by_contra hc
        apply hl
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨⟨l.val - (N - r), by omega⟩, Fin.ext (by rw [he]; simp only; omega)⟩
      rw [hv.2 _ l (by rw [Fin.lt_def]; simp only; omega), zero_mul]
  rw [key, Matrix.det_mul]
  have hB : (of fun i i' : Fin r => v (e i) (e i')).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hv.1]
    · intro i j hij
      simp only [of_apply]
      exact hv.2 _ _ (by rw [Fin.lt_def] at hij ⊢; rw [he, he]; simp only [id] at hij; omega)
  rw [hB, one_mul]

theorem lowMinor_mul_right {X w : Matrix (Fin N) (Fin N) k} (hw : ArtinGalois.KA.IsUpperUnitriangular₆ w) (r : ℕ) (hr : r ≤ N) :
    ArtinGalois.KA.lowMinor (X * w) r hr = ArtinGalois.KA.lowMinor X r hr := by
  unfold ArtinGalois.KA.lowMinor
  let f : Fin r ↪ Fin N := ⟨fun i => ⟨i.val, by omega⟩, fun a b h => by
    simp only [Fin.mk.injEq] at h; exact Fin.ext h⟩
  have hf : ∀ i, (f i).val = i.val := fun i => rfl
  have key : (of fun i j : Fin r => (X * w) ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩) =
      (of fun i j : Fin r => X ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩) *
        (of fun i' j : Fin r => w (f i') (f j)) := by
    ext i j
    simp only [of_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)) ?_]
    · rw [Finset.sum_map]; rfl
    · intro l _ hl
      have hlt : r ≤ l.val := by
        by_contra hc
        apply hl
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨⟨l.val, by omega⟩, Fin.ext (by rw [hf])⟩
      rw [hw.2 l _ (by rw [Fin.lt_def]; simp only; omega), mul_zero]
  rw [key, Matrix.det_mul]
  have hB : (of fun i' j : Fin r => w (f i') (f j)).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hw.1]
    · intro i j hij
      simp only [of_apply]
      exact hw.2 _ _ (by rw [Fin.lt_def] at hij ⊢; rw [hf, hf]; simp only [id] at hij; omega)
  rw [hB, mul_one]

theorem lowMinor_smul (z : k) (X : Matrix (Fin N) (Fin N) k) (r : ℕ) (hr : r ≤ N) :
    ArtinGalois.KA.lowMinor (z • X) r hr = z ^ r * ArtinGalois.KA.lowMinor X r hr := by
  unfold ArtinGalois.KA.lowMinor
  have : (of fun i j : Fin r => (z • X) ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩) =
      z • (of fun i j : Fin r => X ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩) := by
    ext i j; simp
  rw [this, Matrix.det_smul, Fintype.card_fin]

theorem back {σ : k →+* k} {u v M M' : Matrix (Fin N) (Fin N) k} {z : k} (hvu : v * u = 1)
    (h : v * M * u.map σ = z • M') : M = z • (u * M' * v.map σ) := by
  have huv : u * v = 1 := mul_eq_one_comm.mp hvu
  have hm : u.map σ * v.map σ = 1 := by
    rw [← Matrix.map_mul, huv]; simp
  calc M = (u * v) * M * (u.map σ * v.map σ) := by rw [huv, hm, one_mul, mul_one]
    _ = u * (v * M * u.map σ) * v.map σ := by simp only [Matrix.mul_assoc]
    _ = z • (u * M' * v.map σ) := by rw [h]; simp

theorem lowMinor_move {σ : k →+* k} {u v M M' : Matrix (Fin N) (Fin N) k} {z : k} (hu : ArtinGalois.KA.IsUpperUnitriangular₆ u)
    (hvu : v * u = 1) (h : v * M * u.map σ = z • M') (r : ℕ) (hr : r ≤ N) :
    z ^ r * ArtinGalois.KA.lowMinor M' r hr = ArtinGalois.KA.lowMinor M r hr := by
  rw [← lowMinor_smul, ← h, lowMinor_mul_right (unitri_map σ hu), lowMinor_mul_left (unitri_inv hu hvu)]

theorem one_move {σ : k →+* k} {u v M M' u₁ v₁ : Matrix (Fin N) (Fin N) k} {z z₁ : k} (hu : ArtinGalois.KA.IsUpperUnitriangular₆ u)
    (hvu : v * u = 1) (hz : z * σ z = 1) (h : v * M * u.map σ = z • M') (hu₁ : ArtinGalois.KA.IsUpperUnitriangular₆ u₁)
    (hvu₁ : v₁ * u₁ = 1) (hz₁ : z₁ * σ z₁ = 1) (h₁ : v₁ * M * u₁.map σ = z₁ • 1) :
    ArtinGalois.KA.IsUpperUnitriangular₆ (v * u₁) ∧ (v₁ * u) * (v * u₁) = 1 ∧ (z⁻¹ * z₁) * σ (z⁻¹ * z₁) = 1 ∧
      (v₁ * u) * M' * (v * u₁).map σ = (z⁻¹ * z₁) • 1 := by
  have huv : u * v = 1 := mul_eq_one_comm.mp hvu
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hB := back hvu h
  refine ⟨unitri_mul (unitri_inv hu hvu) hu₁, ?_, ?_, ?_⟩
  · calc (v₁ * u) * (v * u₁) = v₁ * (u * v) * u₁ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [huv, Matrix.mul_one, hvu₁]
  · rw [map_mul, map_inv₀]
    have hsz : σ z ≠ 0 := by rintro h0; rw [h0, mul_zero] at hz; exact one_ne_zero hz.symm
    field_simp
    linear_combination (σ z * z) * hz₁ - (z₁ * σ z₁) * hz + hz * 0
  · have e1 : u * M' * v.map σ = z⁻¹ • M := by
      rw [hB, smul_smul, inv_mul_cancel₀ hz0, one_smul]
    rw [Matrix.map_mul]
    calc v₁ * u * M' * (v.map σ * u₁.map σ) = v₁ * (u * M' * v.map σ) * u₁.map σ := by
          simp only [Matrix.mul_assoc]
      _ = (z⁻¹ * z₁) • 1 := by
          rw [e1, Matrix.mul_smul, Matrix.smul_mul, h₁, smul_smul]
end ArtinGaloisProofs.NoncontributingOrbits
