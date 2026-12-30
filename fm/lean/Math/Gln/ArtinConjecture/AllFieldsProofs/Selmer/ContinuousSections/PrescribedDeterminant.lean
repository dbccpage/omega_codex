import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ContinuousSections.MatrixSection
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ContinuousSections.PrincipalUnitRoots
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
open IsLocalRing ArtinSoluble ArtinAllFields.Gal

theorem res_one_iff {R : Type} [CommRing R] [IsLocalRing R] (a : R) :
    a - 1 ∈ maximalIdeal R ↔ residue R a = 1 := by
  rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]

theorem mem_max_of_map {P U : Type} [CommRing P] [CommRing U] [IsLocalRing P] [IsLocalRing U] (π : P →+* U)
    {z : P} (h : π z ∈ maximalIdeal U) : z ∈ maximalIdeal P := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at h ⊢
  exact fun hu => h (hu.map π)

theorem det_res {U : Type} [CommRing U] [IsLocalRing U] {n : ℕ} (A : Mat n U)
    (hA : ∀ i j, A i j - (1 : Mat n U) i j ∈ maximalIdeal U) : A.det - 1 ∈ maximalIdeal U := by
  rw [res_one_iff, RingHom.map_det]
  have : (residue U).mapMatrix A = 1 := by
    ext i j
    have := (residue_eq_zero_iff _).2 (hA i j)
    rw [map_sub, sub_eq_zero] at this
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [this, Matrix.det_one]

theorem exists_scaled {P U : Type} [CommRing P] [CommRing U] [IsLocalRing P] [IsLocalRing U]
    [IsAdicComplete (maximalIdeal P) P] [IsAdicComplete (maximalIdeal U) U] (π : P →+* U)
    (hπ : Function.Surjective π) (n : ℕ) (hN : IsUnit ((n + 1 : ℕ) : P)) :
    ∃ F : Mat n U → P → Mat n P, F 1 1 = 1 ∧
      (∀ A c, π c = A.det → (∀ i j, A i j - (1 : Mat n U) i j ∈ maximalIdeal U) →
        (F A c).map π = A ∧ (F A c).det = c) ∧
      ∀ {T : Type} [TopologicalSpace T] (X : T → Mat n U) (χ : T → P), IsCont U X → IsCont P χ →
        (∀ s, π (χ s) = (X s).det) → (∀ s i j, X s i j - (1 : Mat n U) i j ∈ maximalIdeal U) →
        IsCont P fun s => F (X s) (χ s) := by
  classical
  obtain ⟨Λ, hΛπ, hΛ1, hΛc⟩ := exists_mat_section π hπ n
  obtain ⟨r, hr1, hru, hruniq, hrc⟩ := exists_root_fun (P := P) (n + 1) (Nat.succ_ne_zero n) hN
  let F : Mat n U → P → Mat n P := fun A c => r (c * Ring.inverse (Λ A).det) • Λ A
  have hd : ∀ A : Mat n U, (∀ i j, A i j - (1 : Mat n U) i j ∈ maximalIdeal U) →
      π (Λ A).det = A.det ∧ (Λ A).det - 1 ∈ maximalIdeal P := fun A hA => by
    have e : π (Λ A).det = A.det := by rw [RingHom.map_det, RingHom.mapMatrix_apply, hΛπ]
    refine ⟨e, mem_max_of_map π ?_⟩
    rw [map_sub, map_one, e]; exact det_res A hA
  have hunit : ∀ z : P, z - 1 ∈ maximalIdeal P → IsUnit z := fun z hz => by
    by_contra h
    have h1 : z ∈ maximalIdeal P := h
    have := sub_mem h1 hz
    rw [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal P).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hu : ∀ A c, π c = A.det → (∀ i j, A i j - (1 : Mat n U) i j ∈ maximalIdeal U) →
      c * Ring.inverse (Λ A).det - 1 ∈ maximalIdeal P ∧ π (c * Ring.inverse (Λ A).det) = 1 ∧
        c * Ring.inverse (Λ A).det * (Λ A).det = c := fun A c hc hA => by
    obtain ⟨e, hd1⟩ := hd A hA
    have hdu := hunit _ hd1
    have hc1 : c - 1 ∈ maximalIdeal P := mem_max_of_map π (by rw [map_sub, map_one, hc]; exact det_res A hA)
    have hmul : c * Ring.inverse (Λ A).det * (Λ A).det = c := by
      rw [mul_assoc, Ring.inverse_mul_cancel _ hdu, mul_one]
    refine ⟨?_, ?_, hmul⟩
    · rw [res_one_iff] at hd1 hc1 ⊢
      have h2 : residue P (Ring.inverse (Λ A).det) * residue P (Λ A).det = 1 := by
        rw [← map_mul, Ring.inverse_mul_cancel _ hdu, map_one]
      rw [hd1, mul_one] at h2
      rw [map_mul, hc1, h2, mul_one]
    · have h3 := congrArg π hmul
      rw [map_mul, e, ← hc] at h3
      have hdet : IsUnit (π c) := by rw [hc, ← e]; exact hdu.map π
      obtain ⟨v, hv⟩ := hdet
      rw [← hv] at h3
      simpa [mul_assoc] using congrArg (· * (↑v⁻¹ : U)) h3
  refine ⟨F, ?_, fun A c hc hA => ?_, fun {T} _ X χ hX hχ hXχ hXr => ?_⟩
  · show r (1 * Ring.inverse (Λ 1).det) • Λ 1 = 1
    rw [hΛ1, Matrix.det_one, Ring.inverse_one, mul_one, hr1, one_smul]
  · obtain ⟨hu1, hu2, hu3⟩ := hu A c hc hA
    obtain ⟨hw1, hw2⟩ := hru _ hu1
    constructor
    · have hπw : π (r (c * Ring.inverse (Λ A).det)) = 1 := by
        have hNU : IsUnit ((n + 1 : ℕ) : U) := by simpa using hN.map π
        have := sub_mem_of_pow (n + 1) hNU (w := π (r (c * Ring.inverse (Λ A).det))) (w' := 1)
          (by rw [← map_one π, ← map_sub]; exact Ideal.mem_map_of_mem π hw2 |> fun h => by
                rw [map_max π hπ] at h; exact h)
          (by simp) (J := ⊥) (by rw [← map_pow, hw1, hu2, one_pow, sub_self]; exact zero_mem _)
        simpa [sub_eq_zero] using this
      ext i j
      simp only [F, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hπw, one_mul]
      rw [← Matrix.map_apply (f := π), hΛπ]
    · show (r (c * Ring.inverse (Λ A).det) • Λ A).det = c
      rw [Matrix.det_smul, Fintype.card_fin, hw1, hu3]
  · have hΛX : IsCont P fun s => Λ (X s) := isCont_of_section Λ hΛc hX
    have hdX : IsCont P fun s => (Λ (X s)).det := IsCont.det fun i j => (hΛX.apply i).apply j
    have hd1 : ∀ s, (Λ (X s)).det - 1 ∈ maximalIdeal P := fun s => (hd (X s) (hXr s)).2
    have hinv : IsCont P fun s => Ring.inverse (Λ (X s)).det := by
      rw [isCont_self_iff]
      intro k s
      filter_upwards [isCont_self_iff.1 hdX k s] with s' hs'
      have u1 := hunit _ (hd1 s)
      have u2 := hunit _ (hd1 s')
      have h1 := Ring.inverse_mul_cancel _ u1
      have h2 := Ring.inverse_mul_cancel _ u2
      have e : Ring.inverse (Λ (X s')).det - Ring.inverse (Λ (X s)).det =
          -(Ring.inverse (Λ (X s')).det * Ring.inverse (Λ (X s)).det * ((Λ (X s')).det - (Λ (X s)).det)) := by
        linear_combination (-Ring.inverse (Λ (X s')).det) * h1 + (Ring.inverse (Λ (X s)).det) * h2
      rw [e]; exact neg_mem (Ideal.mul_mem_left _ _ hs')
    have hU : IsCont P fun s => χ s * Ring.inverse (Λ (X s)).det := IsCont.mul hχ hinv
    have hW : IsCont P fun s => r (χ s * Ring.inverse (Λ (X s)).det) := by
      rw [isCont_self_iff]
      intro k s
      filter_upwards [isCont_self_iff.1 hU k s] with s' hs'
      exact hrc k _ _ (hu (X s') (χ s') (hXχ s') (hXr s')).1 (hu (X s) (χ s) (hXχ s) (hXr s)).1 hs'
    exact IsCont.smul hW hΛX

end ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
