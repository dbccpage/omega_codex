import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.LocalDivisibility
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.HeightOneValuativeCriterion

variable {T B : Type} [CommRing T] [CommRing B] [Algebra T B]

theorem local_step [IsDomain T] [Module.Flat T B] (P : Ideal T) [P.IsPrime] {π δ : T} (hπ : π ≠ 0) (hπP : π ∈ P)
    (hPπ : ∀ p ∈ P, ∃ s ∉ P, π ∣ s * p) {n : ℕ} {s1 s2 : T} (hs1 : s1 ∉ P) (hs2 : s2 ∉ P)
    (he : s1 * δ = s2 * π ^ n)
    (hred : ∀ (y : B) (s : T) (m : ℕ), s ∉ P → algebraMap T B s * y ^ (m + 1) ∈ P.map (algebraMap T B) →
      y ∈ P.map (algebraMap T B))
    (x : B) (hx : ∀ j : ℕ, algebraMap T B δ ^ j ∣ x ^ (j + 1)) :
    ∃ s ∉ P, algebraMap T B δ ∣ algebraMap T B s * x := by
  set f := algebraMap T B
  have hfe : f s1 * f δ = f s2 * f π ^ n := by rw [← map_mul, ← map_pow, ← map_mul, he]
  have key : ∀ k ≤ n, ∃ s ∉ P, f π ^ k ∣ f s * x := by
    intro k
    induction k with
    | zero => intro _; exact ⟨1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, hs, y, hy⟩ := ih (by omega)
      obtain ⟨z, hz⟩ := hx (k + 1)
      obtain ⟨e, hee⟩ : ∃ e, n * (k + 1) = k * (k + 2) + 1 + e :=
        ⟨n * (k + 1) - (k * (k + 2) + 1), by
          have : (k + 1) * (k + 1) ≤ n * (k + 1) := Nat.mul_le_mul_right _ hk
          have h2 : k * (k + 2) + 1 = (k + 1) * (k + 1) := by ring
          omega⟩
      have e1 : (f π ^ k * y) ^ (k + 2) = f π ^ (k * (k + 2)) * y ^ (k + 2) := by rw [mul_pow, ← pow_mul]
      have e2 : (f s2 * f π ^ n) ^ (k + 1) = f s2 ^ (k + 1) * (f π ^ (k * (k + 2)) * f π * f π ^ e) := by
        rw [mul_pow, ← pow_mul, hee, pow_add (f π) (k * (k + 2) + 1) e, pow_add (f π) (k * (k + 2)) 1, pow_one]
      have A1 : (f s * x) ^ (k + 2) = (f π ^ k * y) ^ (k + 2) := by rw [hy]
      have A4 : (f s1 * f δ) ^ (k + 1) = (f s2 * f π ^ n) ^ (k + 1) := by rw [hfe]
      have h1 : f s1 ^ (k + 1) * y ^ (k + 2) = f π * (f π ^ e * f s2 ^ (k + 1) * f s ^ (k + 2) * z) := by
        apply cancel (pow_ne_zero (k * (k + 2)) hπ)
        rw [map_pow]
        have hz' : x ^ (k + 2) = f δ ^ (k + 1) * z := hz
        calc f π ^ (k * (k + 2)) * (f s1 ^ (k + 1) * y ^ (k + 2))
            = f s1 ^ (k + 1) * (f π ^ k * y) ^ (k + 2) := by rw [e1]; ring
          _ = f s1 ^ (k + 1) * (f s ^ (k + 2) * x ^ (k + 2)) := by rw [← A1, mul_pow]
          _ = (f s1 * f δ) ^ (k + 1) * f s ^ (k + 2) * z := by rw [hz']; ring
          _ = _ := by rw [A4, e2]; ring
      have hmem : f (s1 ^ (k + 1)) * y ^ (k + 1 + 1) ∈ P.map f := by
        rw [map_pow, h1]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f hπP)
      obtain ⟨s', hs', w, hw⟩ := of_mem_map P hPπ (hred y _ (k + 1) (fun h => hs1 (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h)) hmem)
      exact ⟨s' * s, not_mem_mul hs' hs, w, by rw [map_mul, mul_assoc, hy, pow_succ]; linear_combination f π ^ k * hw⟩
  obtain ⟨s, hs, y, hy⟩ := key n le_rfl
  exact ⟨s2 * s, not_mem_mul hs2 hs, f s1 * y, by rw [map_mul, mul_assoc, hy]; linear_combination -y * hfe⟩

end ArtinGaloisProofs.HeightOneValuativeCriterion
