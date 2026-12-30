import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.TwistedConjugacyOrbits.MonomialAscents
import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.TwistedConjugacyOrbits.BlockStructure
set_option autoImplicit false
open Matrix ArtinGalois.KA
noncomputable section
namespace ArtinGaloisProofs.ka1
variable {F k : Type} [Field F] [Field k] [Algebra F k] {N : ℕ}

lemma analyze (c : Conj F k) (hN : Odd N) {m : Matrix (Fin N) (Fin N) k} {π : Fin N → Fin N} {t : Fin N → k}
    (hm : ∀ i j, m i j = if j = π i then t i else 0) (hin : InSymmetricSpace c m) (hc : IsRelevantOrbit c m) :
    ∃ z : k, z * c.σ z = 1 ∧ (m = z • 1 ∨ ∃ r, 1 ≤ r ∧ 2 * r < N ∧ ∃ a : Matrix (Fin r) (Fin r) k,
      IsUnit a.det ∧ m = z • sCirc c N r a) := by
  have hinv : ∀ i, π (π i) = i := fun i => (mono_inv c hm hin i).1
  have ht : ∀ i, t i * c.σ (t (π i)) = 1 := fun i => (mono_inv c hm hin i).2
  obtain ⟨r, hr, hA, hB, hC⟩ := blocks hN hinv (mono_asc c hm hin hc)
  have hzz : t ⟨r, by omega⟩ * c.σ (t ⟨r, by omega⟩) = 1 := by
    have := ht ⟨r, by omega⟩
    rwa [(hC ⟨r, by omega⟩ le_rfl (by simp; omega)).1] at this
  refine ⟨t ⟨r, by omega⟩, hzz, ?_⟩
  have hz0 : t ⟨r, by omega⟩ ≠ 0 := by intro h0; rw [h0, zero_mul] at hzz; exact zero_ne_one hzz
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · left
    ext i j
    have h := hC i (by omega) (by omega)
    rw [hm, Matrix.smul_apply, Matrix.one_apply, h.1, h.2, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · right
    refine ⟨r, hpos, hr, ?_⟩
    let z := t ⟨r, by omega⟩
    let T : Matrix (Fin r) (Fin r) k := of fun i j => m ⟨i.val, by omega⟩ ⟨j.val + (N - r), by omega⟩
    let Bm : Matrix (Fin r) (Fin r) k := of fun i j => m ⟨i.val + (N - r), by omega⟩ ⟨j.val, by omega⟩
    have hTB : T * bar c Bm = 1 := by
      ext i j
      have e := sum_mul_conj_entry_eq_ite c hin ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      have hpi := hA ⟨i.val, by omega⟩ (by simp)
      rw [Finset.sum_eq_single (π ⟨i.val, by omega⟩)] at e
      · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(π ⟨i.val, by omega⟩).val - (N - r), by omega⟩]
        · have hq : (⟨(π ⟨i.val, by omega⟩).val - (N - r) + (N - r), by omega⟩ : Fin N) = π ⟨i.val, by omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [T, Bm, bar, Matrix.map_apply, of_apply, hq]
          rw [e, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij; simp
          · rw [if_neg hij, if_neg (fun h => hij (Fin.ext (by simpa using h)))]
        · intro l _ hl
          simp only [T, of_apply]
          rw [hm, if_neg, zero_mul]
          intro h; apply hl; apply Fin.ext; have := congrArg Fin.val h; simp at this ⊢; omega
        · simp
      · intro x _ hx; rw [hm, if_neg hx, zero_mul]
      · simp
    let a : Matrix (Fin r) (Fin r) k := z • bar c Bm
    have hleft : (z⁻¹ • T) * a = 1 := by
      simp only [a, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hTB]
      rw [mul_inv_cancel₀ hz0, one_smul]
    have hainv : a⁻¹ = z⁻¹ • T := Matrix.inv_eq_left_inv hleft
    refine ⟨a, Matrix.isUnit_det_of_left_inverse hleft, ?_⟩
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, sCirc, of_apply]
    by_cases h1 : i.val < r ∧ N - r ≤ j.val
    · rw [dif_pos h1, hainv]
      simp only [Matrix.smul_apply, smul_eq_mul, T, of_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
      congr 1
      exact Fin.ext (by simp; omega)
    · rw [dif_neg h1]
      by_cases h2 : N - r ≤ i.val ∧ j.val < r
      · rw [dif_pos h2]
        simp only [a, bar, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, c.inv, Bm, of_apply]
        rw [← mul_assoc, hzz, one_mul]
        congr 1
        exact Fin.ext (by simp; omega)
      · rw [dif_neg h2]
        by_cases h3 : r ≤ i.val ∧ i.val < N - r ∧ i = j
        · rw [if_pos h3]
          obtain ⟨h3a, h3b, rfl⟩ := h3
          have h := hC i h3a h3b
          rw [hm, if_pos h.1.symm, h.2, mul_one]
        · rw [if_neg h3, mul_zero, hm, if_neg]
          intro hj
          by_cases hi1 : i.val < r
          · exact h1 ⟨hi1, hj ▸ hA i hi1⟩
          · by_cases hi2 : N - r ≤ i.val
            · exact h2 ⟨hi2, hj ▸ hB i hi2⟩
            · have h := hC i (by omega) (by omega)
              exact h3 ⟨by omega, by omega, by rw [hj, h.1]⟩

end ArtinGaloisProofs.ka1

theorem ArtinGalois.KA.relevantOrbitClassification_holds : ArtinGalois.KA.RelevantOrbitClassification := by
  intro F k _ _ _ c N hN h2 s hs hc
  have h2k : (2 : k) ≠ 0 := by
    intro h; apply h2; apply (algebraMap F k).injective
    rw [map_ofNat (algebraMap F k) 2, map_zero]; exact h
  obtain ⟨u, v, hp, π, t, hm⟩ := ArtinGaloisProofs.ka1.reduce c h2k hs
  obtain ⟨z, hz, hcase⟩ :=
    ArtinGaloisProofs.ka1.analyze c hN hm (ArtinGaloisProofs.ka1.mem_symmetricSpace_twistedConj c hs hp) (ArtinGaloisProofs.ka1.contributionIdeal_act c hc hp)
  exact ⟨u, v, z, hp.1, hp.2.2.1, hz, hcase⟩
