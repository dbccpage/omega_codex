import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.TraceSurjective
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTrace
open LocalCorrespondence LocalCorrespondence.LF

theorem trUnr : ArtinGalois.EllipticWhittakerLocal.TrUnrSt := by
  intro x y j n D D' h hψ hD
  obtain ⟨hle, ⟨z, hz, hz1⟩, hval⟩ := struct j n h
  refine ⟨fun b hb => by rw [hD]; exact hψ.1 _ (hle b hb), ?_⟩
  obtain ⟨b, hb, hne⟩ := hψ.2
  have ht : j.tr z ≠ 0 := fun e => by simp [e] at hz1
  refine ⟨j.f (b / j.tr z) * z, ?_, ?_⟩
  · have hx : ‖(SymplecticTransfer.unif x.v).val‖ = (x.q : ℝ)⁻¹ := SymplecticTransfer.norm_unif x.v
    have hy : ‖(SymplecticTransfer.unif y.v).val‖ = (y.q : ℝ)⁻¹ := SymplecticTransfer.norm_unif y.v
    have q0 : ∀ t : LocalCorrespondence.LF, (1 : ℝ) < (t.q : ℝ) := fun t => SymplecticTransfer.one_lt_residueCard₇ (v := t.v)
    have x0 : (0 : ℝ) < x.q := one_pos.trans (q0 x)
    have y0 : (0 : ℝ) < y.q := one_pos.trans (q0 y)
    have p0 : (SymplecticTransfer.unif x.v).val ≠ 0 := (SymplecticTransfer.unif x.v).ne_zero
    obtain ⟨a, ha⟩ := hval _ (SymplecticTransfer.unif y.v).ne_zero
    have a1 : ‖a‖ < 1 := (lt_iff j.f j.cont).1 (by
      rw [← ha, hy]; exact inv_lt_one_of_one_lt₀ (q0 y))
    have h2 : ‖a / (SymplecticTransfer.unif x.v).val‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.2 p0), hx]
      exact (SymplecticTransfer.norm_lt_one_iff a).1 a1
    have low : (y.q : ℝ)⁻¹ ≤ ‖j.f (SymplecticTransfer.unif x.v).val‖ := by
      have e : j.f a = j.f (a / (SymplecticTransfer.unif x.v).val) * j.f (SymplecticTransfer.unif x.v).val := by
        rw [← map_mul, div_mul_cancel₀ _ p0]
      rw [← hy, ha, e, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (le_one j.f j.cont h2)
    have h3 : ‖b / j.tr z * (SymplecticTransfer.unif x.v).val‖ ≤ 1 := by
      rw [norm_mul, norm_div, hz1, div_one, hx, ← div_eq_mul_inv, div_le_one x0]
      exact hb
    have h4 := le_one j.f j.cont h3
    rw [map_mul, norm_mul] at h4
    have h5 : ‖j.f (b / j.tr z)‖ * (y.q : ℝ)⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left low (norm_nonneg _)).trans h4
    rw [← div_eq_mul_inv, div_le_one y0] at h5
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans h5
  · rw [hD]
    have e : j.tr (j.f (b / j.tr z) * z) = b := by
      let _ : Algebra x.K y.K := j.f.toAlgebra
      show Algebra.trace x.K y.K ((algebraMap x.K y.K) (b / j.tr z) * z) = b
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
      exact div_mul_cancel₀ b ht
    rwa [e]

end ArtinGaloisProofs.UnramifiedTrace

theorem ArtinGalois.EllipticWhittakerLocal.traceUnramifiedClaim_holds : ArtinGalois.EllipticWhittakerLocal.TraceUnramifiedClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.TraceUnramifiedClaim
  exact ArtinGaloisProofs.UnramifiedTrace.trUnr
