import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.CoefficientImage
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section MR
variable {r : ℕ} {O S₀ S₁ K K' : Type} [NormedCommRing O] [NormedField S₀] [IsUltrametricDist S₀] [NormedField S₁]
  [IsUltrametricDist S₁] [NormedCommRing K] [NormedCommRing K'] {D : PolarGapData r O} (C : PolarGapLaurentChart D S₀ K) (C' : PolarGapLaurentChart D S₁ K')
  {s : S₀ → S₁} {ρ : ℝ}

theorem norm_sub_one_le_of_hasApproxImageCoeffs_one (hs : IsApproximateHom s ρ) (hρ0 : 0 ≤ ρ) {δ : ℝ} (hρδ : ρ ≤ δ) {x : K'} (h : HasApproxImageCoeffs C C' s δ 1 x) :
    ‖x - 1‖ ≤ δ := by
  refine (C'.nr _ δ (hρ0.trans hρδ)).2 fun j i => ?_
  have h1 := h j i
  rw [map_sub, Pi.sub_apply, Pi.sub_apply]
  have h2 : ‖s (C.co 1 j i) - C'.co 1 j i‖ ≤ ρ := by
    rw [laurent_coeff_one₃ C.toLr, laurent_coeff_one₃ C'.toLr]
    split_ifs
    · exact hs.1
    · rw [sub_zero]; exact norm_approximateHom_zero_le hs hρ0
  have e : C'.co x j i - C'.co 1 j i = (C'.co x j i - s (C.co 1 j i)) + (s (C.co 1 j i) - C'.co 1 j i) := by ring
  rw [e]
  exact norm_add_le_of_norm_le_ultrametric h1 (h2.trans hρδ)

theorem hasApproxImageCoeffs_inv (hs : IsApproximateHom s ρ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {δ : ℝ} (hρδ : ρ ≤ δ) {a b : K} {a' b' : K'} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) (hab : a * b = 1) (hab' : a' * b' = 1)
    (h : HasApproxImageCoeffs C C' s δ a a') : HasApproxImageCoeffs C C' s δ b b' := by
  obtain ⟨b'', -, hb''⟩ := exists_hasApproxImageCoeffs C C' hs hρ0 hρ1 hb
  have hb''δ : HasApproxImageCoeffs C C' s δ b b'' := fun j i => (hb'' j i).trans hρδ
  have hT := hasApproxImageCoeffs_mul C C' hs hρ0 hρ1 hρδ ha hb ha' h hb''δ
  rw [hab] at hT
  have hab1 := norm_sub_one_le_of_hasApproxImageCoeffs_one C C' hs hρ0.le hρδ hT
  have hdiff : ‖b'' - b'‖ ≤ δ := by
    have hba : b' * a' = 1 := by rw [mul_comm]; exact hab'
    have e : b'' - b' = b' * (a' * b'' - 1) := by
      calc b'' - b' = (b' * a') * b'' - b' := by rw [hba, one_mul]
        _ = _ := by ring
    rw [e]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb').trans hab1)
  intro j i
  have h5 := (C'.nr _ δ (hρ0.le.trans hρδ)).1 (by rw [norm_sub_rev]; exact hdiff) j i
  rw [map_sub, Pi.sub_apply, Pi.sub_apply] at h5
  have e : C'.co b' j i - s (C.co b j i) = (C'.co b' j i - C'.co b'' j i) + (C'.co b'' j i - s (C.co b j i)) := by ring
  rw [e]
  exact norm_add_le_of_norm_le_ultrametric h5 (hb''δ j i)

theorem exists_inv_hasApproxImageCoeffs (hN1 : N1) (hs : IsApproximateHom s ρ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {δ : ℝ} (hρδ : ρ ≤ δ) (hδ1 : δ < 1) {a b : K} {a' : K'}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) (hab : a * b = 1) (h : HasApproxImageCoeffs C C' s δ a a') :
    ∃ b' : K', ‖b'‖ ≤ 1 ∧ a' * b' = 1 ∧ HasApproxImageCoeffs C C' s δ b b' := by
  obtain ⟨b'', hb''n, hb''⟩ := exists_hasApproxImageCoeffs C C' hs hρ0 hρ1 hb
  have hT := hasApproxImageCoeffs_mul C C' hs hρ0 hρ1 hρδ ha hb ha' h (fun j i => (hb'' j i).trans hρδ)
  rw [hab] at hT
  have hab1 := norm_sub_one_le_of_hasApproxImageCoeffs_one C C' hs hρ0.le hρδ hT
  have hU : U1 (a' * b'') := lt_of_le_of_lt hab1 hδ1
  obtain ⟨w, hw1, hw, -⟩ := (hN1 K' C'.toCe).1 _ hU
  have hwn : ‖w‖ ≤ 1 := norm_le_one_of_u1 C'.toCe (lt_of_le_of_lt hw1 hU)
  have hbn : ‖b'' * w‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ hb''n (norm_nonneg _) hwn)
  have hab' : a' * (b'' * w) = 1 := by rw [← mul_assoc]; exact hw
  exact ⟨b'' * w, hbn, hab', hasApproxImageCoeffs_inv C C' hs hρ0 hρ1 hρδ ha hb ha' hbn hab hab' h⟩
end MR

end PadicSections.G.LocalCurveModels
