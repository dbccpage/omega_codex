import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.SphericallyCompleteFrames.NestedBalls

namespace AbsoluteGrothendieck.WittFrames.SphericallyCompleteFrames
noncomputable section
open AbsoluteGrothendieck.WittFrames.IntegralWittVectors WittVector

variable {p : ℕ} [Fact p.Prime]

section Det
variable {K : Type} [NormedField K] [IsUltrametricDist K] {h : ℕ}

theorem det_lim (c ci : ℕ → Matrix (Fin h) (Fin h) K) (m : ℕ → K)
    (hlim : Filter.Tendsto (fun j : ℕ => ‖m j‖) Filter.atTop (nhds 1))
    (hinv : ∀ j : ℕ, c j * ci j = 1) (hc : ∀ j : ℕ, IsIntegralMatrix (c j)) (hci : ∀ j : ℕ, IsIntegralMatrix (m j • ci j)) :
    Filter.Tendsto (fun j : ℕ => ‖(c j).det‖) Filter.atTop (nhds 1) := by
  have hup : ∀ j : ℕ, ‖(c j).det‖ ≤ 1 := fun j => mem_integers_iff_norm_le_one₄.1 (MatrixEntriesInSubring.det (T := OO K) (intF_iff.1 (hc j)))
  have hlow : ∀ j : ℕ, ‖m j‖ ^ h ≤ ‖(c j).det‖ := by
    intro j
    have h1 : ‖m j‖ ^ h * ‖(ci j).det‖ ≤ 1 := by
      have := mem_integers_iff_norm_le_one₄.1 (MatrixEntriesInSubring.det (T := OO K) (intF_iff.1 (hci j)))
      rwa [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow] at this
    have h2 : ‖(c j).det‖ * ‖(ci j).det‖ = 1 := by
      rw [← norm_mul, ← Matrix.det_mul, hinv j, Matrix.det_one, norm_one]
    calc ‖m j‖ ^ h = ‖m j‖ ^ h * (‖(ci j).det‖ * ‖(c j).det‖) := by
          rw [mul_comm ‖(ci j).det‖, h2, mul_one]
      _ = (‖m j‖ ^ h * ‖(ci j).det‖) * ‖(c j).det‖ := by ring
      _ ≤ 1 * ‖(c j).det‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖(c j).det‖ := one_mul _
  have hp := hlim.pow h
  rw [one_pow] at hp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hp tendsto_const_nhds hlow hup
end Det

section Entry
variable {K : Type} [CommRing K] [CharP K p] [PerfectRing K p]

theorem cc_apply (x : WittVector p K) : constantCoeff x = x.coeff 0 := rfl

theorem mem_SN_of_mem_SN_succ {S : Subring K} {ν : ℕ} {x : WittVector p K} (hx : x ∈ WittSubringOfLowCoeffs p S (ν + 1)) :
    x ∈ WittSubringOfLowCoeffs p S ν :=
  mem_wittSubringOfLowCoeffs.2 fun n hn => mem_wittSubringOfLowCoeffs.1 hx n (by omega)

theorem init_mem_wittSubringOfCoeffs {S : Subring K} {L : ℕ} {x : WittVector p K} (hx : x ∈ WittSubringOfLowCoeffs p S L) :
    init L x ∈ WittSubringOfCoeffs p S :=
  mem_wittSubringOfCoeffs.2 fun n => by
    simp only [init, select, coeff_mk]
    split_ifs with hn
    · exact mem_wittSubringOfLowCoeffs.1 hx n hn
    · exact S.zero_mem

theorem entry {S : Subring K} (L : ℕ) {x : WittVector p K} (hx : x ∈ WittSubringOfLowCoeffs p S L) :
    ∃ w : WittVector p K, ∀ u : WittVector p K,
      x + (p : WittVector p K) ^ L * u ∈ WittSubringOfLowCoeffs p S (L + 1) ↔ (w + u).coeff 0 ^ p ^ L ∈ S := by
  obtain ⟨w, hw⟩ := exists_ppow_mul L (tail L x) fun n hn => by
    simp only [tail, select, coeff_mk]; rw [if_neg (by omega)]
  refine ⟨w, fun u => ?_⟩
  have e : x + (p : WittVector p K) ^ L * u = init L x + (p : WittVector p K) ^ L * (w + u) := by
    rw [mul_add, ← hw, ← add_assoc, init_add_tail]
  rw [e]
  exact add_pow_mul_mem_wittSubringOfLowCoeffs_iff (wittSubring_le_truncatedWittSubring _ _ (init_mem_wittSubringOfCoeffs hx)) _
end Entry

end
end AbsoluteGrothendieck.WittFrames.SphericallyCompleteFrames
