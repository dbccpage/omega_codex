import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.LocalReduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.DeepElement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.ConjugateCharacters
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.depthResZ

theorem exists_D (x : LocalCorrespondence.LF) (N : ℕ) : ∃ D : ℕ, ∀ ϖ : x.Kˣ, RamanujanSelberg.Unif x.v ϖ → ∀ d : ℕ, 0 < d → d ≤ N →
    ‖(ϖ : x.K) ^ D‖ ≤ ‖(d : x.K)‖ := by
  have hq := q1' x
  have hr : ((x.q : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hex : ∀ d : ℕ, ∃ m : ℕ, 0 < d → ((x.q : ℝ))⁻¹ ^ m < ‖(d : x.K)‖ := by
    intro d
    by_cases hd : 0 < d
    · have h0 : (d : x.K) ≠ 0 := by exact_mod_cast hd.ne'
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) hr
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose Dd hDd using hex
  refine ⟨∑ d ∈ Finset.range (N + 1), Dd d, fun ϖ hϖ d hd hdN => ?_⟩
  rw [norm_pow, ArtinGaloisProofs.NormCharacterOnUnits.unif_norm hϖ]
  have hle : Dd d ≤ ∑ d ∈ Finset.range (N + 1), Dd d :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  calc ((x.q : ℝ))⁻¹ ^ (∑ d ∈ Finset.range (N + 1), Dd d) ≤ ((x.q : ℝ))⁻¹ ^ Dd d :=
        pow_le_pow_of_le_one (by positivity) hr.le hle
    _ ≤ ‖(d : x.K)‖ := (hDd d hd).le

theorem key_of (hNU : ArtinGalois.PrincipalUnitNorms.NormUnit) : KeyZ := by
  unfold KeyZ
  intro hT hA hAN a ε r hL x z j n hn _ho
  obtain ⟨D, hD⟩ := exists_D x j.deg
  refine ⟨2 * D + 2, ?_⟩
  intro y jy χ ϖ e V hdeg hϖ hϖ' hInd hχ U hU χs X hX b ϖz hϖz hCe
  obtain ⟨ϖ', hϖe, hϖ'u⟩ := hϖ'
  have hn0 : 0 < n := hn.pos
  have hq := ArtinGaloisProofs.WeilGroupCharacters.unr_q hT.llc hL jy hdeg hϖ hϖe hϖ'u
  have hnorm : letI := jy.f.toAlgebra; Normal x.K y.K := by
    letI := jy.f.toAlgebra
    haveI := ArtinGaloisProofs.NormCharacterOnUnits.galois (j := jy) (n := n) ⟨hdeg, hn0, hq⟩
    infer_instance
  obtain ⟨h1, ⟨w0, hw0c, -, hw0⟩, -⟩ := hχ ϖ' hϖ'u
  obtain ⟨w, hw⟩ := eig_data hT hL jy j hn0 hdeg hq χ V hInd U hU χs X hX b
  obtain ⟨h, hh0, hcong, hne⟩ := deep hT hA hAN hNU hL jy j hn0 hdeg hq hnorm ϖ hϖ ϖ' hϖe hϖ'u ϖz hϖz D
    (hD ϖ hϖ) χ e (by omega) h1 w0 hw0c hw0 w⁻¹
  refine ⟨h, hh0, ?_, ?_⟩
  · unfold ArtinGalois.EllipticPrimeRank.Congr at hcong ⊢
    refine hcong.trans ?_
    rw [norm_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) (unif_lt hϖz).le (by omega)
  · obtain ⟨g, hg, -⟩ := hT.llc.2.1.2.1 x z j h
    obtain ⟨k, hk, hχk⟩ := hw h hh0 g hg
    have hk' := hne g hg k (by rw [inv_inv]; exact hk)
    rw [hχk]
    intro h11
    apply hk'
    ext i i'
    rw [Subsingleton.elim i 0, Subsingleton.elim i' 0, h11]
    rfl

end ArtinGaloisProofs.depthResZ

theorem ArtinGalois.PrincipalUnitNorms.depthRestrictionOfUnitNorms_holds : ArtinGalois.PrincipalUnitNorms.DepthRestrictionOfUnitNorms := by
  unfold ArtinGalois.PrincipalUnitNorms.DepthRestrictionOfUnitNorms
  intro hNU
  exact ArtinGaloisProofs.depthResZ.of_key (ArtinGaloisProofs.depthResZ.key_of hNU)
