import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Breaks.SchurLemma
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.RankOneSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.IrreducibleNoBreak
open PadicHodge
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

theorem stepWeights_sum (b κ : ℕ) : (ArtinGalois.Data.stepWeights b κ).sum = 0 := by
  have h : ∑ j ∈ Finset.Icc (-(b : ℤ)) b, j * (κ : ℤ) = 0 := by
    have e : ∑ j ∈ Finset.Icc (-(b : ℤ)) b, j * (κ : ℤ) = ∑ j ∈ Finset.Icc (-(b : ℤ)) b, (-j) * (κ : ℤ) :=
      Finset.sum_nbij' (fun j => -j) (fun j => -j) (by intro j hj; simp at hj ⊢; omega)
        (by intro j hj; simp at hj ⊢; omega) (by simp) (by simp) (by simp)
    have e2 : ∑ j ∈ Finset.Icc (-(b : ℤ)) b, (-j) * (κ : ℤ) = -∑ j ∈ Finset.Icc (-(b : ℤ)) b, j * (κ : ℤ) := by
      rw [← Finset.sum_neg_distrib]; simp [neg_mul]
    linarith
  show ((Finset.Icc (-(b : ℤ)) b).val.map (· * (κ : ℤ))).sum = 0
  rw [← Finset.sum_eq_multiset_sum]; exact h

theorem stepWeights_card_eq (b κ : ℕ) : (ArtinGalois.Data.stepWeights b κ).card = 2 * b + 1 := by
  rw [ArtinGalois.Data.stepWeights, Multiset.card_map, Finset.card_val, Int.card_Icc]; omega

theorem norm_one {b κ : ℕ} {H₀ : Subgroup (Γ p)} (hH₀ : IsOpen (H₀ : Set (Γ p))) {U : LRep p (2 * b + 1)}
    {r : Γ p → Matrix (Fin (2 * b + 1)) (Fin (2 * b + 1)) (Qp p)} (hc : Crys H₀ U)
    (hht : ∀ γ, HasHT H₀ U γ (ArtinGalois.Data.stepWeights b κ)) (hWD : IsWeilDeligneRepOf H₀ U r 0)
    {γ : Γ p} (hγ : γ ∈ H₀) {F : ℕ} (hF : 0 < F) (hd : Deg γ 0 F) {μ : Qp p}
    (hμ : r γ = μ • (1 : Matrix (Fin (2 * b + 1)) (Fin (2 * b + 1)) (Qp p))) : ‖μ‖ = 1 := by
  have hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides H₀ F := ⟨hF, fun x hx h1 => by
    have := hd x h1; rw [hx _ hγ] at this; simpa using this⟩
  have hFm : EichlerShimuraIwahori.HasFrobeniusMatrix H₀ U F (r γ) := (EichlerShimuraIwahori.laws_holds p).wd _ H₀ U F r 0 γ hRD hc hWD hγ hd
  have hFd := (EichlerShimuraIwahori.laws_holds p).det _ H₀ U (PeriodModule.DeterminantDeRhamWeights.detCharacter₂ U) F (r γ) (fun g _ => PeriodModule.DeterminantDeRhamWeights.detCharacter_val_zero_zero U g) hFm
  have hcd : Crys H₀ (PeriodModule.DeterminantDeRhamWeights.detCharacter₂ U) := PeriodModule.DeterminantDeRhamWeights.crystalline_of_frobeniusMatrix (PeriodModule.DeterminantDeRhamWeights.isRep_detCharacter₂ hc.1) hFd
  have hL : IsHodgeTateLocal H₀ U := (local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws p).cris_dR _ _ _ hc)
  have hhd : ∀ δ, HasHT H₀ (PeriodModule.DeterminantDeRhamWeights.detCharacter₂ U) δ {0} := fun δ => by
    have := LocalCoefficients.Det.ht_det (PeriodModule.DeterminantDeRhamWeights.isRep_detCharacter₂ hc.1) (fun g _ => PeriodModule.DeterminantDeRhamWeights.detCharacter_val_zero_zero U g) hL (hht δ)
    rwa [stepWeights_sum] at this
  have := PadicHodge.fin_fixed H₀ hH₀
  have hK := PeriodModule.FrobeniusSlopePoint.fix_eq hH₀
  rw [← hK] at hRD hcd hFd hhd
  have key := EichlerShimuraIwahori.slope1T p (IntermediateField.fixedField H₀) (PeriodModule.DeterminantDeRhamWeights.detCharacter₂ U) F (r γ).det (fun _ => 0)
    hRD hcd hFd hhd
  simp only [Finset.sum_const_zero, mul_zero, zpow_zero] at key
  rw [hμ, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow, ← pow_mul] at key
  have hpos : 0 < (2 * b + 1) * Module.finrank ℚ_[p] (IntermediateField.fixedField H₀) :=
    Nat.mul_pos (by omega) Module.finrank_pos
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').1 key

end ArtinGaloisProofs.IrreducibleNoBreak
