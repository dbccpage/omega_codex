import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.CoefficientExpansion
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.Pair ArtinGalois.InducedDatumApproximation

theorem truncatedCoefficient_sum (hPl : PlAx) {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (Δ : Dat k) (Y : ℝ) (u : ℂ)
    (β θ : ℝ) (hu : u.re = -β) (hθ : θ ≤ 6 * β) (hSum : Summable fun p => ‖term Δ Δ (-(8 * β : ℝ)) p‖) :
    ∑ᶠ p, ‖truncatedCoefficient Tw Δ Y u p‖ ^ 2 * ((ArtinGalois.AW.Places.nm (B := places k) p : ℕ) : ℝ) ^ θ ≤
      ∑' p, ‖term Δ Δ (-(8 * β : ℝ)) p‖ := by
  have hF := truncatedCoefficient_supp hPl Tw Δ Y u
  rw [finsum_eq_sum_of_support_subset (s := hF.toFinset) _ (fun p hp => by
    rw [Set.Finite.coe_toFinset]
    intro h0
    apply hp
    simp [h0])]
  have hle : ∀ p ∈ hF.toFinset, ‖truncatedCoefficient Tw Δ Y u p‖ ^ 2 * ((ArtinGalois.AW.Places.nm (B := places k) p : ℕ) : ℝ) ^ θ ≤
      ‖term Δ Δ (-(8 * β : ℝ)) (ArtinGaloisProofs.g1true.toPlaceNat p)‖ := by
    intro p hp
    have ha := (hF.mem_toFinset).1 hp
    have hdeg : 0 < ArtinGalois.AW.Places.deg p := p.1.2.2.pos
    unfold truncatedCoefficient at ha ⊢
    split_ifs at ha ⊢ with hc
    · have hq1 : (1 : ℝ) ≤ RamanujanSelberg.q (wOf p) := le_trans (by norm_num) (two_le_residueCard₂ _)
      have hnm : ((ArtinGalois.AW.Places.nm (B := places k) p : ℕ) : ℝ) = RamanujanSelberg.q (wOf p) ^ ArtinGalois.AW.Places.deg p := by
        rw [ArtinGaloisProofs.g1true.absNorm_wOf]; unfold RamanujanSelberg.q; push_cast; rfl
      rw [hnm]
      have h := coef_norm (Δ (wOf p) (ArtinGalois.AW.Places.deg p)) (RamanujanSelberg.q (wOf p)) hq1 (ArtinGalois.AW.Places.deg p) hdeg u β θ hu hθ
      refine h.trans (le_of_eq ?_)
      unfold term ArtinGaloisProofs.g1true.toPlaceNat
      have e : ArtinGalois.AW.Places.deg p - 1 + 1 = ArtinGalois.AW.Places.deg p := Nat.sub_add_cancel hdeg
      simp only [e]
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hdeg.ne'), e]
      simp only [sub_add_cancel]
    · exact absurd (if_neg hc) ha
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.sum_image (g := ArtinGaloisProofs.g1true.toPlaceNat) (f := fun x => ‖term Δ Δ (-(8 * β : ℝ)) x‖)
    (fun a _ b _ h => ArtinGaloisProofs.g1true.toPlaceNat_bij.1 h)]
  exact hSum.sum_le_tsum _ (fun _ _ => norm_nonneg _)

end ArtinGaloisProofs.TraceWeightEstimate
