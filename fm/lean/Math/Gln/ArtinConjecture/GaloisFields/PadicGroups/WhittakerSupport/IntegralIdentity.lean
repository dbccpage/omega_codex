import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.Integrability
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerSupport
variable {x : LF}

def mk1 (θ : x.K) (hθ : θ ≠ 0) : x.G 1 :=
  GeneralLinearGroup.mkOfDetNeZero (of fun _ _ => θ) (by rw [Matrix.det_unique]; exact hθ)

theorem eq_of_entry_eq_rank_one {θ : x.K} (hθ : θ ≠ 0) (h : x.G 1) (hh : h.val 0 0 = θ) : h = mk1 θ hθ := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hh]
  rfl

theorem integrableOfWhittakerSupport_aux : ArtinGalois.ShellSumWhittakerSupport.IntegrableOfWhittakerSupport := by
  unfold ArtinGalois.ShellSumWhittakerSupport.IntegrableOfWhittakerSupport ArtinGalois.LocalZetaUnfolding.ElementaryIntegrable
  intro hWS hMP hGrW _hChk x n σ D W f m Φ hn _hgen hW hEl hinv
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have := D.haar
  obtain ⟨hm, hf1, hf2, -⟩ := hEl
  have heq : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g := fun v g => ArtinGaloisProofs.ElementaryZetaIntegral.whittaker_unipotent_mul₈ hW v g
  have hMod : Mod W := hGrW x (k + 2) σ D (by omega) W hW
  obtain ⟨Rf, hRf⟩ := ArtinGaloisProofs.ElementaryZetaIntegral.exists_fch_eq_zero_of_lt_norm D hf1 hf2
  obtain ⟨T, R, C, M, hb⟩ := hWS x (k + 2) D W m hn hm hMod heq hinv Rf
  obtain ⟨hM1, hM2⟩ := hMP x D
  refine ⟨(((k + 2 : ℕ) : ℝ) - 1) / 2 + M, fun s hs => ?_⟩
  have hI := whittaker_integrand_integrable D W f hf1 hf2 hinv hM1 Rf hRf T R C M hb s hs
  refine ⟨hI, ?_⟩
  let Fp : x.G 1 → ℂ := fun h => (∫ u : Fin (k + 2 - 2) × Fin 1 → x.K, ev (partialLongWeylTranslate 1 (tilde (FourierSmoothedWhittaker D f W))) (blk (k + 2) h u)
      ∂Measure.pi fun _ => D.dx) * 1 * (‖h.val.det‖ : ℂ) ^ (s - (((k + 2 : ℕ) : ℂ) - 1) / 2)
  let G : x.K → ℂ := fun θ => if hθ : θ = 0 then 0 else Fp (mk1 θ hθ)
  have ha : ∀ θ : x.K, ∫ ρ, itg D W f s (θ, ρ) ∂(Measure.pi fun _ => D.dx) = G θ * ((‖θ‖⁻¹ : ℝ) : ℂ) := by
    intro θ
    by_cases hθ : θ = 0
    · subst hθ
      simp only [G, dif_pos rfl, zero_mul]
      refine integral_eq_zero_of_ae (.of_forall fun ρ => ?_)
      simp [itg, ev_Gm_zero (show 2 ≤ k + 2 by omega)]
    · simp only [G, dif_neg hθ, Fp]
      unfold itg
      simp only []
      rw [integral_mul_const]
      rw [inner_eq D W f hf1 hf2 hinv hθ (mk1 θ hθ) rfl R (fun ρ hfc hev => by
        refine (hb θ ρ hθ ?_ hev).2.1
        by_contra hc; exact hfc (hRf _ (lt_of_not_ge hc))) |>.symm]
      have hdet : (mk1 θ hθ).val.det = θ := by
        show (of fun _ _ => θ : Matrix (Fin 1) (Fin 1) x.K).det = θ
        rw [Matrix.det_unique]; rfl
      rw [hdet]
      have hθc : ((‖θ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hθ).ne'
      rw [Complex.cpow_sub _ _ hθc, Complex.cpow_one, Complex.ofReal_inv]
      ring
  have hb' : Integrable (fun θ => G θ * ((‖θ‖⁻¹ : ℝ) : ℂ)) D.dx := by
    refine hI.integral_prod_left.congr (.of_forall fun θ => ?_)
    exact ha θ
  have hc : ∫ z, itg D W f s z ∂D.dx.prod (Measure.pi fun _ => D.dx) = ∫ θ, G θ * ((‖θ‖⁻¹ : ℝ) : ℂ) ∂D.dx := by
    rw [integral_prod _ hI]
    exact integral_congr_ae (.of_forall ha)
  have hd := hM2 G hb'
  rw [hc, ← hd.tsum_eq]
  unfold RankinSelbergIntegralLowerRank iwasawaIntegral₂
  rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  simp only [Fin.prod_univ_one, Fin.val_zero, Equiv.funUnique_symm_apply, uniqueElim_const, Nat.cast_one,
    Nat.cast_zero, sub_self, mul_zero, sub_zero, zero_mul, zpow_zero, one_mul]
  refine integral_congr_ae (.of_forall fun kk => ?_)
  have hne : (D.ϖ ^ a).val * kk.1.val 0 0 ≠ 0 := by
    rw [← norm_pos_iff, norm_uniformizer_zpow_mul_unit]; exact Real.rpow_pos_of_pos (by have := q_gt_one x; linarith) _
  set Mx := diagonal (fun _ : Fin 1 => (D.ϖ ^ a).val) * kk.1.val with hMx
  have h00 : Mx 0 0 = (D.ϖ ^ a).val * kk.1.val 0 0 := by
    rw [hMx, Matrix.diagonal_mul]
  have hdM : Mx.det ≠ 0 := by rw [Matrix.det_unique]; exact h00 ▸ hne
  simp only [G, dif_neg hne]
  have e2 : ev Fp Mx = Fp (GeneralLinearGroup.mkOfDetNeZero Mx hdM) := dif_pos hdM
  exact (congrArg Fp (eq_of_entry_eq_rank_one hne _ h00).symm).trans e2.symm

end ArtinGaloisProofs.WhittakerSupport
