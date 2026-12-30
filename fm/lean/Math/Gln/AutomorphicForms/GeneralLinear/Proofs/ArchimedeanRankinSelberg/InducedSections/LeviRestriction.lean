import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.ModulusPowers

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockInducedRestriction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.OpenCellRestriction GeneralLinearForms.Proofs₂.RestrictionLieDerivative GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL

variable {𝕜 : Type} [RCLike 𝕜] {i l : ℕ}

def LeviBlockTranslate (m₁ : GL (Fin i) 𝕜) (g₀ : GL (Fin l) 𝕜) (g : GL (Fin (i + l)) 𝕜) (x : Fin l → Fin l → 𝕜) : Fin (i + l) → Fin (i + l) → 𝕜 :=
  of.symm (reindex finSumFinEquiv finSumFinEquiv (fromBlocks m₁.val 0 0 (g₀.val * of x)) * g.val)

theorem contDiff_EE (m₁ : GL (Fin i) 𝕜) (g₀ : GL (Fin l) 𝕜) (g : GL (Fin (i + l)) 𝕜) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (LeviBlockTranslate m₁ g₀ g) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
  show ContDiff ℝ _ fun x : Fin l → Fin l → 𝕜 => (reindex finSumFinEquiv finSumFinEquiv (fromBlocks m₁.val 0 0 (g₀.val * of x)) * g.val) a b
  simp only [Matrix.mul_apply]
  refine ContDiff.sum fun c _ => ContDiff.mul ?_ contDiff_const
  obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨sc, rfl⟩ := finSumFinEquiv.surjective c
  simp only [rx]
  rcases sa with a' | a' <;> rcases sc with c' | c'
  · simpa using contDiff_const
  · simpa using contDiff_const
  · simpa using contDiff_const
  · simp only [fromBlocks_apply₂₂, Matrix.mul_apply, of_apply]
    exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_apply_apply ℝ 𝕜 k c')

theorem leviBlockTranslate_val (m₁ : GL (Fin i) 𝕜) (g₀ k : GL (Fin l) 𝕜) (g : GL (Fin (i + l)) 𝕜) : LeviBlockTranslate m₁ g₀ g k.val = (bl m₁ (g₀ * k) * g).val := rfl

theorem smooth_comp_blockDiag_right {f : GL (Fin (i + l)) 𝕜 → ℂ} (hf : Sm f) (m₁ : GL (Fin i) 𝕜) (g : GL (Fin (i + l)) 𝕜) : Sm fun h : GL (Fin l) 𝕜 => f (bl m₁ h * g) := by
  obtain ⟨Φ, h1, h2⟩ := hf 1
  intro g₀
  refine ⟨fun x => Φ (LeviBlockTranslate m₁ g₀ g x), h1.comp (contDiff_EE m₁ g₀ g).contDiffOn ?_, fun h => ?_⟩
  · intro x hx
    let k : GL (Fin l) 𝕜 := ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)).unit
    have : LeviBlockTranslate m₁ g₀ g x = (bl m₁ (g₀ * k) * g).val := leviBlockTranslate_val m₁ g₀ k g
    show (of (LeviBlockTranslate m₁ g₀ g x)).det ≠ 0
    rw [this]; exact gl_det_val_ne_zero (bl m₁ (g₀ * k) * g)
  · have := h2 (bl m₁ (g₀ * h) * g)
    simp only [one_mul, MonoidHom.id_apply] at this ⊢
    rw [this]; rfl

theorem main : JacquetFunctionals.St_k1 → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → PrincipalSeriesConsTransformation := by
  intro _ hch 𝕜 _ l x L' f hf
  have h1 : ∀ e : CharacterEntry, ArchimedeanWhittaker.ch e (1 : 𝕜ˣ) = 1 := fun e => ((hch 𝕜).2.2.2.1 e).2.1
  refine ⟨fun u g => ?_, fun t m₂ g => ?_, fun m₁ g => ⟨?_, fun y t' g' hy => ?_⟩⟩
  · have := hf.2 (hi u) (fun _ => 1) g (uni_hi u)
    rw [torusDiag_fun_one, mul_one] at this
    rw [this]
    simp [h1, modulusPow_one]
  · have e1 : bl t m₂ = 1 * dg (Fin.append (fun _ : Fin 1 => dt t) fun _ : Fin l => (1 : 𝕜ˣ)) * bl 1 m₂ := by
      rw [one_mul, ← blockDiag_torusDiag_append, torusDiag_fun_one, ← gl1, ← blockDiag_mul, mul_one, one_mul]
    have hU1 : Uni (1 : GL (Fin (1 + l)) 𝕜) := fun a b _ => by simp [Matrix.one_apply]
    rw [e1, mul_assoc _ (bl 1 m₂) g, hf.2 1 _ _ hU1, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, h1, Units.val_one, modulusPow_one, mul_one, Finset.prod_const_one, Finset.univ_unique, Finset.prod_singleton]
    have hd : t.val.det = (dt t).val := rfl
    have hg : (x :: L').getD ((Fin.castAdd l (default : Fin 1)).val) 0 = x := by simp
    rw [hg, hd]
    have hm := modulusPow_mul_modulusPow (dt t).val ((((1 + l : ℕ) : ℂ) - 1) / 2 - ((Fin.castAdd l (default : Fin 1)).val : ℂ)) (-(l : ℂ) / 2)
    have hz : (((1 + l : ℕ) : ℂ) - 1) / 2 - ((Fin.castAdd l (default : Fin 1)).val : ℂ) + -(l : ℂ) / 2 = 0 := by
      simp; ring
    rw [hz, mp0] at hm
    linear_combination (ArchimedeanWhittaker.ch x (dt t) * f (bl 1 m₂ * g)) * hm
  · exact smooth_mul_of_smooth (smooth_comp_blockDiag_right hf.1 m₁ g) (Sm_md₂ _)
  · have e1 : bl m₁ (y * dg t' * g') = bl 1 y * dg (Fin.append (fun _ : Fin 1 => (1 : 𝕜ˣ)) t') * bl m₁ g' := by
      rw [← blockDiag_torusDiag_append, torusDiag_fun_one, ← blockDiag_mul, ← blockDiag_mul]; simp
    beta_reduce
    rw [e1, mul_assoc _ (bl m₁ g') g, hf.2 _ _ _ (unipotent_blockDiag_one_left y hy), Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, h1, Units.val_one, modulusPow_one, mul_one, Finset.prod_const_one, one_mul]
    have hdet : mp (y * dg t' * g').val.det (((1 : ℕ) : ℂ) / 2) = (∏ k : Fin l, mp (t' k).val (((1 : ℕ) : ℂ) / 2)) * mp g'.val.det (((1 : ℕ) : ℂ) / 2) := by
      have a1 := detModulusPow_mul (((1 : ℕ) : ℂ) / 2) (y * dg t') g'
      have a2 := detModulusPow_mul (((1 : ℕ) : ℂ) / 2) y (dg t')
      simp only [md'] at a1 a2
      rw [a1, a2, GeneralLinearForms.Proofs₂.ElementaryMatrixCommutation.det_uni y hy, modulusPow_one, one_mul, det_diagonal_units₂, mp_prod]
    rw [hdet]
    have hterm : ∀ k : Fin l, ArchimedeanWhittaker.ch ((x :: L').getD (Fin.natAdd 1 k).val 0) (t' k) * mp (t' k).val ((((1 + l : ℕ) : ℂ) - 1) / 2 - ((Fin.natAdd 1 k).val : ℂ)) * mp (t' k).val (((1 : ℕ) : ℂ) / 2) =
        ArchimedeanWhittaker.ch (L'.getD k.val 0) (t' k) * mp (t' k).val (((l : ℂ) - 1) / 2 - k.val) := by
      intro k
      have hg : (x :: L').getD (Fin.natAdd 1 k).val 0 = L'.getD k.val 0 := by
        have : (Fin.natAdd 1 k).val = k.val + 1 := by simp; omega
        rw [this]; simp
      rw [hg, mul_assoc, modulusPow_mul_modulusPow]
      congr 2
      simp; ring
    have hPQ : (∏ k : Fin l, ArchimedeanWhittaker.ch ((x :: L').getD (Fin.natAdd 1 k).val 0) (t' k) * mp (t' k).val ((((1 + l : ℕ) : ℂ) - 1) / 2 - ((Fin.natAdd 1 k).val : ℂ))) * (∏ k : Fin l, mp (t' k).val (((1 : ℕ) : ℂ) / 2)) =
        ∏ k : Fin l, ArchimedeanWhittaker.ch (L'.getD k.val 0) (t' k) * mp (t' k).val (((l : ℂ) - 1) / 2 - k.val) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ => hterm k
    linear_combination (f (bl m₁ g' * g) * mp g'.val.det (((1 : ℕ) : ℂ) / 2)) * hPQ

end GeneralLinearForms.Proofs₂.BlockInducedRestriction
