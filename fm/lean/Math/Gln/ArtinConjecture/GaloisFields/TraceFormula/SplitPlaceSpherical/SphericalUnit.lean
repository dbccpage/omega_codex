import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceSpherical.CentralTwist
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem sphericalUnit_spec (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (hw : conjOf w ≠ w) (hN : N ≠ 0)
    (t : RamanujanSelberg.G k N) (t₁ : GL (Fin N) (w.adicCompletion k)) (c : ℂ)
    (Φ0 : Matrix (Fin N) (Fin N) (w.adicCompletion k) → ℂ)
    (h1 : cpt w t = t₁) (h2 : io g w (cpt (conjOf w) t) = t₁)
    (ω : (w.adicCompletion k)ˣ →* ℂˣ) (hω : ∀ a : (w.adicCompletion k)ˣ, ‖(a : w.adicCompletion k)‖ = 1 → ω a = 1)
    (hΦ : ∀ s, Φ0 s = c * if hz : ∃ z : (w.adicCompletion k)ˣ, ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent (x := LocalCorrespondence.lf w)
      ((z : w.adicCompletion k)⁻¹ • ((t₁⁻¹ : GL (Fin N) (w.adicCompletion k)).val * s * t₁.val)) 0
      then (ω hz.choose : ℂ) else 0)
    (s : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) :
    (cpt w s ∈ RamanujanSelberg.KO w N → Φ0 (cpt w (g.act s t⁻¹)).val = c) ∧
    (Φ0 (cpt w (g.act s t⁻¹)).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
      cpt w (RamanujanSelberg.blockScalarDiagonal N z * s) ∈ RamanujanSelberg.KO w N ∧ cpt (conjOf w) (RamanujanSelberg.blockScalarDiagonal N z * s) ∈ RamanujanSelberg.KO (conjOf w) N) := by
  have hact : cpt w (g.act s t⁻¹) = t₁ * cpt w s * t₁⁻¹ := by
    rw [act_w, map_inv, map_inv, inv_inv, h1, map_inv, h2]
  have hin : ∀ S : GL (Fin N) (w.adicCompletion k),
      (t₁⁻¹ : GL (Fin N) (w.adicCompletion k)).val * (t₁ * S * t₁⁻¹).val * t₁.val = S.val := fun S => by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  rw [hact, hΦ]
  simp only [hin]
  constructor
  · intro hS
    have hex : ∃ z : (w.adicCompletion k)ˣ, ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent (x := LocalCorrespondence.lf w)
        ((z : w.adicCompletion k)⁻¹ • (cpt w s).val) 0 :=
      ⟨1, by rw [Units.val_one, inv_one, one_smul]; exact congO_of_mem_KO hS⟩
    rw [dif_pos hex]
    have hz := hex.choose_spec
    have hn : ‖((hex.choose : (w.adicCompletion k)ˣ) : w.adicCompletion k)‖ = 1 := by
      have hd := hz.2.1
      rw [Matrix.det_smul, norm_mul, norm_pow, norm_det_eq_one_of_mem_KO₃ hS, mul_one, Fintype.card_fin, norm_inv] at hd
      have := (pow_eq_one_iff_of_nonneg (inv_nonneg.2 (norm_nonneg _)) hN).1 hd
      exact inv_eq_one.1 this
    rw [hω _ hn, Units.val_one, mul_one]
  · intro hne
    by_cases hex : ∃ z : (w.adicCompletion k)ˣ, ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent (x := LocalCorrespondence.lf w)
        ((z : w.adicCompletion k)⁻¹ • (cpt w s).val) 0
    swap
    · rw [dif_neg hex, mul_zero] at hne
      exact absurd rfl hne
    have hz := hex.choose_spec
    have hK : cpt w (RamanujanSelberg.blockScalarDiagonal N (mkZ g w hw hex.choose) * s) ∈ RamanujanSelberg.KO w N := by
      have hv : (cpt w (RamanujanSelberg.blockScalarDiagonal N (mkZ g w hw hex.choose) * s)).val =
          ((hex.choose : w.adicCompletion k)⁻¹) • (cpt w s).val := by
        rw [localComponent_scalar_mul, centralIdele_apply_eq_inv, Units.val_inv_eq_inv_val]
      apply mem_KO_of_norm_entry_le_of_norm_det
      · intro a b
        rw [hv]
        exact hz.1 a b
      · rw [hv]
        exact hz.2.1
    refine ⟨mkZ g w hw hex.choose, centralIdele_mul_conj_eq_one g w hw hex.choose, hK, ?_⟩
    rw [localComponent_conjOf_eq_of_inS g w (inS_scalar_mul g _ (centralIdele_mul_conj_eq_one g w hw hex.choose) hs)]
    exact io_symm_mem_KO g w (inv_mem hK)

end ArtinGaloisProofs.SplitOutsideComparison
