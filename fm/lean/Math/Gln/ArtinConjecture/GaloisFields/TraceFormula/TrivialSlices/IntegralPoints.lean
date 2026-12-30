import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.UnitScalar
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

section G
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem component_scalar_mul₂ {N : ℕ} (w : RamanujanSelberg.Pl k) (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) :
    (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val = (pw w z.val) • (cpt w s).val := by
  rw [map_mul, Units.val_mul, cpt_val w (RamanujanSelberg.blockScalarDiagonal N z)]
  ext i j
  simp only [RamanujanSelberg.blockScalarDiagonal, Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · simp [i.isLt]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem norm_z (hC : ConjStd) (z : (RamanujanSelberg.Ad k)ˣ) (hz : z.val * g.c z.val = 1) (w : RamanujanSelberg.Pl k) :
    ‖pw w z.val‖ * ‖pw (conjOf w) z.val‖ = 1 := by
  have h1 : pw w z.val * pw w (g.c z.val) = 1 := by rw [← map_mul, hz, map_one]
  have h2 : ‖pw w (g.c z.val)‖ = ‖pw (conjOf w) z.val‖ := (hC k g.c g.hc).2 _ _
  rw [← h2, ← norm_mul, h1, norm_one]

theorem pw_units_val_ne_zero (w : RamanujanSelberg.Pl k) (z : (RamanujanSelberg.Ad k)ˣ) : pw w z.val ≠ 0 := by
  intro h
  have : pw w z.val * pw w (z⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [h, zero_mul] at this; exact zero_ne_one this

theorem localAbsDet_pos_integralPoints {r : ℕ} (a : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : 0 < localAbsDet a w := by
  unfold localAbsDet
  apply norm_pos_iff.2
  exact ((cpt w a).isUnit.map Matrix.detMonoidHom).ne_zero

theorem mem_KO_of_scalar_mul_mem_KO (hC : ConjStd) {N r : ℕ} (h2 : 2 * r < N) (a : RamanujanSelberg.G k r)
    (U : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (h1 : ∀ i, U i i = 1) (h0 : ∀ i j, j < i → U i j = 0)
    (X : RamanujanSelberg.G k N) (hX : X.val = blk N r a.val * U) (v : (places k).V) (hv : avF a v = 1)
    (z : (RamanujanSelberg.Ad k)ˣ) (hz : z.val * g.c z.val = 1)
    (hk : cpt v.1 (RamanujanSelberg.blockScalarDiagonal N z * g.act (GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)))) X) ∈ RamanujanSelberg.KO v.1 N)
    (hk' : cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal N z * g.act (GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)))) X) ∈ RamanujanSelberg.KO (conjOf v.1) N) :
    cpt v.1 (g.act (GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)))) X) ∈ RamanujanSelberg.KO v.1 N := by
  set s := g.act (GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)))) X with hs
  set w := v.1 with hw
  have hα : ‖pw w z.val‖ = 1 := by
    by_cases hsp : (places k).split v
    · have hsp' : localAbsDet a w * localAbsDet a (conjOf w) = 1 := by
        have := hv; unfold avF at this; rw [if_pos hsp] at this; exact this
      have hr : r ≤ N := by omega
      have h2' : 2 * r ≤ N := by omega
      obtain ⟨m1, d1⟩ := comp_minor_det g hC h2' hr a U h1 h0 X hX w
      obtain ⟨m2, -⟩ := comp_minor_det g hC h2' hr a U h1 h0 X hX (conjOf w)
      rw [ArtinGaloisProofs.g1true.conjOf_conjOf] at m2
      have k1 := norm_lowMinor_le_one_of_mem_KO w hk r hr
      rw [component_scalar_mul₂, lowMinor_smul, norm_mul, norm_pow, m1] at k1
      have k2 := norm_lowMinor_le_one_of_mem_KO (conjOf w) hk' r hr
      rw [component_scalar_mul₂, lowMinor_smul, norm_mul, norm_pow, m2] at k2
      have k3 := norm_det_eq_one_of_mem_integralGL₃ w hk
      rw [component_scalar_mul₂, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow] at k3
      have hA := localAbsDet_pos_integralPoints a w
      have hAb := localAbsDet_pos_integralPoints a (conjOf w)
      have hpos : 0 < ‖pw w z.val‖ := norm_pos_iff.2 (pw_units_val_ne_zero w z)
      refine alpha_one hpos hA hAb (norm_z g hC z hz w) hsp' k1 k2 ?_ h2
      calc ‖pw w z.val‖ ^ N * localAbsDet a (conjOf w) = ‖pw w z.val‖ ^ N * (‖(cpt w s).val.det‖ * localAbsDet a w) := by rw [d1]
        _ = (‖pw w z.val‖ ^ N * ‖(cpt w s).val.det‖) * localAbsDet a w := by ring
        _ = localAbsDet a w := by rw [k3, one_mul]
    · have hc : conjOf w = w := by
        by_contra hne; exact hsp hne
      have := norm_z g hC z hz w
      rw [hc] at this
      have hpos : 0 ≤ ‖pw w z.val‖ := norm_nonneg _
      nlinarith
  exact mem_KO_of_smul_mem_KO w (cpt w s) (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)) (pw w z.val) hα (component_scalar_mul₂ w z s) hk
end G
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
