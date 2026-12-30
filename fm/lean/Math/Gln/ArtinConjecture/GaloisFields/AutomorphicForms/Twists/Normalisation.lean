import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TwistConductor
set_option autoImplicit false
noncomputable section
open NumberField Filter Complex
open scoped Classical
namespace ArtinGaloisProofs.twNorm

theorem main (hCD : ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat) {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F)
    (hf : ArtinGalois.Aut.Sph f.φ) :
    ∃ (g : RamanujanSelberg.Form F) (t : ℝ), ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm g ∧ ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum f)
      (fun v m => ArtinGalois.Pair.cuspFormDatum g v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t * Complex.I) * m)) := by
  obtain ⟨cf, hcf⟩ := CyclicBaseChange.CentralCharacterForm.exists_cc f
  obtain ⟨Zf, hZf, hdf⟩ := der_sum (psi_all hCD f hf hcf)
  have hre : (∑ τ, (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).sum).re = 0 :=
    re_der_zero hdf (by rw [prod_infinitePlace_at_zero_eq_one hZf, map_one]) (fun s => hcf.nrm _)
  have hdn : (0 : ℝ) < (Module.finrank ℚ F : ℝ) * f.n := by
    have h1 : 0 < Module.finrank ℚ F := Module.finrank_pos
    have h2 := f.pos
    positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (∑ τ, (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).sum).im / ((Module.finrank ℚ F : ℝ) * f.n) := ⟨_, rfl⟩
  have hχ := ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter (ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := F) t)
  let g : RamanujanSelberg.Form F := ⟨f.n, f.pos, ArtinGaloisProofs.e_tw.twist hχ f.φ, ArtinGaloisProofs.e_tw.cusp_twist hχ f.cusp⟩
  have hg : ArtinGalois.Aut.Sph g.φ := by
    filter_upwards [hf] with v hv
    obtain ⟨a, ha⟩ := hv
    exact ⟨_, ArtinGaloisProofs.e_tw.sat_twist hχ ha (sat_chi t v)⟩
  refine ⟨g, t, ⟨hg, ?_⟩, ?_⟩
  · obtain ⟨cg, hcg⟩ := CyclicBaseChange.CentralCharacterForm.exists_cc g
    obtain ⟨Zg, hZg, hdg⟩ := der_sum (psi_all hCD g hg hcg)
    have eZ : Zf = Zg := funext fun w => placeZ_eq (hZf w) (hZg w)
    subst eZ
    set K : ℂ := -((t : ℂ) * Complex.I) * (Module.finrank ℚ F : ℂ) * (f.n : ℂ) with hKdef
    have hcg' : (fun s : ℝ => cg (∏ w, Zf w s)) =
        fun s : ℝ => cf (∏ w, Zf w s) * Complex.exp (K * s) := funext fun s => by
      rw [cen_twist hχ f hcf hcg, chr_chi, ArtinGaloisProofs.IdeleNormCharacters₂.chi_val, ideleNorm_prod_eq_exp_finrank_mul hZf, exp_cpow, ← Complex.exp_nat_mul]
      congr 2
      rw [hKdef]
      push_cast
      ring
    rw [hcg'] at hdg
    have hK : HasDerivAt (fun s : ℝ => Complex.exp (K * s)) (Complex.exp (K * ((0 : ℝ) : ℂ)) * (K * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul K).cexp
    have e := hdg.unique (hdf.mul hK)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, prod_infinitePlace_at_zero_eq_one hZf, map_one, one_mul] at e
    have hK' : K = -(((∑ τ, (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).sum).im : ℂ) * Complex.I) := by
      have h1 : ((Module.finrank ℚ F : ℂ) * (f.n : ℂ)) ≠ 0 := by exact_mod_cast hdn.ne'
      rw [hKdef, ht]
      push_cast
      linear_combination (-Complex.I) * div_mul_cancel₀ (((∑ τ, (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).sum).im : ℝ) : ℂ) h1
    show ∑ τ, (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter g τ).sum = 0
    rw [e, hK']
    conv_lhs => arg 1; rw [← Complex.re_add_im (∑ τ, (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).sum)]
    rw [hre]
    push_cast
    ring
  · show ∀ᶠ v in Filter.cofinite, ∀ m, 0 < m → _ = _
    filter_upwards [hf] with v hv m _
    obtain ⟨a, ha⟩ := hv
    show ArtinGalois.Pair.ps (ArtinGalois.Pair.sat f.φ v) m = ArtinGalois.Pair.ps (ArtinGalois.Pair.sat (ArtinGaloisProofs.e_tw.twist hχ f.φ) v) m * _
    rw [ArtinGaloisProofs.e_tw.sat_eq (ArtinGaloisProofs.e_tw.cusp_twist hχ f.cusp).ne (ArtinGaloisProofs.e_tw.sat_twist hχ ha (sat_chi t v)),
      ArtinGaloisProofs.e_tw.sat_eq f.cusp.ne ha, ps_map_mul]
    linear_combination (-(ArtinGalois.Pair.ps a m)) * q_pow (RamanujanSelberg.q v) (q_pos v) t m

end ArtinGaloisProofs.twNorm

theorem ArtinGalois.PW.twNormC_holds : ArtinGalois.PW.TwNormC := by
  unfold ArtinGalois.PW.TwNormC ArtinGalois.PW.TwNorm
  intro hCD F _ _ f hf
  exact ArtinGaloisProofs.twNorm.main hCD f hf
