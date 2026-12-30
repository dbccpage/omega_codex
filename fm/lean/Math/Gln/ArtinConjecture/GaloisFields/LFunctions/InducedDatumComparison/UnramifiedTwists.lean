import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedDatumPositivePairing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGaloisProofs.e_tw

def ExistsUnramifiedTwistCharacter (F : Type) [Field F] [NumberField F] : Prop := ∀ t : ℝ, ∃ χ : RamanujanSelberg.Form F, χ.n = 1 ∧
  ∀ v, RamanujanSelberg.Sat v χ.φ {((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I)}

variable {F : Type} [Field F] [NumberField F]

theorem one_lt_residueCardinality (v : RamanujanSelberg.Pl F) : 1 < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem chr_star {χ : RamanujanSelberg.G F 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) (d : (RamanujanSelberg.Ad F)ˣ) :
    chr (cusp_star hχ) d = star (chr hχ d) := by
  show star (χ (RamanujanSelberg.blockScalarDiagonal 1 d)) / star (χ 1) = star (χ (RamanujanSelberg.blockScalarDiagonal 1 d) / χ 1)
  rw [star_div₀]

theorem twist_back {n : ℕ} {χ : RamanujanSelberg.G F 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) (φ : RamanujanSelberg.G F n → ℂ) :
    twist (cusp_star hχ) (twist hχ φ) = φ := by
  funext g
  have h := chr_norm hχ (Matrix.GeneralLinearGroup.det g)
  show φ g * chr hχ (Matrix.GeneralLinearGroup.det g) * chr (cusp_star hχ) (Matrix.GeneralLinearGroup.det g) = φ g
  erw [chr_star hχ (Matrix.GeneralLinearGroup.det g)]
  rw [mul_assoc]
  erw [Complex.mul_conj']
  simp [h]

theorem twist_datum (hA : ExistsUnramifiedTwistCharacter F) (f : RamanujanSelberg.Form F) (hf : Sph f.φ) (t : ℝ) :
    ∃ g : RamanujanSelberg.Form F, Sph g.φ ∧ cuspFormDatum g = fun v m => (((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I)) ^ m * cuspFormDatum f v m := by
  obtain ⟨⟨nχ, pχ, χ, hχ⟩, h1, hv⟩ := hA t
  dsimp only at h1
  subst h1
  refine ⟨⟨f.n, f.pos, twist hχ f.φ, cusp_twist hχ f.cusp⟩, ?_, ?_⟩
  · filter_upwards [hf]
    rintro v ⟨a, ha⟩
    exact ⟨_, sat_twist hχ ha (hv v)⟩
  funext v m
  simp only [cuspFormDatum]
  by_cases h : ∃ a, RamanujanSelberg.Sat v f.φ a
  · obtain ⟨a, ha⟩ := h
    rw [sat_eq (cusp_twist hχ f.cusp).ne (sat_twist hχ ha (hv v)), sat_eq f.cusp.ne ha, ps_mul]
    simp [ps, mul_comm]
  · have h' : ¬ ∃ a, RamanujanSelberg.Sat v (twist hχ f.φ) a := by
      rintro ⟨a, ha⟩
      apply h
      have := sat_twist (cusp_star hχ) ha (by simpa using sat_star (hv v))
      rw [twist_back hχ f.φ] at this
      exact ⟨_, this⟩
    simp only [sat, dif_neg h, dif_neg h']
    simp [ps]

theorem term_shift (a a' : Dat F) (t : ℝ) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    term a (fun v m => (((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I)) ^ m * a' v m) z p = term a a' (z + t * I) p := by
  obtain ⟨v, j⟩ := p
  have hq : (0 : ℝ) < RamanujanSelberg.q v := one_pos.trans (ArtinGaloisProofs.InducedDatumPositivePairing.one_lt_residueCardinality v)
  have h0 : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  simp only [term]
  rw [show ((j : ℂ) + 1) * (1 + (z + t * I)) = ((j : ℂ) + 1) * (1 + z) + ((j : ℂ) + 1) * (t * I) by ring,
    Complex.cpow_add _ _ h0]
  have e : star ((((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I)) ^ (j + 1)) = (((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((j : ℂ) + 1) * (t * I)))⁻¹ := by
    rw [← Complex.cpow_nat_mul, Complex.cpow_def_of_ne_zero h0, Complex.cpow_def_of_ne_zero h0, ← Complex.exp_neg,
      ← Complex.ofReal_log hq.le, show ∀ x : ℂ, star x = starRingEnd ℂ x from fun _ => rfl, ← Complex.exp_conj]
    congr 1
    push_cast
    simp only [map_mul, map_add, map_one, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [star_mul', e]
  field_simp

theorem cont_shift {a a' : Dat F} {G : ℂ → ℂ} (t : ℝ) (h : Cont a a' G) :
    Cont a (fun v m => (((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I)) ^ m * a' v m) (fun z => G (z + t * I)) := by
  obtain ⟨⟨U, hU, hsub, hmer⟩, hG⟩ := h
  refine ⟨⟨(fun z => z + t * I) ⁻¹' U, hU.preimage (by fun_prop), fun z hz => hsub (by simpa using hz), ?_⟩,
    fun z hz => ?_⟩
  · intro z hz
    exact (hmer _ hz).comp_analyticAt (g := fun z : ℂ => z + t * I) (by fun_prop)
  · show G (z + t * I) = _
    rw [hG (z + t * I) (by simpa using hz)]
    simp only [Z, term_shift]

end ArtinGaloisProofs.InducedDatumPositivePairing
