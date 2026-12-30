import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.TransferStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CountabilityOfCuspForms.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.NormalisedTwists
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex Filter
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly ArtinGalois.PW DworkFamily.St ArtinGalois.Pair ArtinGalois.Aut

theorem q_ne_zero' {k : Fld} [NumberField k] (v : RamanujanSelberg.Pl k) : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0 := by
  have : (1 : ℝ) ≤ RamanujanSelberg.q v := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm v
    unfold RamanujanSelberg.q
    exact_mod_cast this.le
  exact_mod_cast (lt_of_lt_of_le one_pos this).ne'

theorem sat_of {k : Fld} [NumberField k] {n : ℕ} (φ : RamanujanSelberg.G k n → ℂ) (v : RamanujanSelberg.Pl k) (h : ∃ a, RamanujanSelberg.Sat v φ a) :
    RamanujanSelberg.Sat v φ (sat φ v) := by
  rw [sat, dif_pos h]; exact h.choose_spec

theorem dat_tw {k : Fld} [NumberField k] (g ρ : RamanujanSelberg.Form k) (t : ℝ) (hg : Sph g.φ)
    (h : ∀ᶠ w in cofinite, ∀ a : Multiset ℂ, RamanujanSelberg.Sat w g.φ a → (∃ b, RamanujanSelberg.Sat w ρ.φ b) ∧
      ∀ b, RamanujanSelberg.Sat w ρ.φ b → a = b.map (· * (RamanujanSelberg.q w : ℂ) ^ (-(t * Complex.I)))) :
    ∀ᶠ v in cofinite, ∀ m : ℕ, cuspFormDatum g v m = cuspFormDatum ρ v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t * I * m)) := by
  filter_upwards [h, hg] with v hv hs
  intro m
  have h1 := sat_of g.φ v hs
  obtain ⟨hb, hab⟩ := hv _ h1
  have h2 := hab _ (sat_of ρ.φ v hb)
  simp only [ArtinGalois.Pair.cuspFormDatum]
  rw [h2, ArtinGaloisProofs.a12_l1d.ps_map_mul, ← Complex.cpow_nat_mul]
  congr 2
  · push_cast; ring

theorem countable_normalisedForms : CountableNormalisedCuspForms := by
  intro hT k _ _
  obtain ⟨C, hC, hρ⟩ := ArtinGaloisProofs.sm2_count.count (K := k)
  have := hC.to_subtype
  choose ρ' hρ'C t hn hev using hρ
  refine Function.Injective.countable (f := fun f : Form k => (⟨ρ' f.out.1, hρ'C _⟩ : C)) ?_
  intro f₁ f₂ h
  have hρeq : ρ' f₁.out.1 = ρ' f₂.out.1 := congrArg Subtype.val h
  rw [← Quotient.out_eq f₁, ← Quotient.out_eq f₂]
  apply Quotient.sound
  show ArtinGalois.Pair.Near f₁.out.1 f₂.out.1
  have k1 := dat_tw _ _ _ f₁.out.2.1 (hev f₁.out.1)
  have k2 := dat_tw _ _ _ f₂.out.2.1 (hev f₂.out.1)
  rw [← hρeq] at k2
  set s := t f₂.out.1 - t f₁.out.1 with hs
  have htw : ArtinGalois.AutomorphicAnalyticInputs.Tw f₁.out.1 f₂.out.1 s := by
    filter_upwards [k1, k2] with v h1 h2
    intro m _
    rw [h2 m, h1 m, mul_assoc (ArtinGalois.Pair.cuspFormDatum _ v m), ← Complex.cpow_add _ _ (q_ne_zero' v)]
    congr 2
    rw [hs]; push_cast; ring
  have h0 := ArtinGaloisProofs.a12_l1d.tw_shift hT _ _ f₁.out.2 f₂.out.2 s htw
  filter_upwards [htw] with v hv
  intro m hm
  rw [hv m hm, h0]
  simp
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
