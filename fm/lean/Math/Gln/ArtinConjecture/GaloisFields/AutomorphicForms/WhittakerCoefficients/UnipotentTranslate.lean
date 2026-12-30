import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.UnipotentTranslation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.LeftEquivariance
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.BiInvariantFunctions
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeRightEquivariance
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem hecke_right (u : RamanujanSelberg.G k r) (v : RamanujanSelberg.Pl k) (t : GL (Fin r) (v.adicCompletion k)) (hv : cpt v u = 1)
    (F : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : RamanujanSelberg.hecke v t (fun g => F (g * u)) g = RamanujanSelberg.hecke v t F (g * u) := by
  unfold RamanujanSelberg.hecke
  congr 1; funext h; congr 1; funext _
  show F (g * _ * u) = _
  rw [mul_assoc, mul_assoc, ArtinGaloisProofs.SpectralSesquilinearForm.comm_j hv]

theorem hecke_left (F : RamanujanSelberg.G k r → ℂ) (hF : ∀ (a : RationalGeneralLinear k r) g, F (a.1 * g) = F g) (v : RamanujanSelberg.Pl k)
    (t : GL (Fin r) (v.adicCompletion k)) (a : RationalGeneralLinear k r) (g : RamanujanSelberg.G k r) : RamanujanSelberg.hecke v t F (a.1 * g) = RamanujanSelberg.hecke v t F g := by
  unfold RamanujanSelberg.hecke
  congr 1; funext h; congr 1; funext _
  rw [mul_assoc, hF]

theorem fold_right (u : RamanujanSelberg.G k r) (w : RamanujanSelberg.G k r → ℂ) :
    ∀ l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k)), (∀ p ∈ l, cpt p.1 u = 1) →
    l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun g => w (g * u)) =
      fun g => l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) w (g * u) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p l ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    funext g
    exact hecke_right u p.1 p.2 (hl p List.mem_cons_self) _ g

theorem fold_left (w : RamanujanSelberg.G k r → ℂ) (hw : ∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) :
    ∀ l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k)), ∀ (a : RationalGeneralLinear k r) g,
      l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) w (a.1 * g) = l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) w g := by
  intro l
  induction l with
  | nil => exact hw
  | cons p l ih =>
    intro a g
    simp only [List.foldr_cons]
    exact hecke_left _ ih p.1 p.2 a g

theorem whittakerCoefficient_rightTranslate_unipotent (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (hf : ∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g) (u : RamanujanSelberg.G k r)
    (hu : u ∈ AdelicUpperUnipotent k r) : Z.WhittakerCoefficientAt (fun g => f (g * u)) 1 = Z.χ u * Z.WhittakerCoefficientAt f 1 := by
  let uU : AdelicUpperUnipotent k r := ⟨u, hu⟩
  let Φ : AdelicUpperUnipotent k r → ℂ := fun y => f (y.1 * 1) * (Z.χ y.1)⁻¹
  have hne : Z.χ u ≠ 0 := by
    intro h0; have := ArtinGaloisProofs.SpectralMeasureRelations.chi_norm Z u; rw [h0, norm_zero] at this; exact zero_ne_one this
  have h1 : ∀ y : AdelicUpperUnipotent k r, f (y.1 * 1 * u) * (Z.χ y.1)⁻¹ = Z.χ u * Φ (y * uU) := by
    intro y
    have hχ : Z.χ (y.1 * u) = Z.χ y.1 * Z.χ u := ArtinGaloisProofs.SpectralMeasureRelations.chi_mul Z y.2 hu
    have e2 : (y * uU).1 = y.1 * u := rfl
    simp only [Φ, e2, hχ, mul_one]
    have hne' : Z.χ y.1 ≠ 0 := by
      intro h0; have := ArtinGaloisProofs.SpectralMeasureRelations.chi_norm Z y.1; rw [h0, norm_zero] at this; exact zero_ne_one this
    field_simp
  show (∫ y in Z.DU, f (y.1 * 1 * u) * (Z.χ y.1)⁻¹ ∂Z.μU) = Z.χ u * ∫ y in Z.DU, f (y.1 * 1) * (Z.χ y.1)⁻¹ ∂Z.μU
  simp only [h1]
  rw [integral_const_mul]
  congr 1
  have : Z.μU.IsHaarMeasure := Z.hU
  have hR : Z.μU.IsMulRightInvariant := ArtinGaloisProofs.a12_unimod.u_right Z
  have hmp : MeasurePreserving (· * uU) Z.μU Z.μU := measurePreserving_mul_right Z.μU uU
  have hme : MeasurableEmbedding (· * uU) := (MeasurableEquiv.mulRight uU).measurableEmbedding
  have e1 := hmp.setIntegral_preimage_emb hme Φ ((· * uU⁻¹) ⁻¹' Z.DU)
  have hpre : (· * uU) ⁻¹' ((· * uU⁻¹) ⁻¹' Z.DU) = Z.DU := by
    ext y; simp
  rw [hpre] at e1
  rw [e1]
  have hfd : IsFundamentalDomain ((RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) ((· * uU⁻¹) ⁻¹' Z.DU) Z.μU :=
    Z.fdU.preimage_of_equiv (measurePreserving_mul_right Z.μU uU⁻¹).quasiMeasurePreserving
      (e := id) Function.bijective_id (fun γ x => by simp [Subgroup.smul_def, mul_assoc])
  have := ArtinGaloisProofs.SpectralMeasureRelations.cntG (k := k) (r := r)
  have : SMulInvariantMeasure ((RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) (AdelicUpperUnipotent k r) Z.μU :=
    ⟨fun c s _ => measure_preimage_mul Z.μU (c : AdelicUpperUnipotent k r) s⟩
  refine hfd.setIntegral_eq Z.fdU (fun γ x => ?_)
  have hγ : (γ.1 : RamanujanSelberg.G k r) ∈ RationalGeneralLinear k r := Subgroup.mem_subgroupOf.1 γ.2
  have e1 : (γ • x).1 = γ.1.1 * x.1 := rfl
  simp only [Φ, e1, ArtinGaloisProofs.SpectralMeasureRelations.chi_mul Z γ.1.2 x.2, ArtinGaloisProofs.SpectralMeasureRelations.character_eq_one_of_mem_rationalPoints Z hγ, one_mul, mul_assoc]
  congr 1
  exact hf ⟨γ.1.1, hγ⟩ (x.1 * 1)

end ArtinGaloisProofs.HeckeRightEquivariance
