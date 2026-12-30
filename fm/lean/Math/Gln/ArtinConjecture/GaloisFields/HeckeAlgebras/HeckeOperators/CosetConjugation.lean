import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeConvolutionCommute
import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key07
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.ConvolutionEigenfunction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeRightTranslation
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem mul_jFin_eq_jFin_conj_mul (v : RamanujanSelberg.Pl k) (h : RamanujanSelberg.G k r) (a : GL (Fin r) (v.adicCompletion k)) :
    h * RamanujanSelberg.finitePlaceEmbedding v a = RamanujanSelberg.finitePlaceEmbedding v (cpt v h * a * (cpt v h)⁻¹) * h := by
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.EigenfunctionModule₂.split_v v h
  have e := ArtinGaloisProofs.EigenfunctionModule₂.comm_v v _ h1 (cpt v h * a * (cpt v h)⁻¹)
  rw [map_mul, map_mul, map_inv] at e ⊢
  generalize h * (RamanujanSelberg.finitePlaceEmbedding v (cpt v h))⁻¹ = h' at h2 e
  generalize RamanujanSelberg.finitePlaceEmbedding v (cpt v h) = c at h2 e
  generalize RamanujanSelberg.finitePlaceEmbedding v a = b at e
  subst h2
  calc h' * c * b = h' * (c * b * c⁻¹) * c := by group
    _ = c * b * c⁻¹ * h' * c := by rw [e]
    _ = _ := by group

theorem orbit_conj {A : Type} [Group A] (K : Subgroup A) (t : A)
    (hf : (MulAction.orbit K (t : A ⧸ K)).Finite) (F : A → ℂ) (hF : ∀ x ∈ K, ∀ a, F (a * x) = F a) (c : A) (hc : c ∈ K) :
    ∑ δ ∈ hf.toFinset, F (c * δ.out * c⁻¹) = ∑ δ ∈ hf.toFinset, F δ.out := by
  refine Finset.sum_equiv (MulAction.toPerm (⟨c, hc⟩ : K)) (fun δ => ?_) (fun δ _ => ?_)
  · simp only [Set.Finite.mem_toFinset, MulAction.toPerm_apply]
    rw [← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff (a := (⟨c, hc⟩ : K) • δ), MulAction.orbit_smul]
  · rw [MulAction.toPerm_apply, hF _ (K.inv_mem hc)]
    have e : (⟨c, hc⟩ : K) • δ = ((c * δ.out : A) : A ⧸ K) := by
      conv_lhs => rw [← QuotientGroup.out_eq' δ]
      rfl
    rw [e]
    obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul K (c * δ.out)
    rw [hx, hF _ x.2]

theorem hecke_sum (p : RamanujanSelberg.Pl k) (y : GL (Fin r) (p.adicCompletion k)) (f : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.hecke p y f g = ∑ δ ∈ (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite p y).toFinset, f (g * RamanujanSelberg.finitePlaceEmbedding p δ.out) := by
  unfold RamanujanSelberg.hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite p y)]

theorem int_mul (Z : Fix k r) (α w : RamanujanSelberg.G k r → ℂ) (hα : Continuous α) (hs : HasCompactSupport α) (hw : Continuous w)
    (a b : RamanujanSelberg.G k r) : Integrable (fun h => α h * w (a * h * b)) Z.μ := by
  haveI := Z.h
  haveI : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  exact (hα.mul (hw.comp ((continuous_const.mul continuous_id).mul continuous_const))).integrable_of_hasCompactSupport
    hs.mul_right

theorem main [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (α w : RamanujanSelberg.G k r → ℂ) (p : RamanujanSelberg.Pl k)
    (y : GL (Fin r) (p.adicCompletion k)) (hα : IsAdelicTestFunction₂ Sg α) (hw : Z.L2 Sg w) (hp : p ∉ Sg) :
    Z.R α (RamanujanSelberg.hecke p y w) = RamanujanSelberg.hecke p y (Z.R α w) := by
  funext g
  have hc : Continuous α := (hα.1 []).1
  have hs := hα.2.2.1
  obtain ⟨hsup, -⟩ := hα.2.2.2.2 p hp
  have hK := hw.2.2.1 p hp
  rw [hecke_sum]
  unfold Fix.R
  rw [← integral_finset_sum _ (fun δ _ => by simpa using int_mul Z α w hc hs hw.1 (g * RamanujanSelberg.finitePlaceEmbedding p δ.out) 1)]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  simp only [hecke_sum, ← Finset.mul_sum]
  by_cases h0 : α h = 0
  · rw [h0, zero_mul, zero_mul]
  congr 1
  have hcK := hsup h h0
  have hF : ∀ x ∈ RamanujanSelberg.KO p r, ∀ a, (fun a => w (g * RamanujanSelberg.finitePlaceEmbedding p a * h)) (a * x) = (fun a => w (g * RamanujanSelberg.finitePlaceEmbedding p a * h)) a := by
    intro x hx a
    have hx' : (cpt p h)⁻¹ * x * cpt p h ∈ RamanujanSelberg.KO p r :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hcK) hx) hcK
    have e := mul_jFin_eq_jFin_conj_mul p h ((cpt p h)⁻¹ * x * cpt p h)
    have e' : cpt p h * ((cpt p h)⁻¹ * x * cpt p h) * (cpt p h)⁻¹ = x := by group
    rw [e'] at e
    show w (g * RamanujanSelberg.finitePlaceEmbedding p (a * x) * h) = w (g * RamanujanSelberg.finitePlaceEmbedding p a * h)
    rw [map_mul, mul_assoc, mul_assoc, ← e, ← mul_assoc, ← mul_assoc, hK _ hx' _, mul_assoc]
  have key := orbit_conj (RamanujanSelberg.KO p r) y (ArtinGaloisProofs.BoundedMeasurableKey.orbit_finite p y) (fun a => w (g * RamanujanSelberg.finitePlaceEmbedding p a * h)) hF (cpt p h) hcK
  rw [← key]
  refine Finset.sum_congr rfl fun δ _ => ?_
  show w _ = w _
  rw [mul_assoc g h, mul_jFin_eq_jFin_conj_mul p h, ← mul_assoc]

end ArtinGaloisProofs.HeckeRightTranslation

theorem ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises.hkR_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises.HkR := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralComparisonPremises.HkR ArtinGalois.AdelicMeasuresSpectralDensities.ForallCMFieldData
  intro k _ _ _ r Z _ Sg α w p y hα hw hp
  exact ArtinGaloisProofs.HeckeRightTranslation.main Z Sg α w p y hα hw hp
