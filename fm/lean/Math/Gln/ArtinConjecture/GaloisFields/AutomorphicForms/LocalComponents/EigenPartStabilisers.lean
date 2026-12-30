import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.ComponentsAtRamifiedPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaComponents.DecompositionUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.Cuspidality
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralSupport.HeckeL2
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeRightTranslation
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem satake_rightTranslate_other_place {k : Type} [Field k] [NumberField k] {N : ℕ} {v w : RamanujanSelberg.Pl k} (hvw : v ≠ w) (φ : RamanujanSelberg.G k N → ℂ)
    (a : Multiset ℂ) (x : GL (Fin N) (w.adicCompletion k)) (h : RamanujanSelberg.Sat v φ a) :
    RamanujanSelberg.Sat v (fun z => φ (z * RamanujanSelberg.finitePlaceEmbedding w x)) a := by
  refine ⟨h.1, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show φ (g * RamanujanSelberg.finitePlaceEmbedding v k * RamanujanSelberg.finitePlaceEmbedding w x) = φ (g * RamanujanSelberg.finitePlaceEmbedding w x)
    rw [mul_assoc, ArtinGaloisProofs.SpectralSesquilinearForm.jFin_comm hvw, ← mul_assoc]
    exact h.2.1 k hk _
  · have e := h.2.2 ϖ hϖ i hi (g * RamanujanSelberg.finitePlaceEmbedding w x)
    simp only [RamanujanSelberg.hecke, mul_assoc, ArtinGaloisProofs.SpectralSesquilinearForm.jFin_comm hvw] at e ⊢
    exact e

theorem stab_comp {k : Fld} [NumberField k] {N J : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {F : RamanujanSelberg.G k N → ℂ}
    {φ : Fin J → RamanujanSelberg.G k N → ℂ} {a : Fin J → RamanujanSelberg.Pl k → Multiset ℂ} (hE : EigDec Sg F J φ a) {w : RamanujanSelberg.Pl k}
    (hw : w ∈ Sg) (hF : IsOpen {x : GL (Fin N) (w.adicCompletion k) | ∀ y, F (y * RamanujanSelberg.finitePlaceEmbedding w x) = F y}) (j : Fin J) :
    IsOpen {x : GL (Fin N) (w.adicCompletion k) | ∀ y, φ j (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ j y} := by
  let H : Subgroup (GL (Fin N) (w.adicCompletion k)) :=
    { carrier := {x | ∀ y, φ j (y * RamanujanSelberg.finitePlaceEmbedding w x) = φ j y}
      mul_mem' := fun {a b} ha hb y => by
        have e : RamanujanSelberg.finitePlaceEmbedding w (a * b) = RamanujanSelberg.finitePlaceEmbedding w a * RamanujanSelberg.finitePlaceEmbedding w b := map_mul _ a b
        rw [e, ← mul_assoc, hb, ha]
      one_mem' := fun y => by
        have e : RamanujanSelberg.finitePlaceEmbedding (n := N) w 1 = 1 := map_one _
        rw [e, mul_one]
      inv_mem' := fun {a} ha y => by
        have e : RamanujanSelberg.finitePlaceEmbedding w a⁻¹ * RamanujanSelberg.finitePlaceEmbedding w a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        have := ha (y * RamanujanSelberg.finitePlaceEmbedding w a⁻¹)
        rw [mul_assoc, e, mul_one] at this
        exact this.symm }
  refine H.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (hF.mem_nhds ?_) ?_)
  · intro y
    have e : RamanujanSelberg.finitePlaceEmbedding (n := N) w 1 = 1 := map_one _
    rw [e, mul_one]
  · intro x hx y
    have hs : ∀ z, ∑ j', φ j' (z * RamanujanSelberg.finitePlaceEmbedding w x) = ∑ j', φ j' z := by
      intro z
      rw [← hE.1, ← hE.1]
      exact hx z
    have := ArtinGaloisProofs.SpectralFamilyMembership.eig_uniq Sg φ (fun j' z => φ j' (z * RamanujanSelberg.finitePlaceEmbedding w x)) a hE.2.2.1
      (fun j' v hv => satake_rightTranslate_other_place (fun e : v = w => hv (e ▸ hw)) (φ j') (a j' v) x (hE.2.2.1 j' v hv)) hE.2.2.2 hs j
    exact congrFun this y

end ArtinGaloisProofs.SatakeRightTranslation

open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness in
theorem ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalComponents.thetaComponentSmooth_holds : ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalComponents.ThetaComponentSmooth := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalComponents.ThetaComponentSmooth
  intro _ _ _ _ _ _ _ _ _ k _ _ k' L K _ _ hS T gc hB g n O hn
  refine ⟨0, fun κ _ Tw hN S t ht i J φ a hE j w hw => ?_⟩
  exact ArtinGaloisProofs.SatakeRightTranslation.stab_comp hE hw (ArtinGaloisProofs.ThetaSpectralExpansion.stab_open S t ht i w hw) j
