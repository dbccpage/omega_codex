import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ChangeOfVariable
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.GeometricSideVanishing

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ finitePlaceEmbeddingGL jC cjE cjG plE completionTransportEquiv cpE tau)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

abbrev ee : RamanujanSelberg.G F n ≃ₜ* GA F (Fin n) := RamanujanSelberg.AdelicModelIsomorphism.e

theorem isE_ee : RamanujanSelberg.IsAdelicModelComparison (ee : RamanujanSelberg.G F n ≃ₜ* GA F (Fin n)) := RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv

def cjT (σ : F ≃+* F) : RamanujanSelberg.G F n ≃ₜ* RamanujanSelberg.G F n := (ee.trans (cjE σ)).trans ee.symm

theorem ee_cjT_eq_cjG_ee (σ : F ≃+* F) (g : RamanujanSelberg.G F n) : ee (cjT σ g) = cjG σ (ee g) := ee.apply_symm_apply _

theorem continuousBounded_cjT (σ : F ≃+* F) {ψ : GA F (Fin n) → ℂ} (h : RamanujanSelberg.Cb ψ) : RamanujanSelberg.Cb fun g => ψ (cjG σ g) := by
  refine ⟨h.cont.comp (AutomorphicRepresentationsGL.continuous_adelicTransport σ), fun γ g => ?_, fun z => ?_, ?_, ?_, fun e => h.ne (funext fun g => ?_)⟩
  · rw [AutomorphicRepresentationsGL.adelicTransport_mul, AutomorphicRepresentationsGL.adelicTransport_rational]
    exact h.inv _ _
  · obtain ⟨c, hc⟩ := h.cen (AutomorphicRepresentationsGL.cjI σ z)
    exact ⟨c, fun g => by rw [AutomorphicRepresentationsGL.adelicTransport_mul, AutomorphicRepresentationsGL.adelicTransport_adelicScalar]; exact hc _⟩
  · obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun g => hC _⟩
  · have h1 : ∀ g : GA F (Fin n), g ∈ AutomorphicRepresentationsGL.G1 F (Fin n) ↔ cjE σ g ∈ AutomorphicRepresentationsGL.G1 F (Fin n) := fun g => by
      show _ ↔ cjG σ g ∈ _
      rw [AutomorphicRepresentationsGL.mem_normOneSubgroup, AutomorphicRepresentationsGL.mem_normOneSubgroup, AutomorphicRepresentationsGL.adelicDet_adelicTransport, AutomorphicRepresentationsGL.idelicNorm_ideleTransport]
    refine AutomorphicRepresentationsGL.cuspidal_iso (AutomorphicRepresentationsGL.restrictContinuousMulEquiv (cjE σ) h1) (fun x => ?_) (fun U hU => ?_) h.cusp
    · show x.1 ∈ (rationalToAdelicGL₄ F (Fin n)).range ↔ cjG σ x.1 ∈ (rationalToAdelicGL₄ F (Fin n)).range
      constructor
      · rintro ⟨γ, e⟩; exact ⟨_, (AutomorphicRepresentationsGL.adelicTransport_rational σ γ).symm.trans (congrArg _ e)⟩
      · rintro ⟨γ, e⟩
        exact ⟨_, (AutomorphicRepresentationsGL.adelicTransport_rational σ.symm γ).symm.trans ((congrArg _ e).trans (AutomorphicRepresentationsGL.adelicTransport_symm_apply σ x.1))⟩
    · obtain ⟨c, hc, rfl⟩ := hU
      exact ⟨_, ⟨c, hc, rfl⟩, fun u => ⟨AutomorphicRepresentationsGL.adelicTransport_mem_unipotentRadical σ (g := u.1), fun hu => by
        have := AutomorphicRepresentationsGL.adelicTransport_mem_unipotentRadical σ.symm (g := cjG σ u.1) hu
        rw [AutomorphicRepresentationsGL.adelicTransport_symm_apply] at this
        exact this⟩⟩
  · have := congrFun e (cjG σ.symm g)
    simpa [show cjG σ (cjG σ.symm g) = g from AutomorphicRepresentationsGL.adelicTransport_symm_apply σ.symm g] using this

theorem isCuspForm_comp_conjGL (σ : F ≃+* F) {ψ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm ψ) : RamanujanSelberg.IsCuspForm fun g => ψ (cjT σ g) := by
  have h1 : RamanujanSelberg.Cb (ψ ∘ ee.symm) := RamanujanSelberg.isoC RamanujanSelberg.isoB F n ee (ψ ∘ ee.symm) isE_ee (by
    simpa [Function.comp_def] using h)
  have := RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom F n ee _ isE_ee (continuousBounded_cjT σ h1)
  simpa [Function.comp_def, ← ee_cjT_eq_cjG_ee] using this

theorem conjGL_localEmbedding (σ : F ≃+* F) (u : RamanujanSelberg.Pl F) (g : GL (Fin n) ((plE σ u).adicCompletion F)) :
    cjT σ (RamanujanSelberg.finitePlaceEmbedding (plE σ u) g) = RamanujanSelberg.finitePlaceEmbedding u (GeneralLinearGroup.map (completionTransportEquiv σ u).toRingHom g) := by
  apply ee.injective
  have h2 := (RamanujanSelberg.isoB F n ee isE_ee).2.1
  rw [ee_cjT_eq_cjG_ee, h2, h2]
  exact NonSolubleDescent.LocalEmbeddingCasts.conjEquiv_localEmbedding σ u g

theorem conjGL_complexEmbedding (σ : F ≃+* F) (u : AutomorphicRepresentationsGL.CP F) (y : GL (Fin n) ℂ) :
    cjG σ (jC (cpE σ u) y) = jC u (GeneralLinearGroup.map (tau σ u) y) := by
  refine Prod.ext (Prod.ext rfl (funext fun w => ?_)) (map_one _)
  show GeneralLinearGroup.map (tau σ w) (Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) (cpE σ u) y (cpE σ w)) =
    Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) u (GeneralLinearGroup.map (tau σ u) y) w
  by_cases h : w = u
  · subst h
    simp
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne fun e => h ((cpE σ).injective e), map_one]

theorem conjGL_infiniteEmbedding (σ : F ≃+* F) (u : AutomorphicRepresentationsGL.CP F) (y : GL (Fin n) ℂ) :
    cjT σ (RamanujanSelberg.infinitePlaceEmbedding (cpE σ u).1 (InfinitePlace.Completion.ringEquivComplexOfIsComplex (cpE σ u).2) y) =
      RamanujanSelberg.infinitePlaceEmbedding u.1 (InfinitePlace.Completion.ringEquivComplexOfIsComplex u.2) (GeneralLinearGroup.map (tau σ u) y) := by
  apply ee.injective
  have h4 := (RamanujanSelberg.isoB F n ee isE_ee).2.2.2.1
  rw [ee_cjT_eq_cjG_ee, h4, h4]
  exact conjGL_complexEmbedding σ u y

end ArtinGaloisProofs.F8B_tw
