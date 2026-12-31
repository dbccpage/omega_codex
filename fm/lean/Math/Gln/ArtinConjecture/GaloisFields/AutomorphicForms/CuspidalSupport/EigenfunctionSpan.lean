import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalSupport.VanishingAssembly
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EquivariantMapDerivatives
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.ConvolutionEigenfunction
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part07
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenfunctionModule
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
open LocalCorrespondence (lf)

section
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def rtL (g : RamanujanSelberg.G k r) : (RamanujanSelberg.G k r → ℂ) →ₗ[ℂ] (RamanujanSelberg.G k r → ℂ) := LinearMap.funLeft ℂ ℂ (· * g)

end
section
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {r : ℕ}
theorem span_eig (Z : Fix k r) (hr : 0 < r) {Sg : Finset (RamanujanSelberg.Pl k)} {x : Dat k} {f : RamanujanSelberg.G k r → ℂ}
    {e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r} {t : RamanujanSelberg.Pl k → Fin r → ℂ} {V : Submodule ℂ (RamanujanSelberg.G k r → ℂ)}
    (hE : IsHeckeEigenfunctionAt Sg x f) (hD : MinimalModuleData Z Sg x f e t V) :
    V ≤ Submodule.span ℂ {ψ | ∃ φ ∈ V, IsHeckeEigenfunctionAt Sg x φ ∧ ∃ g : RamanujanSelberg.G k r, ψ = fun a => φ (a * g)} := by
  obtain ⟨ht, hx, hfV, hMU, hcl, hmin⟩ := hD
  set E := {ψ | ∃ φ ∈ V, IsHeckeEigenfunctionAt Sg x φ ∧ ∃ g : RamanujanSelberg.G k r, ψ = fun a => φ (a * g)} with hEdef
  have hmem : ∀ φ ∈ V, IsHeckeEigenfunctionAt Sg x φ → φ ∈ Submodule.span ℂ E := fun φ hφ hX =>
    Submodule.subset_span ⟨φ, hφ, hX, 1, by funext a; simp⟩
  have hW : V ⊓ Submodule.span ℂ E = V := by
    refine hmin _ inf_le_left ⟨hfV, hmem f hfV hE⟩ ?_
    rintro φ ⟨hφV, hφS⟩
    refine ⟨fun g => ⟨rightTranslate_mem_of_module e V hMU φ hφV g, ?_⟩, fun l => ⟨(hcl φ hφV).2.1 l, ?_⟩,
      fun β hβ hX => ⟨(hcl φ hφV).2.2 β hβ hX, ?_⟩⟩
    · have hle : Submodule.span ℂ E ≤ (Submodule.span ℂ E).comap (rtL g) := by
        rw [Submodule.span_le]
        rintro ψ ⟨φ', hφ', hX', h, rfl⟩
        exact Submodule.subset_span ⟨φ', hφ', hX', g * h, by
          funext a; simp [rtL, LinearMap.funLeft_apply, mul_assoc]⟩
      exact hle hφS
    · have key : ∀ p (hp : p ∈ Submodule.span ℂ E), IsSmoothAtInfinity₃ p ∧ der l p ∈ Submodule.span ℂ E := by
        intro p hp
        induction hp using Submodule.span_induction with
        | mem ψ hψ =>
          obtain ⟨φ', hφ', hX', g, rfl⟩ := hψ
          refine ⟨((hcl _ (rightTranslate_mem_of_module e V hMU φ' hφ' g)).1).1, ?_⟩
          obtain ⟨b, c, -, hder, hEb⟩ := ArtinGaloisProofs.EigenfunctionModule₂.moDerTr k r Z hr g
          rw [hder φ' l]
          have hbV : (fun a' => φ' (a' * b)) ∈ V := rightTranslate_mem_of_module e V hMU φ' hφ' b
          have hbX : IsHeckeEigenfunctionAt Sg x (fun a' => φ' (a' * b)) := hEb Sg x φ' hX'
          refine Submodule.subset_span ⟨der l (fun a' => φ' (a' * b)), (hcl _ hbV).2.1 l,
            ArtinGaloisProofs.EigenfunctionModule₂.moEigDer k r Z hr Sg x _ l (hcl _ hbV).1 hbX, c, rfl⟩
        | zero => exact ⟨ArtinGaloisProofs.EigenfunctionModule₂.smooth_zero₂, by rw [ArtinGaloisProofs.EigenfunctionModule₂.der_zero]; exact zero_mem _⟩
        | add p q _ _ hp hq =>
          exact ⟨ArtinGaloisProofs.EigenfunctionModule₂.smooth_add₃ _ _ hp.1 hq.1, by
            rw [ArtinGaloisProofs.EigenfunctionModule₂.der_add _ _ hp.1 hq.1]; exact add_mem hp.2 hq.2⟩
        | smul c p _ hp =>
          exact ⟨ArtinGaloisProofs.EigenfunctionModule₂.smooth_smul₂ c _ hp.1, by
            rw [ArtinGaloisProofs.EigenfunctionModule₂.der_smul c _ hp.1]; exact Submodule.smul_mem _ c hp.2⟩
      exact (key φ hφS).2
    · exact hmem _ ((hcl φ hφV).2.2 β hβ hX)
        (ArtinGaloisProofs.EigenfunctionModule₂.moEigR k r Z hr Sg x φ β (hcl φ hφV).1 hX hβ)
  rw [← hW]; exact inf_le_right
end
section
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def psi (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) {l : UnitaryConverseTheorem.Lev r} (B : SymplecticTransfer.URep (UnitaryConverseTheorem.L1 k l))
    (H : (UnitaryConverseTheorem.GLAdeles k r → ℂ) →ₗ[ℂ] (UnitaryConverseTheorem.GLAdeles k r → B.E)) (u : B.E) : (RamanujanSelberg.G k r → ℂ) →ₗ[ℂ] (RamanujanSelberg.G k r → ℂ) where
  toFun φ := fun g => inner ℂ u (H (LinearMap.funLeft ℂ ℂ e.symm φ) (e g))
  map_add' φ ψ := by funext g; simp
  map_smul' c φ := by funext g; simp

theorem funLeft_R (Z : Fix k r) (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (γ θ : RamanujanSelberg.G k r → ℂ) (hγ : Continuous γ)
    (hθc : Continuous θ) : LinearMap.funLeft ℂ ℂ e.symm (Z.R γ θ) =
      fun g => ∫ h, (γ ∘ e.symm) h * (LinearMap.funLeft ℂ ℂ e.symm θ) (g * h) ∂(Z.μ.map e) := by
  have := Z.h
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have : BorelSpace (UnitaryConverseTheorem.GLAdeles k r) := ⟨rfl⟩
  funext g
  refine Eq.trans ?_ (integral_map (μ := Z.μ) (φ := (e : RamanujanSelberg.G k r → UnitaryConverseTheorem.GLAdeles k r))
    e.continuous.measurable.aemeasurable ?_).symm
  · simp [LinearMap.funLeft_apply, Fix.R, map_mul]
  · exact ((hγ.comp e.symm.continuous).mul
      ((hθc.comp e.symm.continuous).comp (continuous_const.mul continuous_id))).aestronglyMeasurable

theorem psi_R (Z : Fix k r) (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) {l : UnitaryConverseTheorem.Lev r}
    (B : SymplecticTransfer.URep (UnitaryConverseTheorem.L1 k l)) (H : (UnitaryConverseTheorem.GLAdeles k r → ℂ) →ₗ[ℂ] (UnitaryConverseTheorem.GLAdeles k r → B.E))
    (hHV : IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ e.symm)) B H) (u : B.E) (θ γ : RamanujanSelberg.G k r → ℂ) (hθ : θ ∈ V)
    (hθc : Continuous θ) (hγ : Continuous γ) (hγs : HasCompactSupport γ) (hmem : Z.R γ θ ∈ V) :
    psi e B H u (Z.R γ θ) = Z.R γ (psi e B H u θ) := by
  have := Z.h
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have : BorelSpace (UnitaryConverseTheorem.GLAdeles k r) := ⟨rfl⟩
  have hμ : (Z.μ.map e).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map Z.μ e
  have heq := funLeft_R Z e γ θ hγ hθc
  have key := (hHV.2 _ (Submodule.mem_map_of_mem hθ)).2.2.2 (Z.μ.map e) (γ ∘ e.symm) hμ
    (hγ.comp e.symm.continuous) (hγs.comp_homeomorph e.symm.toHomeomorph)
    (heq ▸ Submodule.mem_map_of_mem hmem)
  have hHc : Continuous (H (LinearMap.funLeft ℂ ℂ e.symm θ)) := (hHV.2 _ (Submodule.mem_map_of_mem hθ)).1
  funext g
  simp only [psi, LinearMap.coe_mk, AddHom.coe_mk]
  rw [heq, key]
  have hint : Integrable (fun h => (γ ∘ e.symm) h • H (LinearMap.funLeft ℂ ℂ e.symm θ) (e g * h)) (Z.μ.map e) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hγ.comp e.symm.continuous).smul (hHc.comp (continuous_const.mul continuous_id))
    · exact (hγs.comp_homeomorph e.symm.toHomeomorph).smul_right
  rw [← integral_inner hint u]
  unfold Fix.R
  rw [integral_map (μ := Z.μ) (φ := (e : RamanujanSelberg.G k r → UnitaryConverseTheorem.GLAdeles k r)) e.continuous.measurable.aemeasurable]
  · congr 1
    funext h
    simp [inner_smul_right, map_mul]
  · exact (continuous_const.inner ((hγ.comp e.symm.continuous).smul
      (hHc.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
end
end ArtinGaloisProofs.EigenfunctionModule

namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
theorem killsDerivative_of_commutes (hH : ArtinGalois.AutomorphicHeckeAnalysis.Hd.EquivariantMapCommutesDerivatives) : KillsDerivativeOfKills := by
  intro hIn k _ _ r Z hr Sg x f e t V l B H he hG hE hf hD hHV φ hφ h0 a
  have hspan := ArtinGaloisProofs.EigenfunctionModule.span_eig Z hr hE hD
  obtain ⟨ht, hx, hfV, hMU, hcl, hmin⟩ := hD
  have hHD := hH k r Z hr Sg x V B.E (ArtinGaloisProofs.EigenfunctionModule.psi e B H)
    (fun φ hφ => ⟨(hcl φ hφ).1, fun g => ArtinGaloisProofs.EigenfunctionModule.rightTranslate_mem_of_module e V hMU φ hφ g, (hcl φ hφ).2.1, (hcl φ hφ).2.2⟩) hspan
    (fun φ hφ u => continuous_const.inner (((hHV.2 _ (Submodule.mem_map_of_mem hφ)).1).comp e.continuous))
    (fun φ hφ u g => by
      funext a
      simp only [ArtinGaloisProofs.EigenfunctionModule.psi, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ArtinGaloisProofs.EigenfunctionModule.funLeft_rightTranslate, (hHV.2 _ (Submodule.mem_map_of_mem hφ)).2.2.1]
      simp [SymplecticTransfer.rt, map_mul])
    (fun φ hφ u β hβ hRV => ArtinGaloisProofs.EigenfunctionModule.psi_R Z e V B H hHV u φ β hφ (((hcl φ hφ).1.1 []).1)
      ((hβ.1 []).1) hβ.2.2.1 hRV)
  have hz : ∀ u, ArtinGaloisProofs.EigenfunctionModule.psi e B H u φ = 0 := fun u => by
    funext g; simp [ArtinGaloisProofs.EigenfunctionModule.psi, h0]
  have hall : ∀ u g, inner ℂ u (H (LinearMap.funLeft ℂ ℂ e.symm (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X φ)) (e g)) = 0 := by
    intro u g
    have h1 := congrFun (hHD φ hφ u [a]) g
    rw [hz u, ArtinGaloisProofs.EigenfunctionModule₂.der_zero] at h1
    simp only [ArtinGaloisProofs.EigenfunctionModule.psi, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
    exact h1
  funext g'
  have h2 := hall (H (LinearMap.funLeft ℂ ℂ e.symm (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X φ)) g') (e.symm g')
  simp only [ContinuousMulEquiv.apply_symm_apply] at h2
  simpa using inner_self_eq_zero.1 h2
theorem cuspidalSupport_of_localAverageVanishing (hV : LocalAverageVanishing) : ArtinGalois.ConditionalImplications.SecondClauseOfDerivativeCommutation := by
  unfold ArtinGalois.ConditionalImplications.SecondClauseOfDerivativeCommutation
  intro hH
  exact CAF2_of_localAverageVanishing_of_killsDerivative hV (killsDerivative_of_commutes hH)
end ArtinGalois.AutomorphicHeckeAnalysis
