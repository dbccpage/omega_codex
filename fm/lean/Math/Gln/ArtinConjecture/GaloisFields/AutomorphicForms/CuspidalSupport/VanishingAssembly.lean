import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.LocalIsomorphismDefs
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
def LocalAverageVanishing : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → Tree → SatakeG →
  AllL fun _ _ rec => ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x S (f : RamanujanSelberg.G k r → ℂ)
    (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (t : RamanujanSelberg.Pl k → Fin r → ℂ) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ))
    (l : UnitaryConverseTheorem.Lev r) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp k (Fin (l.m i))) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    (H H' : (UnitaryConverseTheorem.GLAdeles k r → ℂ) →ₗ[ℂ] (UnitaryConverseTheorem.GLAdeles k r → R.B.E)) (sz : Fin l.β.r → ℂ)
    (v : RamanujanSelberg.Pl k) (U : Subgroup ((lf v).G r)) (σ σ' : LocalCorrespondence.Irr (lf v) r) (s : Finset ((lf v).G r)) (c : (lf v).G r → ℂ),
    RamanujanSelberg.IsAdelicModelComparison e → IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → MinimalModuleData Z Sg x f e t V →
    IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ e.symm)) R.B H → IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ e.symm)) R.B H' →
    (∀ φ ∈ V.map (LinearMap.funLeft ℂ ℂ e.symm), ∀ y g,
      H' φ (UnitaryConverseTheorem.B.SplitCentreHom k l (.ofAdd y) * g) = exp (∑ i, sz i * y i) • H' φ g) →
    IsDatumOfIsobaricSum Sg r S x → v ∈ Sg → IsobaricHasFiniteParameter rec v S (rec _ r σ) → σ.IsDual σ' →
    IsOpen (U : Set ((lf v).G r)) → IsCompact (U : Set ((lf v).G r)) →
    (∀ y : σ'.V, (∀ u ∈ U, σ'.π u y = y) → ∑ g ∈ s, c g • σ'.π g y = 0) →
    ∀ φ ∈ V, (∀ u ∈ U, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v u) = φ g) →
      H' (LinearMap.funLeft ℂ ℂ e.symm (fun g => ∑ y ∈ s, c y * φ (g * RamanujanSelberg.finitePlaceEmbedding v y))) = 0
def ModuleMinimality : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → Tree → SatakeG → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x
    (f : RamanujanSelberg.G k r → ℂ) (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (t : RamanujanSelberg.Pl k → Fin r → ℂ) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ))
    (l : UnitaryConverseTheorem.Lev r) (B : SymplecticTransfer.URep (UnitaryConverseTheorem.L1 k l)) (H : (UnitaryConverseTheorem.GLAdeles k r → ℂ) →ₗ[ℂ] (UnitaryConverseTheorem.GLAdeles k r → B.E)) (ψ β : RamanujanSelberg.G k r → ℂ) (τ : ℂ),
    RamanujanSelberg.IsAdelicModelComparison e → IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → MinimalModuleData Z Sg x f e t V →
    IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ e.symm)) B H → ψ ∈ V → H (LinearMap.funLeft ℂ ℂ e.symm ψ) = 0 →
    IsAdelicTestFunction₂ Sg β → Z.R β ψ = τ • f → τ = 0
end ArtinGalois.AutomorphicHeckeAnalysis

namespace ArtinGaloisProofs.EigenfunctionModule
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
open LocalCorrespondence (lf)
theorem rinv {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : Fix k r) (v : RamanujanSelberg.Pl k) (U : Subgroup ((lf v).G r))
    (β' f : RamanujanSelberg.G k r → ℂ) (hβ : ∀ u ∈ U, ∀ g, β' (RamanujanSelberg.finitePlaceEmbedding v u * g) = β' g) :
    ∀ u ∈ U, ∀ g, Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v u) = Z.R β' f g := by
  intro u hu g
  have := Z.h
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  unfold Fix.R
  have key := MeasureTheory.integral_mul_left_eq_self (μ := Z.μ)
    (fun h => β' ((RamanujanSelberg.finitePlaceEmbedding v u)⁻¹ * h) * f (g * h)) (RamanujanSelberg.finitePlaceEmbedding v u)
  simp only [← mul_assoc, inv_mul_cancel, one_mul] at key
  rw [key]
  congr 1
  funext h
  rw [← map_inv, hβ _ (U.inv_mem hu)]
end ArtinGaloisProofs.EigenfunctionModule
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
theorem CAF2_of_localAverageVanishing_of_moduleMinimality (hV : LocalAverageVanishing) (hM : ModuleMinimality) : ArtinGalois.BaseChangeLemmaOfInputs.AutomorphicFormReductionTwo := by
  intro hIn hFO hSubgroupTreeOfCharts hSat hMod hAFa hAFb
  unfold EigenfunctionFinitePlaceAlt
  intro a ε rec hL k _ _ r Z hr Sg x S f β v U σ σ' s c τ hG hE hf hX hv hSP hD hTβ hUo hUc hc β' hTβ' hβ'U heq
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k r
  obtain ⟨t, V, ht, hx, hfV, hMU, hcl, hmin⟩ := hMod k r Z hr Sg x f e he hG hE hf
  have hD' : MinimalModuleData Z Sg x f e t V := ⟨ht, hx, hfV, hMU, hcl, hmin⟩
  obtain ⟨l, ρ, R, H, hHV, -⟩ := hAFa k r Sg t _ hr hMU
  obtain ⟨sz, H', hHV', hexp⟩ := hAFb k r Sg t _ l ρ R H hr ht hMU hHV
  have hφV : Z.R β' f ∈ V := (hcl f hfV).2.2 β' hTβ' hE
  have hφU := ArtinGaloisProofs.EigenfunctionModule.rinv Z v U β' f hβ'U
  have hrt : ∀ y, (fun g => Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y)) ∈ V := by
    intro y
    obtain ⟨χ, hχ, hχeq⟩ := (hMU.2.1 _ (Submodule.mem_map_of_mem hφV)).2.2 (e (RamanujanSelberg.finitePlaceEmbedding v y))
    have : χ = fun g => Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y) := by
      funext g
      have h2 := congrFun hχeq (e g)
      simpa [LinearMap.funLeft_apply, SymplecticTransfer.rt, ← map_mul] using h2
    rwa [← this]
  have hψV : (fun g => ∑ y ∈ s, c y * Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y)) ∈ V := by
    have : (fun g => ∑ y ∈ s, c y * Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y)) =
        ∑ y ∈ s, c y • (fun g => Z.R β' f (g * RamanujanSelberg.finitePlaceEmbedding v y)) := by
      funext g; simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hrt y)
  have h0 := hV hIn hFO hSubgroupTreeOfCharts hSat a ε rec hL k r Z hr Sg x S f e t V l ρ R H H' sz v U σ σ' s c he hG hE hf hD'
    hHV hHV' hexp hX hv hSP hD hUo hUc hc _ hφV hφU
  exact hM hIn hSubgroupTreeOfCharts hSat k r Z hr Sg x f e t V l R.B H' _ β τ he hG hE hf hD' hHV' hψV h0 hTβ heq
end ArtinGalois.AutomorphicHeckeAnalysis

namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def KillsDerivativeOfKills : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) x
    (f : RamanujanSelberg.G k r → ℂ) (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (t : RamanujanSelberg.Pl k → Fin r → ℂ) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ))
    (l : UnitaryConverseTheorem.Lev r) (B : SymplecticTransfer.URep (UnitaryConverseTheorem.L1 k l)) (H : (UnitaryConverseTheorem.GLAdeles k r → ℂ) →ₗ[ℂ] (UnitaryConverseTheorem.GLAdeles k r → B.E)),
    RamanujanSelberg.IsAdelicModelComparison e → IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 → MinimalModuleData Z Sg x f e t V → IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ e.symm)) B H →
    ∀ φ ∈ V, H (LinearMap.funLeft ℂ ℂ e.symm φ) = 0 → ∀ a : LieAlgebraBasisIndex k r,
      H (LinearMap.funLeft ℂ ℂ e.symm (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X φ)) = 0
end ArtinGalois.AutomorphicHeckeAnalysis
namespace ArtinGaloisProofs.EigenfunctionModule
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
section
variable {k : Type} [Field k] [NumberField k] {r : ℕ}
theorem der_cons [IsTotallyComplex k] (a : LieAlgebraBasisIndex k r) (l : List (LieAlgebraBasisIndex k r)) (φ : RamanujanSelberg.G k r → ℂ) :
    der (a :: l) φ = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l φ) := rfl
theorem funLeft_rightTranslate (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (φ : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    LinearMap.funLeft ℂ ℂ e.symm (fun a => φ (a * g)) = SymplecticTransfer.rt (e g) (LinearMap.funLeft ℂ ℂ e.symm φ) := by
  funext a; simp [LinearMap.funLeft_apply, SymplecticTransfer.rt, map_mul]
theorem rightTranslate_mem_of_module {Sg : Finset (RamanujanSelberg.Pl k)} {t : RamanujanSelberg.Pl k → Fin r → ℂ} (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r)
    (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) (hMU : IsModerateGrowthHeckeModule Sg t (V.map (LinearMap.funLeft ℂ ℂ e.symm)))
    (φ : RamanujanSelberg.G k r → ℂ) (hφ : φ ∈ V) (g : RamanujanSelberg.G k r) : (fun a => φ (a * g)) ∈ V := by
  obtain ⟨χ, hχ, hχeq⟩ := (hMU.2.1 _ (Submodule.mem_map_of_mem hφ)).2.2 (e g)
  have : χ = fun a => φ (a * g) := by
    funext a
    have h2 := congrFun hχeq (e a)
    simpa [LinearMap.funLeft_apply, SymplecticTransfer.rt, ← map_mul] using h2
  rwa [← this]
theorem hv_zero (Z : Fix k r) (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (V : Submodule ℂ (RamanujanSelberg.G k r → ℂ)) {l : UnitaryConverseTheorem.Lev r}
    (B : SymplecticTransfer.URep (UnitaryConverseTheorem.L1 k l)) (H : (UnitaryConverseTheorem.GLAdeles k r → ℂ) →ₗ[ℂ] (UnitaryConverseTheorem.GLAdeles k r → B.E))
    (hHV : IsEquivariantMapToSections (V.map (LinearMap.funLeft ℂ ℂ e.symm)) B H) (θ γ : RamanujanSelberg.G k r → ℂ) (hθ : θ ∈ V) (hθc : Continuous θ)
    (h0 : H (LinearMap.funLeft ℂ ℂ e.symm θ) = 0) (hγ : Continuous γ) (hγs : HasCompactSupport γ)
    (hmem : Z.R γ θ ∈ V) : H (LinearMap.funLeft ℂ ℂ e.symm (Z.R γ θ)) = 0 := by
  have := Z.h
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have : BorelSpace (UnitaryConverseTheorem.GLAdeles k r) := ⟨rfl⟩
  have hμ : (Z.μ.map e).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map Z.μ e
  have heq : LinearMap.funLeft ℂ ℂ e.symm (Z.R γ θ) =
      fun g => ∫ h, (γ ∘ e.symm) h * (LinearMap.funLeft ℂ ℂ e.symm θ) (g * h) ∂(Z.μ.map e) := by
    funext g
    refine Eq.trans ?_ (integral_map (μ := Z.μ) (φ := (e : RamanujanSelberg.G k r → UnitaryConverseTheorem.GLAdeles k r))
      e.continuous.measurable.aemeasurable ?_).symm
    · simp [LinearMap.funLeft_apply, Fix.R, map_mul]
    · exact ((hγ.comp e.symm.continuous).mul
        ((hθc.comp e.symm.continuous).comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have key := (hHV.2 _ (Submodule.mem_map_of_mem hθ)).2.2.2 (Z.μ.map e) (γ ∘ e.symm) hμ
    (hγ.comp e.symm.continuous) (hγs.comp_homeomorph e.symm.toHomeomorph)
    (heq ▸ Submodule.mem_map_of_mem hmem)
  rw [heq, key, h0]
  funext g; simp
end
end ArtinGaloisProofs.EigenfunctionModule
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
theorem moduleMinimality_of_killsDerivative (hD : KillsDerivativeOfKills) : ModuleMinimality := by
  intro hIn hSubgroupTreeOfCharts hSat k _ _ r Z hr Sg x f e t V l B H ψ β τ he hG hE hf hDat hHV hψV hψ0 hTβ heq
  by_contra hτ
  obtain ⟨ht, hx, hfV, hMU, hcl, hmin⟩ := hDat
  have hDat : MinimalModuleData Z Sg x f e t V := ⟨ht, hx, hfV, hMU, hcl, hmin⟩
  have hVc : ∀ φ ∈ V, Continuous φ := fun φ hφ => ((hcl φ hφ).1.1 []).1
  have hTc : ∀ β : RamanujanSelberg.G k r → ℂ, IsAdelicTestFunction₂ Sg β → Continuous β := fun β h => (h.1 []).1
  let V' : Submodule ℂ (RamanujanSelberg.G k r → ℂ) := V ⊓ LinearMap.ker (H.comp (LinearMap.funLeft ℂ ℂ e.symm))
  have hmem' : ∀ φ, φ ∈ V' ↔ φ ∈ V ∧ H (LinearMap.funLeft ℂ ℂ e.symm φ) = 0 := fun φ => by
    simp [V', Submodule.mem_inf]
  have hβψ : Z.R β ψ ∈ V := heq ▸ V.smul_mem τ hfV
  have hR0 := ArtinGaloisProofs.EigenfunctionModule.hv_zero Z e V B H hHV ψ β hψV (hVc ψ hψV) hψ0 (hTc β hTβ) hTβ.2.2.1 hβψ
  have hfV' : f ∈ V' := by
    refine (hmem' f).2 ⟨hfV, ?_⟩
    have hf' : f = τ⁻¹ • Z.R β ψ := by rw [heq, inv_smul_smul₀ hτ]
    rw [hf', map_smul, map_smul, hR0, smul_zero]
  have hcl' : ∀ φ ∈ V', (∀ g, (fun a => φ (a * g)) ∈ V') ∧ (∀ ll, der ll φ ∈ V') ∧
      ∀ β, IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x φ → Z.R β φ ∈ V' := by
    intro φ hφ
    obtain ⟨hφV, hφ0⟩ := (hmem' φ).1 hφ
    refine ⟨fun g => (hmem' _).2 ⟨ArtinGaloisProofs.EigenfunctionModule.rightTranslate_mem_of_module e V hMU φ hφV g, ?_⟩,
      fun ll => (hmem' _).2 ⟨(hcl φ hφV).2.1 ll, ?_⟩,
      fun β' hβ' hEφ => (hmem' _).2 ⟨(hcl φ hφV).2.2 β' hβ' hEφ, ?_⟩⟩
    · rw [ArtinGaloisProofs.EigenfunctionModule.funLeft_rightTranslate, (hHV.2 _ (Submodule.mem_map_of_mem hφV)).2.2.1, hφ0]
      funext a; simp [SymplecticTransfer.rt]
    · induction ll with
      | nil => exact hφ0
      | cons a ll ih =>
        rw [ArtinGaloisProofs.EigenfunctionModule.der_cons]
        exact hD hIn k r Z hr Sg x f e t V l B H he hG hE hf hDat hHV _ ((hcl φ hφV).2.1 ll) ih a
    · exact ArtinGaloisProofs.EigenfunctionModule.hv_zero Z e V B H hHV φ β' hφV (hVc φ hφV) hφ0 (hTc β' hβ') hβ'.2.2.1
        ((hcl φ hφV).2.2 β' hβ' hEφ)
  have hV'V := hmin V' inf_le_left hfV' hcl'
  obtain ⟨φA, hφA, hne⟩ := hHV.1
  obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.1 hφA
  have h' : φ ∈ V' := hV'V ▸ hφ
  exact hne ((hmem' φ).1 h').2
end ArtinGalois.AutomorphicHeckeAnalysis

namespace ArtinGalois.AutomorphicHeckeAnalysis
theorem CAF2_of_localAverageVanishing_of_killsDerivative (hV : LocalAverageVanishing) (hD : KillsDerivativeOfKills) : ArtinGalois.BaseChangeLemmaOfInputs.AutomorphicFormReductionTwo := CAF2_of_localAverageVanishing_of_moduleMinimality hV (moduleMinimality_of_killsDerivative hD)
end ArtinGalois.AutomorphicHeckeAnalysis
