import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.SplitPeriodLinearity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.CuspidalSpan
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.SatakeInSpan
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitMapIntertwiner
open LocalCorrespondence (lf)

section
variable {k : DworkFamily.St.Fld} [NumberField k] {N : ℕ} {u : RamanujanSelberg.Pl k}

def A (σ : LocalCorrespondence.Irr (lf u) N) (a₀ : σ.V) : ((lf u).G N →₀ ℂ) →ₗ[ℂ] σ.V :=
  Finsupp.linearCombination ℂ fun g => σ.π g a₀

def B (u : RamanujanSelberg.Pl k) (ψ : RamanujanSelberg.G k N → ℂ) : ((lf u).G N →₀ ℂ) →ₗ[ℂ] (RamanujanSelberg.G k N → ℂ) :=
  Finsupp.linearCombination ℂ fun (h : (lf u).G N) (x : RamanujanSelberg.G k N) => ψ (x * RamanujanSelberg.finitePlaceEmbedding u h)

theorem A_apply (σ : LocalCorrespondence.Irr (lf u) N) (a₀ : σ.V) (f : (lf u).G N →₀ ℂ) :
    A σ a₀ f = ∑ h ∈ f.support, f h • σ.π h a₀ := by
  simp only [A, Finsupp.linearCombination_apply, Finsupp.sum]

theorem B_apply (ψ : RamanujanSelberg.G k N → ℂ) (f : (lf u).G N →₀ ℂ) (x : RamanujanSelberg.G k N) :
    B u ψ f x = ∑ h ∈ f.support, f h * ψ (x * RamanujanSelberg.finitePlaceEmbedding u h) := by
  simp only [B, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem A_tr (σ : LocalCorrespondence.Irr (lf u) N) (a₀ : σ.V) (g : (lf u).G N) (f : (lf u).G N →₀ ℂ) :
    A σ a₀ (Finsupp.mapDomain (g * ·) f) = σ.π g (A σ a₀ f) := by
  unfold A
  rw [Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, Function.comp_apply, map_mul,
    Module.End.mul_apply]

theorem B_tr (ψ : RamanujanSelberg.G k N → ℂ) (g : (lf u).G N) (f : (lf u).G N →₀ ℂ) (x : RamanujanSelberg.G k N) :
    B u ψ (Finsupp.mapDomain (g * ·) f) x = B u ψ f (x * RamanujanSelberg.finitePlaceEmbedding u g) := by
  unfold B
  rw [Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, map_mul, mul_assoc]

theorem B_span (ψ : RamanujanSelberg.G k N → ℂ) (f : (lf u).G N →₀ ℂ) : ArtinGalois.FieldTowers.InSpan ψ (B u ψ f) := by
  refine ⟨(Finsupp.mapDomain (fun h : (lf u).G N => RamanujanSelberg.finitePlaceEmbedding u h) f).support,
    Finsupp.mapDomain (fun h : (lf u).G N => RamanujanSelberg.finitePlaceEmbedding u h) f, ?_⟩
  have e : B u ψ f = Finsupp.linearCombination ℂ (fun (g' : RamanujanSelberg.G k N) (x : RamanujanSelberg.G k N) => ψ (x * g'))
      (Finsupp.mapDomain (fun h : (lf u).G N => RamanujanSelberg.finitePlaceEmbedding u h) f) := by
    rw [Finsupp.linearCombination_mapDomain]; rfl
  rw [e]
  funext x
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem A_surj (σ : LocalCorrespondence.Irr (lf u) N) (a₀ : σ.V) (h0 : a₀ ≠ 0) : Function.Surjective (A σ a₀) := by
  have hst : ∀ (g : (lf u).G N) ⦃y : σ.V⦄, y ∈ LinearMap.range (A σ a₀) →
      σ.π g y ∈ LinearMap.range (A σ a₀) := by
    rintro g _ ⟨f, rfl⟩
    exact ⟨_, A_tr σ a₀ g f⟩
  have ha : a₀ ∈ LinearMap.range (A σ a₀) :=
    ⟨Finsupp.single 1 1, by simp [A, Finsupp.linearCombination_single]⟩
  rcases σ.irr.eq_bot_or_eq_top ⟨LinearMap.range (A σ a₀), hst⟩ with e | e
  · exfalso
    apply h0
    have e' := congrArg Subrepresentation.toSubmodule e
    change a₀ ∈ (⟨LinearMap.range (A σ a₀), hst⟩ : Subrepresentation σ.π).toSubmodule at ha
    rw [e'] at ha
    exact (Submodule.mem_bot ℂ).1 ha
  · intro y
    have e' := congrArg Subrepresentation.toSubmodule e
    have hy : y ∈ (⟨LinearMap.range (A σ a₀), hst⟩ : Subrepresentation σ.π).toSubmodule := by
      rw [e']; trivial
    exact hy
end

end ArtinGaloisProofs.OrbitMapIntertwiner

open ArtinGaloisProofs.OrbitMapIntertwiner in
theorem ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.translation_kernel_intertwiner_holds : ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.ComponentOfIntertwiner := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.ComponentOfIntertwiner
  intro k _ N u σ a₀ ψ hsph hc H
  have ha0 : a₀ ≠ 0 := by
    rintro rfl
    apply hc.ne
    funext x
    have := H [((1 : ℂ), 1)] (by simp) x
    simpa using this
  have hker : LinearMap.ker (A σ a₀) ≤ LinearMap.ker (B u ψ) := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    have h1 := H (f.support.toList.map fun h => (f h, h)) (by
      rw [List.map_map, Finset.sum_map_toList, ← hf, A_apply]; rfl)
    funext x
    have h2 := h1 x
    rw [List.map_map, Finset.sum_map_toList] at h2
    rw [B_apply]
    exact h2
  have hs := A_surj σ a₀ ha0
  let T : σ.V →ₗ[ℂ] (RamanujanSelberg.G k N → ℂ) :=
    (LinearMap.ker (A σ a₀)).liftQ (B u ψ) hker ∘ₗ ((A σ a₀).quotKerEquivOfSurjective hs).symm.toLinearMap
  have hTA : ∀ f, T (A σ a₀ f) = B u ψ f := fun f => by
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.liftQ_apply]
  refine ⟨hsph, T, ?_, ?_, ?_⟩
  · intro h0
    apply hc.ne
    have e := hTA (Finsupp.single 1 1)
    rw [h0] at e
    funext x
    have := congrFun e x
    simp [B, Finsupp.linearCombination_single] at this
    exact this.symm
  · intro g y x
    obtain ⟨f, rfl⟩ := hs y
    rw [← A_tr, hTA, hTA]
    exact B_tr ψ g f x
  · intro y hy
    obtain ⟨f, rfl⟩ := hs y
    rw [hTA] at hy ⊢
    exact ⟨ArtinGaloisProofs.SatakeLocalReciprocity.cusp_span hc (B_span ψ f) hy, ArtinGaloisProofs.SatakeLocalReciprocity.sat_span (B_span ψ f)⟩
