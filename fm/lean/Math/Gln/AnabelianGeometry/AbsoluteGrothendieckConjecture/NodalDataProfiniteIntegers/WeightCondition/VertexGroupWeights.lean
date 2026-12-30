import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.StabiliserStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Weights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.CyclotomicCharacter

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)}

def isFreeProPExtensionWithWeights {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] (pr : B →* Γ) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous pr ∧ Function.Surjective pr ∧ ProP p pr.ker ∧
    IsFreeProP p (⊤ : Subgroup pr.ker) ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p pr

theorem hom_mem_span_weight_zero_one_vertexGroup {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B]
    [TotallyDisconnectedSpace B] (pr : B →* Γ)
    (hB : isFreeProPExtensionWithWeights pr) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut pr.ker) (s : InertiaOfOpenSubgroup p Γ →* B) (hsc : Continuous s)
    (hs : ∀ σ, ((pr (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    (hρ : ∀ σ (f : pr.ker), ((ρ σ f : pr.ker) : B) = s σ * f * (s σ)⁻¹)
    {E : Type} [Group E] [TopologicalSpace E] [T2Space E] (F : Subgroup E) (K : B →* E) (κ : pr.ker →* F)
    (hκ : Continuous κ) (hi : Function.Injective κ) (hK : ∀ d : pr.ker, K d = κ d) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      ∀ φ : κ.range.subgroupOf V → ℂ_[p], isContinuousHomToCp p _ φ → φ ∈ Submodule.span ℂ_[p]
        {ψ : κ.range.subgroupOf V → ℂ_[p] | isContinuousHomToCp p _ ψ ∧ ∃ w : ℤ, (w = 0 ∨ w = 1) ∧ ∀ σ : InertiaOfOpenSubgroup p Γ,
          (σ : padicInertiaSubgroup p) ∈ H → ∀ d d' : κ.range.subgroupOf V,
          (((d' : V) : F) : E) = K (s σ) * ((d : V) : F) * (K (s σ))⁻¹ →
          ψ d' = chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ψ d} := by
  obtain ⟨hΓ, hπ, -, hP, hM, hW⟩ := hB
  have : CompactSpace pr.ker := InertiaExtension.compactSpace_ker_galois_extension p pr hπ
  let U := V.comap κ
  have hU : IsOpen (U : Set pr.ker) := hV.preimage hκ
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  obtain ⟨H, hHo, -, -, hsp⟩ := CrossedProductExtension.InertiaSection.exists_open_span_weightZeroOneEigenHoms p pr hΓ hπ hP hM ρ ⟨s, hsc, hs, hρ⟩ hW U hU
  let θ0 : U →* κ.range.subgroupOf V :=
    ((κ.comp U.subtype).codRestrict V fun u => u.2).codRestrict _ fun u => ⟨u, rfl⟩
  have hb : Function.Bijective θ0 := by
    refine ⟨fun a b h => Subtype.ext (hi (congrArg (fun c : κ.range.subgroupOf V => ((c : V) : F)) h)), ?_⟩
    rintro ⟨⟨c, hv⟩, d, hd⟩
    have hd' : κ d = c := hd
    exact ⟨⟨d, show κ d ∈ V from hd' ▸ hv⟩, Subtype.ext (Subtype.ext hd')⟩
  let θ := MulEquiv.ofBijective θ0 hb
  have hθ : Continuous θ := ((hκ.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hθ' : Continuous θ.symm :=
    (show Continuous θ.toEquiv from hθ).continuous_symm_of_equiv_compact_to_t2
  refine ⟨H, hHo, fun φ hφ => ?_⟩
  let L : ContinuousPadicComplexHoms p U →ₗ[ℂ_[p]] (κ.range.subgroupOf V → ℂ_[p]) :=
    (LinearMap.funLeft ℂ_[p] ℂ_[p] θ.symm).comp (ContinuousPadicComplexHoms p U).subtype
  have e : φ = L ⟨fun u => φ (θ u), hφ.1.comp hθ, fun a b => by
      show φ (θ (a * b)) = _
      rw [map_mul, hφ.2]⟩ := by
    funext a
    exact congrArg φ (θ.apply_symm_apply a).symm
  rw [e]
  rw [← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ (hsp.ge Submodule.mem_top)
  rintro ψ ⟨w, hw, hψ⟩
  refine Submodule.subset_span ⟨⟨hψ.1.1.comp hθ', fun a b => ?_⟩, w, hw, fun σ hσ d d' h => ?_⟩
  · show ψ.1 (θ.symm (a * b)) = ψ.1 (θ.symm a) + ψ.1 (θ.symm b)
    rw [map_mul, hψ.1.2]
  obtain ⟨u, rfl⟩ := θ.surjective d
  obtain ⟨u', rfl⟩ := θ.surjective d'
  show ψ.1 (θ.symm (θ u')) = _ * _ • ψ.1 (θ.symm (θ u))
  rw [θ.symm_apply_apply, θ.symm_apply_apply]
  have h1 : ρ σ u = u' := hi (Subtype.ext (by
    rw [← hK, hρ, map_mul, map_mul, map_inv, hK]
    exact h.symm))
  have h2 : ρ σ u ∈ U := h1 ▸ u'.2
  have e1 : ψ.1 ⟨ρ σ u, h2⟩ = GaussFieldAbelConverse.zc p ((padicCyclotomicChar ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w : ℤ_[p]ˣ) : ℤ_[p]) *
    (((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ψ.1 u) := hψ.2 σ hσ u h2
  rw [PuncturedLineInertia.HodgeTateDescent.zc_padicCyclotomicChar_zpow] at e1
  rw [← e1]
  exact congrArg _ (Subtype.ext h1.symm)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
