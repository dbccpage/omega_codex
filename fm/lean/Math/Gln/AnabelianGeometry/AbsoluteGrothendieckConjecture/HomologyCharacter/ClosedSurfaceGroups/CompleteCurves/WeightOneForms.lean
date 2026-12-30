import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneDimension.HalfDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F H0 g hyp w01 α β ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers (gV)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneHalfDimension
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.WeightOneDimension (two_mul_finrank_isotropic_le)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneHalfDimension
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneHalfDimension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (chi)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Base p} (A : Arith X) (V : Subgroup X.F)

def dmS (k : ℤ) : Set (ContinuousPadicComplexHoms p V) :=
  {ψ | ∃ H : Subgroup (padicAbsGaloisGroup p), IsOpen (H : Set (padicAbsGaloisGroup p)) ∧
      ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ u : V, ∃ hu : A.ρ1 σ (u : X.F) ∈ V,
        (ψ : V → ℂ_[p]) ⟨A.ρ1 σ (u : X.F), hu⟩ = chi p σ ^ k * (σ : padicAbsGaloisGroup p) • (ψ : V → ℂ_[p]) u}

theorem exists_open_inertia_eigenvector_of_mem_weight {k : ℤ} {ψ : ContinuousPadicComplexHoms p V} (h : ψ ∈ dmS A V k) : ∃ H : Subgroup (padicInertiaSubgroup p),
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧ isCyclotomicEigenHom p X.ρ V H k ψ := by
  obtain ⟨U, hU, hUa⟩ := h
  refine ⟨U.comap (padicInertiaSubgroup p).subtype ⊓ X.H0, (hU.preimage continuous_subtype_val).inter X.hyp.1.2.1,
    inf_le_right, ψ.2, fun σ hσ u hu => ?_⟩
  let g : A.G1 := ⟨((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem σ).1 σ.2⟩
  have hres : A.ρ1 g = X.ρ σ := A.res σ g rfl
  obtain ⟨hu', he⟩ := hUa g hσ.1 u
  have e : (⟨X.ρ σ (u : X.F), hu⟩ : V) = ⟨A.ρ1 g (u : X.F), hu'⟩ := Subtype.ext (congrArg (fun f : MulAut X.F => f u) hres.symm)
  rw [e, he, ← AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent.zc_padicCyclotomicChar_zpow]
  rfl

theorem finrank_span_weightOne_eq_genus (hV : IsOpen (V : Set X.F)) :
    FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) ∧
      Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (dmS A V 1)) = gV X V := by
  obtain ⟨hG, hS, hH2⟩ := X.hyp
  obtain ⟨h, a, b, hS1, he⟩ := exists_surfSys_genus_add_index p hG.2.2.1 X.α X.β hS V hV
  have hd := finrank_hc_eq_two_mul_genus p V hV a b hS1
  have hh : 2 ≤ h := hS1.1
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := Module.finite_of_finrank_pos (by omega)
  refine ⟨hfd, ?_⟩
  obtain ⟨H, hHo, hH0, hK, -⟩ := hG.2.2.2.2.2 V hV
  have hiso : ∀ k : ℤ, 2 * Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (dmS A V k)) ≤
      Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p V) := fun k => by
    refine two_mul_finrank_isotropic_le (intersectionBilinCp p a b) (fun φ h0 => u0_h2_nondeg p hV hS1 φ h0) _ fun φ hφ ψ hψ => ?_
    obtain ⟨H1, h1o, -, h1⟩ := exists_open_inertia_eigenvector_of_mem_weight A V hφ
    obtain ⟨H2, h2o, -, h2⟩ := exists_open_inertia_eigenvector_of_mem_weight A V hψ
    exact u0_h2_eigOrth p (AbsoluteGrothendieck.FreeProPHodgeTateWeights.diffQuotientLimitZero_of_ne_two hG.1) X.ρ hV hS1 hHo hH0 hK
      (fun σ hσ l l' hl hl' => AbsoluteGrothendieck.WeightTowerSplitting.Sub.cupForm_action_eq_cyclotomicChar_mul p hG.2.2.1 hG.2.2.2.2.1 hS hH2 hV hS1 σ (hK σ hσ) l l' hl hl')
      (H1 := H1 ⊓ H2) (h1o.inter h2o) (k := k) (k' := k) ⟨h1.1, fun σ hσ => h1.2 σ hσ.1⟩
      ⟨h2.1, fun σ hσ => h2.2 σ hσ.2⟩ (by omega)
  have htop : Submodule.span ℂ_[p] (dmS A V 0) ⊔ Submodule.span ℂ_[p] (dmS A V 1) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    have h1 := A.ht V hV φ φ.2
    have h2 : (φ : V → ℂ_[p]) ∈ (Submodule.span ℂ_[p] (dmS A V 0) ⊔
        Submodule.span ℂ_[p] (dmS A V 1)).map (ContinuousPadicComplexHoms p V).subtype := by
      refine Submodule.span_le.2 ?_ h1
      rintro ψ ⟨hψ, k, hk⟩
      refine ⟨⟨ψ, hψ⟩, ?_, rfl⟩
      have hm : (⟨ψ, hψ⟩ : ContinuousPadicComplexHoms p V) ∈ dmS A V k := hk
      by_cases h0 : ψ = 0
      · have : (⟨ψ, hψ⟩ : ContinuousPadicComplexHoms p V) = 0 := Subtype.ext h0
        rw [this]; exact Submodule.zero_mem _
      obtain ⟨H1, h1o, h10, h1e⟩ := exists_open_inertia_eigenvector_of_mem_weight A V hm
      rcases X.w01 V H1 k ψ hV h1o h10 h0 h1e with rfl | rfl
      · exact Submodule.mem_sup_left (Submodule.subset_span hm)
      · exact Submodule.mem_sup_right (Submodule.subset_span hm)
    obtain ⟨φ', h3, h4⟩ := h2
    rwa [← show φ' = φ from Subtype.ext h4]
  have h5 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℂ_[p] (dmS A V 0))
    (Submodule.span ℂ_[p] (dmS A V 1))
  rw [htop, finrank_top] at h5
  have h6 := hiso 0
  have h7 := hiso 1
  have hg : 2 ≤ X.g := hS.1
  have e : V.index * (X.g - 1) = V.index * X.g - V.index := Nat.mul_sub_one _ _
  have h3 : V.index ≤ V.index * X.g := Nat.le_mul_of_pos_right _ (by omega)
  unfold gV
  omega

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneHalfDimension
