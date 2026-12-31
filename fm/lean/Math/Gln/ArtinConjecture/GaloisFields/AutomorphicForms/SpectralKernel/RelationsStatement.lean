import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.ParameterRelation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralRelationsReduction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)

def CountableEquivarianceReduction : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (T : Finset (RamanujanSelberg.Pl k)) (w : T)
  (ψ : AddChar (lf w.1).K Circle), Continuous ψ → ψ ≠ 1 → ∃ Q : Set ((lf w.1).G r × (GT T r → ℂ)), Q.Countable ∧
  (∀ q ∈ Q, q.1.val.BlockTriangular id ∧ (∀ i, q.1.val i i = 1) ∧ IsLocallyConstant q.2 ∧ HasCompactSupport q.2) ∧
  ∀ K : (GT T r → ℂ) →ₗ[ℂ] ℂ, (∀ q ∈ Q, K (fun z => q.2 (Pi.mulSingle w q.1⁻¹ * z)) =
      ((ψ (∑ i, ∑ j, if i.val + 1 = j.val then q.1.val i j else 0) : ℂ))⁻¹ * K q.2) →
    ∀ n : (lf w.1).G r, n.val.BlockTriangular id → (∀ i, n.val i i = 1) → ∀ h : GT T r → ℂ, IsLocallyConstant h →
      HasCompactSupport h →
      K (fun z => h (Pi.mulSingle w n⁻¹ * z)) = ((ψ (∑ i, ∑ j, if i.val + 1 = j.val then n.val i j else 0) : ℂ))⁻¹ * K h

def CountableAnnihilatorReduction : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (T : Finset (RamanujanSelberg.Pl k)) (w : T),
  ∃ Q : Set (Subgroup ((lf w.1).G r) × Finset ((lf w.1).G r) × (GT T r → ℂ)), Q.Countable ∧
  (∀ q ∈ Q, IsOpen (q.1 : Set ((lf w.1).G r)) ∧ IsCompact (q.1 : Set ((lf w.1).G r)) ∧ IsLocallyConstant q.2.2 ∧
    HasCompactSupport q.2.2 ∧ ∀ z, ∀ u ∈ q.1, q.2.2 (z * Pi.mulSingle w u) = q.2.2 z) ∧
  ∀ (σ' : LocalCorrespondence.Irr (lf w.1) r) (K : (GT T r → ℂ) →ₗ[ℂ] ℂ),
    (∀ q ∈ Q, ∀ c : (lf w.1).G r → ℂ, (∀ y : σ'.V, (∀ u ∈ q.1, σ'.π u y = y) → ∑ g ∈ q.2.1, c g • σ'.π g y = 0) →
      K (fun z => ∑ g ∈ q.2.1, c g * q.2.2 (z * Pi.mulSingle w g)) = 0) →
    ∀ (V : Subgroup ((lf w.1).G r)) (h : GT T r → ℂ) (s : Finset ((lf w.1).G r)) (c : (lf w.1).G r → ℂ),
      IsOpen (V : Set ((lf w.1).G r)) → IsCompact (V : Set ((lf w.1).G r)) → IsLocallyConstant h → HasCompactSupport h →
      (∀ z, ∀ u ∈ V, h (z * Pi.mulSingle w u) = h z) →
      (∀ y : σ'.V, (∀ u ∈ V, σ'.π u y = y) → ∑ g ∈ s, c g • σ'.π g y = 0) →
      K (fun z => ∑ g ∈ s, c g * h (z * Pi.mulSingle w g)) = 0

end ArtinGalois.AutomorphicHeckeAnalysis.SpectralRelationsReduction

namespace ArtinGaloisProofs.SpectralMeasureRelations
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities ArtinGalois.AutomorphicHeckeAnalysis.SpectralRelationsReduction
open LocalCorrespondence (lf)

theorem dual_transfer {x : LocalCorrespondence.LF} {n : ℕ} {σ₀ σ σ' : LocalCorrespondence.Irr x n} (hiso : σ₀.Iso σ) (hD : σ₀.IsDual σ') :
    σ.IsDual σ' := by
  obtain ⟨e, he⟩ := hiso
  obtain ⟨B, hB0, hB⟩ := hD
  have he' : ∀ g a, e.symm (σ.π g a) = σ₀.π g (e.symm a) := by
    intro g a
    have := he g (e.symm a)
    simp only [LinearEquiv.apply_symm_apply, MonoidHom.one_apply, Units.val_one, one_smul] at this
    rw [this, LinearEquiv.symm_apply_apply]
  refine ⟨B.comp e.symm.toLinearMap, fun h0 => hB0 (LinearMap.ext fun a => ?_), fun g a b => ?_⟩
  · have := LinearMap.congr_fun h0 (e a)
    simpa using this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he']
    exact hB g _ b


theorem clause2_at {k : Type} [Field k] [NumberField k] {r : ℕ} {T : Finset (RamanujanSelberg.Pl k)} (w : T)
    (σ' : LocalCorrespondence.Irr (lf w.1) r) (Kx : (GT T r → ℂ) →ₗ[ℂ] ℂ) (V : Subgroup ((lf w.1).G r)) (s : Finset ((lf w.1).G r))
    (h : GT T r → ℂ) (n : ℕ) (mx : Fin n → s → ℂ)
    (hx : ∀ i, ∑ g : s, mx i g * Kx (fun z => h (z * Pi.mulSingle w g.1)) = 0)
    (hspan : Submodule.span ℂ (Set.range mx) =
        ⨅ y ∈ {y : σ'.V | ∀ u ∈ V, σ'.π u y = y}, LinearMap.ker (Fintype.linearCombination ℂ fun g : s => σ'.π g.1 y))
    (c : (lf w.1).G r → ℂ) (hc : ∀ y : σ'.V, (∀ u ∈ V, σ'.π u y = y) → ∑ g ∈ s, c g • σ'.π g y = 0) :
    Kx (fun z => ∑ g ∈ s, c g * h (z * Pi.mulSingle w g)) = 0 := by
  have lin : (fun z : GT T r => ∑ g ∈ s, c g * h (z * Pi.mulSingle w g)) =
      ∑ g : s, c g.1 • (fun z : GT T r => h (z * Pi.mulSingle w g.1)) := by
    funext z
    rw [← Finset.sum_coe_sort s]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [lin, map_sum]
  simp only [map_smul, smul_eq_mul]
  let Λ : (s → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ fun g : s => Kx (fun z => h (z * Pi.mulSingle w g.1))
  have hle : Submodule.span ℂ (Set.range mx) ≤ LinearMap.ker Λ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply]
    simpa [smul_eq_mul] using hx i
  have hmem : (fun g : s => c g.1) ∈ Submodule.span ℂ (Set.range mx) := by
    rw [hspan, Submodule.mem_iInf]
    intro y
    rw [Submodule.mem_iInf]
    intro hy
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    have := hc y hy
    rw [← Finset.sum_coe_sort s] at this
    exact this
  have := hle hmem
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
  simpa [smul_eq_mul] using this

theorem spectralDensityRelations_of_reductions (hU : ArtinGalois.AdelicMeasuresSpectralDensities.Unimod) (hPsi : ArtinGalois.AdelicMeasuresSpectralDensities.PsiLoc) (hCA : CountableEquivarianceReduction) (hCB : CountableAnnihilatorReduction) :
    ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SpectralDensityRelationsClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SpectralDensityRelationsClaim ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SpectralDensityRelations
  intro hSubgroupTreeOfCharts uniformSliceProperty hSMb hTr a ε rec hL k _ _ r Z hr
  obtain ⟨jA, C, hA⟩ := uniformSliceProperty k r Z hr
  obtain ⟨jB, hB⟩ := hSMb a ε rec hL k r Z hr
  have hTr' := hTr a ε rec hL k r Z hr
  refine ⟨max jA jB, ?_⟩
  intro Sg T h₀ ν₀ K hH hfin hmeas hX hInt
  have hex : ∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h →
      ∃ ν d, Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g * h (prT T g)) ν d := fun h hlc hcs =>
    exists_spectralMeasure_mul_locallyConstant Z hH (le_max_left _ _) (fun w L B a1 a2 a3 a4 a5 a6 =>
      let ⟨ν, dd, hh, _⟩ := (hA Sg w L B a1 a2 a3 a4 a5 a6).1
      ⟨ν, dd, hh⟩) h hlc hcs
  have hR : Z.μU.IsMulRightInvariant := (hU k r Z).2.2.1
  have hBat : SpectralMeasureRelationAt rec Z Sg jB := fun w L B v U n m s c ν d => hB Sg w L B v U n m s c ν d
  choose QA hQAc hQAp hQA using fun w : T => hCA k r T w (Z.ψl w.1) ((hPsi k r Z).1 w.1).1 ((hPsi k r Z).1 w.1).2
  choose QB hQBc hQBp hQB using fun w : T => hCB k r T w
  have A1 : ∀ᵐ x ∂ν₀, ∀ w : T, ∀ q ∈ QA w, K x (fun z => q.2 (Pi.mulSingle w q.1⁻¹ * z)) =
      ((Z.ψl w.1 (∑ i, ∑ j, if i.val + 1 = j.val then q.1.val i j else 0) : ℂ))⁻¹ * K x q.2 := by
    rw [ae_all_iff]; intro w
    refine (ae_ball_iff (hQAc w)).2 fun q hq => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hQAp w q hq
    exact inst1 Z hR hH hInt hex w q.1 h1 h2 q.2 h3 h4
  have A2 : ∀ᵐ x ∂ν₀, ∀ w : T, ∀ q ∈ QB w, ∀ (S : RamanujanSelberg.RealIsobaricSum k) (σ σ' : LocalCorrespondence.Irr (lf w.1) r), IsDatumOfIsobaricSum Sg r S x →
      IsobaricHasFiniteParameter rec w.1 S (rec _ r σ) → σ.IsDual σ' → ∀ c : (lf w.1).G r → ℂ,
      (∀ y : σ'.V, (∀ u ∈ q.1, σ'.π u y = y) → ∑ g ∈ q.2.1, c g • σ'.π g y = 0) →
      K x (fun z => ∑ g ∈ q.2.1, c g * q.2.2 (z * Pi.mulSingle w g)) = 0 := by
    rw [ae_all_iff]; intro w
    refine (ae_ball_iff (hQBc w)).2 fun q hq => ?_
    obtain ⟨hVo, hVc, hlc, hcs, hinv⟩ := hQBp w q hq
    obtain ⟨n, m, hm, hspan⟩ := (hTr' Sg w.1 (hH.1 w.2)).2 q.1 q.2.1 hVo hVc
    filter_upwards [inst2 Z rec (le_max_right _ _) hBat hH hInt hex w q.1 q.2.1 hVo hVc q.2.2 hlc hcs hinv n m hm hspan]
      with x hx
    intro S σ σ' hXS hP hD c hc
    exact clause2_at w σ' (K x) q.1 q.2.1 q.2.2 n (fun i => m i x) hx (hspan S x σ σ' hXS hP hD) c hc
  filter_upwards [hX, A1, A2] with x hxX hx1 hx2
  obtain ⟨S, hS⟩ := hxX
  refine ⟨S, hS, fun w σ hP => ?_⟩
  obtain ⟨σ₀, -, -, ⟨σ', hD₀⟩, huniq⟩ := (hTr' Sg w.1 (hH.1 w.2)).1 S x hS
  have hD : σ.IsDual σ' := dual_transfer (huniq S σ hS hP) hD₀
  refine ⟨σ', hD, ?_, ?_⟩
  · intro n hn1 hn2 h hlc hcs
    exact hQA w (K x) (fun q hq => hx1 w q hq) n hn1 hn2 h hlc hcs
  · intro V h s c hVo hVc hlc hcs hinv hc
    exact hQB w σ' (K x) (fun q hq c hc => hx2 w q hq S σ σ' hS hP hD c hc) V h s c hVo hVc hlc hcs hinv hc

end ArtinGaloisProofs.SpectralMeasureRelations
