import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.CupProductRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.CharacterOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.RestrictionIsomorphism

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Module
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W N : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {M : Subgroup F} {k : ℕ} {Ξ : Set (Fin h → ℂ_[p])}
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
set_option linter.unusedSectionVars false

def sh_res (hMW : M ≤ W) (χ : W →* ℂ_[p]ˣ) (h1 : ∀ m : W, (m : F) ∈ M → χ m = 1) : crossedHomSubmodule p W χ →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p M where
  toFun φ := ⟨fun m => (φ : W → ℂ_[p]) ⟨m, hMW m.2⟩, φ.2.1.comp (continuous_subtype_val.subtype_mk _), fun x y => by
    have := φ.2.2 ⟨x, hMW x.2⟩ ⟨y, hMW y.2⟩
    rw [h1 _ x.2, Units.val_one, one_mul] at this
    exact this⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sh_row (s : ProPSurfaceGroupDuality.Gen g 0 → W) (χ : W →* ℂ_[p]ˣ) :
    crossedHomSubmodule p W χ →ₗ[ℂ_[p]] (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p]) where
  toFun φ := fun r => (φ : W → ℂ_[p]) (s ((eG g).symm r))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sh_res_eig (hN : ∀ v ∈ W, ∀ u ∈ M, v * u * v⁻¹ ∈ M) (hMW : M ≤ W) (χ : W →* ℂ_[p]ˣ)
    (h1 : ∀ m : W, (m : F) ∈ M → χ m = 1) (φ : crossedHomSubmodule p W χ) (v : W) :
    sh_c hN v (sh_res hMW χ h1 φ) = (χ v : ℂ_[p]) • sh_res hMW χ h1 φ := by
  ext x
  have hx := hN v v.2 x x.2
  have e : (⟨v * x * (v : F)⁻¹, hMW hx⟩ : W) * v = v * ⟨x, hMW x.2⟩ := Subtype.ext (by simp)
  have := φ.2.2 ⟨v * x * (v : F)⁻¹, hMW hx⟩ v
  rw [e, φ.2.2, h1 ⟨_, hMW hx⟩ hx, Units.val_one, one_mul] at this
  change (φ : W → ℂ_[p]) ⟨v * x * (v : F)⁻¹, hMW hx⟩ = (χ v : ℂ_[p]) * (φ : W → ℂ_[p]) ⟨x, hMW x.2⟩
  linear_combination -this

theorem sh_row_inj (hH : sh_H W N g h s ab ψ) {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) :
    Function.Injective (sh_row s (sh_chi W ψ ζ)) := fun φ φ' e =>
  Subtype.ext (TorsionPointWeights.isCoc_eq_of_eq_on_generators₂ hH.Wo (TorsionPointWeights.proP_of_isOpen_subgroup₂ hH.P hH.Wo) hH.S hH.C hζ.choose_spec _ (sh_chi_spec ψ hζ) φ.2 φ'.2
    fun j => by simpa [sh_row] using congrFun e (eG g j))

theorem sh_row_iff (hH : sh_H W N g h s ab ψ) {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ)
    (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p]) :
    x ∈ sh_X (al p s ab ψ N) ζ ↔ ∃ φ, sh_row s (sh_chi W ψ ζ) φ = x := by
  have h := TorsionPointWeights.dotProduct_rho_eq_zero_iff_exists_isCoc hH.Wo (TorsionPointWeights.proP_of_isOpen_subgroup₂ hH.P hH.Wo) N hH.S hH.C hζ.choose_spec _ (sh_chi_spec ψ hζ) x
  refine (sh_mem_ann _ _).trans ⟨fun hx => ?_, ?_⟩
  · obtain ⟨φ, hφ, e⟩ := h.1 (hx _ (Submodule.mem_span_singleton_self _))
    exact ⟨⟨φ, hφ⟩, e.symm⟩
  · rintro ⟨φ, rfl⟩ z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact (dotProduct_smul _ _ _).trans (smul_eq_zero.2 (Or.inr (h.2 ⟨φ, φ.2, rfl⟩)))

theorem sh_cup_row (hH : sh_H W N g h s ab ψ) (hL : sh_L W ab M k Ξ) {ζ : Fin h → ℂ_[p]} (hζ : ζ ∈ Ξ)
    {g' : ℕ} {a' b' : Fin g' → M} (hS' : SurfSys p M g' a' b') : ∃ d : ℂ_[p], d ≠ 0 ∧
      ∀ φ φ' (v : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p]),
      (Matrix.reindex (eG g) (eG g) (ProPSurfaceGroupDuality.ChainToCochainMatrix (ψ ∘ s))).map (ev p ζ) *ᵥ v = sh_row s (sh_chi W ψ ζ⁻¹) φ' →
      intersectionBilinCp p a' b' (sh_res hL.MLeW _ (sh_chi_M hH.C hL hζ) φ)
        (sh_res hL.MLeW _ (sh_chi_M hH.C hL (sh_inv_mem hL hζ)) φ') = d * (sh_row s (sh_chi W ψ ζ) φ ⬝ᵥ v) := by
  have hT := sh_tor hL hζ
  obtain ⟨d, hd, hc⟩ := sh_cup hH.P hH.Wo (sh_open hH.Wo hH.C hL) hL.MLeW hH.S hS' (sh_chi W ψ ζ)
    (TorsionPointWeights.continuous_character_at_torsion_point hH.C (sh_lev hL hζ) _ (sh_chi_spec ψ hT)) (sh_chi_M hH.C hL hζ)
  refine ⟨d, hd, fun φ φ' v hv => (hc φ φ' φ.2 (sh_chi_inv hH.C hT ▸ φ'.2)).trans ?_⟩
  have hP := TorsionPointWeights.pres_of_sys hH.S
  have hrψ : ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ s) = 1 := by rw [AbsoluteGrothendieck.W71.Du.map_relG, hP.1, map_one]
  have hrχ : ProPSurfaceGroupDuality.surfaceRelator₄ (sh_chi W ψ ζ ∘ s) = 1 := by rw [AbsoluteGrothendieck.W71.Du.map_relG, hP.1, map_one]
  have hb := (ProPSurfaceGroupDuality.leafBaseOverGaussField_holds.1 (padicIntMvPowerSeries p h) ℂ_[p] (torsionEvalHom hT) g 0 (ψ ∘ s) (sh_chi W ψ ζ ∘ s) hrψ
    (fun t => by simp only [Function.comp_apply, torsionEvalHom_apply, sh_chi_spec ψ hT])).2.2
  have hu := (ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ ℂ_[p] g 0 _ hrχ).2.2.2.2.2.2.2.2.1 rfl
  have e : ProPSurfaceGroupDuality.CupProductMatrix (sh_chi W ψ ζ ∘ s) *ᵥ ((φ' : W → ℂ_[p]) ∘ s) = v ∘ eG g := by
    apply Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hu)
    rw [(ProPSurfaceGroupDuality.compactSupportCohomologyCone_holds ℂ_[p] g 0 _ hrχ).2.2.2.2.1, cup_product_operator_eq_self_genus_zero, hb]
    funext t
    have := congrFun hv (eG g t)
    simp only [sh_row, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply] at this
    rw [Function.comp_apply, ← this, ← (eG g).sum_comp]
    simp [Matrix.mulVec, dotProduct, torsionEvalHom_apply]
  rw [e]
  congr 1
  simp only [dotProduct]
  rw [← (eG g).sum_comp]
  simp [sh_row]

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
