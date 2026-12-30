import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.IsotypicParts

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

theorem sh_mem_ann_sup {K : Type} [Field K] {R : ℕ} (S T : Submodule K (Fin R → K)) (x : Fin R → K) :
    x ∈ sh_ann (S ⊔ T) ↔ x ∈ sh_ann S ∧ x ∈ sh_ann T := by rw [sh_ann_sup, Submodule.mem_inf]

variable (hH : sh_H W N g h s ab ψ) (hL : sh_L W ab M k Ξ) {ζ : Fin h → ℂ_[p]} (hζ : ζ ∈ Ξ)

theorem sh_res_Rad (φ : crossedHomSubmodule p W (sh_chi W ψ ζ)) : sh_res hL.MLeW _ (sh_chi_M hH.C hL hζ) φ ∈ Rad p M N ↔
    sh_row s _ φ ∈ sh_ann ((al p s ab ψ N).SpanOfValuesAt ζ ⊔ (al p s ab ψ N).orthogonalComplementAt ζ) := by
  classical
  have hT := sh_tor hL hζ
  have hζ' := sh_inv_mem hL hζ
  have hM := sh_open hH.Wo hH.C hL
  have hf : Fintype Ξ := (sh_fin hL).fintype
  refine (sh_mem_Rad _).trans (Iff.trans ?_ (sh_mem_ann_sup _ _ _).symm)
  refine and_congr (restrict_mem_formsVanishingOn_iff_row_mem_annihilator hH hL hζ φ) (Iff.trans ⟨fun h0 v hv => ?_, fun h0 f hf g' a' b' hS' => ?_⟩
    (sh_mem_ann _ _).symm)
  · obtain ⟨g', a', b', hS'⟩ := sh_surf hH.P hH.Wo hM hL.MLeW hH.S
    obtain ⟨d, hd, hc⟩ := sh_cup_row hH hL hζ hS'
    have hy := (sh_r_perp _ v).1 hv
    obtain ⟨φ', hφ'⟩ := (sh_row_iff hH (ap_tor_inv hT) _).1
      (sh_ann_anti ((Submodule.span_singleton_le_iff_mem _ _).2 (relation_at_point_mem_values _ hH.Ok _)) hy)
    have h1 := h0 _ ((restrict_mem_formsVanishingOn_iff_row_mem_annihilator hH hL hζ' φ').2 (hφ' ▸ hy)) g' a' b' hS'
    exact (mul_eq_zero.1 ((hc φ φ' v hφ'.symm).symm.trans h1)).resolve_left hd
  · obtain ⟨x, hx, rfl⟩ := sh_split hH hL f
    have hQ := sh_parts _ _ (character_at_point_injective hH.C hL) _ (conj_mem_formsVanishingOn (sh_conj hH.C hL) hH.Nn) x hx hf
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases e : j = ⟨ζ⁻¹, hζ'⟩
    · subst e
      obtain ⟨φ', hφ'⟩ := sh_res_onto hH hL hζ' _ (hx ⟨ζ⁻¹, hζ'⟩)
      obtain ⟨d, -, hc⟩ := sh_cup_row hH hL hζ hS'
      obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (sh_r_unit _ hH.Ok hT)) (sh_row s _ φ')
      have hp := (sh_r_perp _ v).2 (hv ▸ (restrict_mem_formsVanishingOn_iff_row_mem_annihilator hH hL hζ' φ').1 (hφ' ▸ hQ _))
      rw [← hφ', hc φ φ' v hv]
      exact mul_eq_zero_of_right _ (h0 v hp)
    · by_contra hne
      apply e
      refine Subtype.ext (sh_chi_inj hH.C (sh_tor hL j.2) (ap_tor_inv hT) ?_)
      rw [sh_chi_inv hH.C hT]
      ext v
      have := cupForm_conj_conj (sh_conj hH.C hL) hH.P hH.Wo hM hL.MLeW hH.S hS' v (sh_res hL.MLeW _ (sh_chi_M hH.C hL hζ) φ) (x j)
      rw [sh_res_eig, hx, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc] at this
      rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
      exact eq_inv_of_mul_eq_one_left (mul_right_cancel₀ hne (this.trans (one_mul _).symm))

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
