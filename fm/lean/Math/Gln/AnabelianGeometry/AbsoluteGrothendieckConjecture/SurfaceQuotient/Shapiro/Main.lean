import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Shapiro.FloorPresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Shapiro.Corestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Shapiro.SumOfTranslates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Shapiro.Degree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem formSumOfTranslates_shapiro : ShapiroFormSumOfTranslates p := by
  intro H0 F _ _ _ _ _ _ ρ W W' L L' π m t hP hW hW' hle hN _ _ hπ hth ht hu
  classical
  haveI : CompactSpace W := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen W hW).isCompact
  haveI : CompactSpace W' := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen W' hW').isCompact
  haveI : CompactSpace (padicIntMvPowerSeries p L'.h) := inferInstanceAs (CompactSpace ((Fin L'.h →₀ ℕ) → ℤ_[p]))
  have hm : m ≠ 0 := by
    obtain ⟨q, -⟩ := hu 1 W.one_mem
    exact q.pos.ne'
  have hidx := sh_idx ht hu
  obtain ⟨ε, hd, h1⟩ := sh_deg hP hW hW' hle (hidx ▸ hm) L.sys L'.sys
  rw [hidx] at hd
  refine ⟨ε, fun y y' z z' zt k k' c' c hy hy' hz hz' hzt ezt hk hk' hc' hc => ?_⟩
  let e : Fin m → W' →* W' := fun q => MonoidHom.mk' (fun w => ⟨t q * w * (t q)⁻¹, hN _ (ht q) _ w.2⟩)
    fun a b => Subtype.ext (by simp [mul_assoc])
  have hez : ∀ q, e q z = zt q := fun q => Subtype.ext (ezt q).symm
  have ey : Subgroup.inclusion hle z = y := Subtype.ext hy
  have ey' : Subgroup.inclusion hle z' = y' := Subtype.ext hy'
  have hu' : ∀ w ∈ W, ∃! q : Fin m, ((t q)⁻¹)⁻¹ * w ∈ W' := fun w hw => by
    refine (existsUnique_congr fun q => ?_).1 (hu w⁻¹ (W.inv_mem hw))
    constructor
    · intro h
      have := hN _ (ht q) _ (W'.inv_mem h)
      simpa [mul_assoc] using this
    · intro h
      have h3 := hN _ (W.inv_mem (ht q)) _ (W'.inv_mem h)
      simpa [mul_assoc] using h3
  have key := sh_main (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hW) (sh_pres L) (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hW') (sh_pres L')
    ((ProPSurfaceGroupDuality.coefficientProperties_holds p).2 L.h).1 ((ProPSurfaceGroupDuality.coefficientProperties_holds p).2 L'.h).1 (sh_psi_cont L) (sh_psi_cont L')
    (Subgroup.inclusion hle) (Continuous.subtype_mk continuous_subtype_val _) π hπ
    (fun w => by rw [L'.ψ_eq, hth _ w.2, L.ψ_eq]; rfl) (fun _ _ => sh_cancel hm) (fun q => ⟨t q, ht q⟩) e
    (fun q => Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
    (fun _ _ => rfl) (fun q => h1 (t q) (ht q) (e q) fun _ => rfl) hd
    (fun γ hγ => by
      have eg : ∀ w : W', (fun x : F => if h : x ∈ W' then γ ⟨x, h⟩ else 0) w = γ w := fun w => dif_pos w.2
      obtain ⟨C, hC, hCγ⟩ := sh_cor W W' hW' hle hN m (fun q => (t q)⁻¹) (fun q => W.inv_mem (ht q)) hu' L.ψ
        (fun x : F => if h : x ∈ W' then γ ⟨x, h⟩ else 0)
        (by
          rw [continuousOn_iff_continuous_restrict]
          exact hγ.1.congr fun w => (eg w).symm)
        (fun v w hv hw => (eg (⟨v, hv⟩ * ⟨w, hw⟩)).trans ((hγ.2 _ _).trans
          (congrArg₂ (fun a b => a + _ * b) (eg ⟨v, hv⟩).symm (eg ⟨w, hw⟩).symm)))
      refine ⟨C, hC, fun w => (hCγ _ w.2).trans (Finset.sum_congr rfl fun q _ => ?_)⟩
      rw [inv_inv]
      exact congrArg (_ * ·) (eg (e q w)))
    (sh_psi_one L' hz) (sh_psi_one L' hz') (fun q => hez q ▸ sh_psi_one L' (hzt q))
    (k := k) (ey ▸ hk) (ey' ▸ cocycle_inv_eq_dotProduct_chain L hk') (c := c) (fun q => hez q ▸ hc q) (cocycle_inv_eq_dotProduct_chain L' hc')
  refine key.trans (congrArg _ (Finset.sum_congr rfl fun q _ => ?_))
  rw [sh_psi_inv]
  rfl

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
