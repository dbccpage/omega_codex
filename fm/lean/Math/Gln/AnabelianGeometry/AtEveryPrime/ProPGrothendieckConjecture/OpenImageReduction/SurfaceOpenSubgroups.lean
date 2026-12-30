import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.OpenImageReduction

noncomputable section

namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.ProSigmaSurfaceGroups

theorem scAtEveryPrime : SchreierForClosedSurfacesAtEveryPrime := by
  intro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j ρ ⟨⟨hp2, hp, hP⟩, jc, ji, jk⟩ g a b R hS hR
  have hV : IsOpen (R.comap j : Set Q) := hR.preimage jc
  obtain ⟨_, E', _, _, _, _, _, _, π, α, β, -, hπ, -, h0, -⟩ := (ProfiniteSurfaceLocalTheorem.instances_section_condition_atEveryPrime p hp2).2 g hS.1
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (show IsClosed {x | π x = 1} from isClosed_eq hπ continuous_const).isCompact
  have : CompactSpace (R.comap j) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hV).isCompact
  obtain ⟨r, rc, rs, rfl, rfl, rk⟩ := exists_map_from_profinite_surface_group (profiniteSurface_of_preAll hS.1 h0) hS hP
  have hU : IsOpen ((R.comap j).comap r : Set π.ker) := hV.preimage rc
  obtain ⟨α1, β1, h1, ho⟩ := ProfiniteSurfaceLocalTheorem.openSubgroupIsSurfaceGroup_holds _ g α β _ (le_of_lt hS.1) h0 hU
  have := Subgroup.quotient_finite_of_isOpen _ hU
  have hi := ((R.comap j).comap r).index_ne_zero_of_finite
  have s1 := surfaceSystem_subgroupComap hP r rc rs rk _ hV (profiniteSurface_of_preAll (Nat.succ_le_succ (Nat.mul_pos (Nat.pos_of_ne_zero hi) (by have := hS.1; omega))) h1)
  refine ⟨_, _, _, s1, fun s u => ?_⟩
  choose c0 hc using fun x => show s.1 * j x * s.1⁻¹ ∈ j.range from jk ▸ ρ.normal_ker.conj_mem _ (jk ▸ ⟨x, rfl⟩) _
  let c : Q →* Q := .mk' c0 fun x y => ji (by simp [hc])
  have cc : Continuous c := (jc.isClosedEmbedding ji).isInducing.continuous_iff.2
    ((show j ∘ c = _ from funext hc) ▸ (continuous_const.mul jc).mul continuous_const)
  let d : R.comap j →* R.comap j := (c.comp (R.comap j).subtype).codRestrict _ fun x =>
    show j (c0 x) ∈ R from hc x ▸ mul_mem (mul_mem s.2 x.2) (inv_mem s.2)
  obtain ⟨z, hz, hu⟩ := existsUnique_form_multiplier (sf_of_sfS hp s1) d
  have hz' : ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m →
      om p (c ∘ r ∘ α) (c ∘ r ∘ β) l m = z * om p (r ∘ α) (r ∘ β) l m := fun l m hl hm => by
    have e := hz (l.comp (R.comap j).subtype) (m.comp (R.comap j).subtype) (hl.comp continuous_subtype_val) (hm.comp continuous_subtype_val)
    have e1 := ho p _ _ (isHom_toAdd_of_continuous (l := l.comp r) (hl.comp rc)) (isHom_toAdd_of_continuous (l := m.comp r) (hm.comp rc))
    have e2 := ho p _ _ (isHom_toAdd_of_continuous (l := (l.comp c).comp r) ((hl.comp cc).comp rc)) (isHom_toAdd_of_continuous (l := (m.comp c).comp r) ((hm.comp cc).comp rc))
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hi) (e2.symm.trans (e.trans ((congrArg (z * ·) e1).trans (mul_left_comm _ _ _))))
  refine ⟨fun h c' hc' => ?_, fun h c' hc' => ?_⟩
  · obtain rfl : c' = d := funext fun x => Subtype.ext (ji ((congrArg Subtype.val (hc' x)).trans (hc x).symm))
    exact (existsUnique_form_multiplier (sf_of_sfS hp hS) c).unique hz' (h c hc) ▸ hz
  · obtain rfl : c' = c := funext fun x => ji ((hc' x).trans (hc x).symm)
    exact (hu u (h d fun x => Subtype.ext (hc x))).symm ▸ hz'

end ProPGrothendieck.OpenImageReduction
