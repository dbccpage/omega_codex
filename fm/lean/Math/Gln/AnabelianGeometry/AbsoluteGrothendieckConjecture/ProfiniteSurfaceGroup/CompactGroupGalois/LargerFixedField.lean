import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.LargerFixedFieldPlaces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.TowerChain.Chain

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
set_option linter.style.haveILetI false

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem fixedField_larger_normal_subgroup (p : ℕ) [Fact p.Prime] : Step_Cut p := by
  intro Γ E _ _ _ _ _ _ π g n x N N' KK _ _ ac hπ hAT hNN hN'c hN'n
  obtain ⟨hSemi, hOpen, hLin, hfa, ⟨M, _, _, _, _, _, j, hFix, hgen⟩, O, hP⟩ := hAT
  haveI : CompactSpace π.ker := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  haveI : CompactSpace N' := isCompact_iff_compactSpace.1 hN'c.isCompact
  haveI : N'.Normal := ⟨fun u hu f => by
    have h1 := hN'n (f : E) u hu
    have h2 : MulAut.conjNormal (f : E) u = f * u * f⁻¹ := Subtype.ext (by simp)
    rwa [h2] at h1⟩
  have hk : ∀ f ∈ Set.range (π.ker.subtype.comp N'.subtype), ∀ c : Qb p,
      ac f (algebraMap (Qb p) KK c) = algebraMap (Qb p) KK c := by
    rintro _ ⟨g, rfl⟩ c; exact hLin.1 _ c
  have hS : ∀ e : E, ∀ f ∈ Set.range (π.ker.subtype.comp N'.subtype),
      e⁻¹ * f * e ∈ Set.range (π.ker.subtype.comp N'.subtype) := by
    rintro e _ ⟨g, rfl⟩
    refine ⟨⟨MulAut.conjNormal e⁻¹ (g : π.ker), hN'n e⁻¹ _ g.2⟩, ?_⟩
    simp
  have hO : ∀ z : KK, IsOpen {g : N' | ac ((π.ker.subtype.comp N'.subtype) g) z = z} := fun z =>
    (hOpen z).preimage (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨O', hP'⟩ := exists_hasCuspStabilisers_fixedFieldOfSet (hk := hk) hS hNN hO x O hP
  have hjm : ∀ m : M, j m ∈ fixedFieldOfSet ac _ hk := fun m => by
    rintro _ ⟨g, rfl⟩; exact (hFix (j m)).2 ⟨m, rfl⟩ _
  let j' : M →ₐ[Qb p] fixedFieldOfSet ac _ hk :=
    { toFun := fun m => ⟨j m, hjm m⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun a b => Subtype.ext (map_mul j a b)
      map_zero' := Subtype.ext (map_zero j)
      map_add' := fun a b => Subtype.ext (map_add j a b)
      commutes' := fun s => Subtype.ext (j.commutes s) }
  have hFix' : Fix ((fixedFieldOfSetAction hS).comp π.ker.subtype) j' := fun z =>
    ⟨fun h => by
      obtain ⟨m, hm⟩ := (hFix z).1 fun f => congrArg Subtype.val (h f)
      exact ⟨m, Subtype.ext hm⟩,
     by rintro ⟨m, rfl⟩ f; exact Subtype.ext ((hFix (j m)).2 ⟨m, rfl⟩ f)⟩
  have hfa' : ∀ f : π.ker, (fixedFieldOfSetAction hS).comp π.ker.subtype f = 1 ↔ f ∈ N' := fun f =>
    ⟨fun h => by
      have h1 : ∀ z : fixedFieldOfSet ac _ hk, ac f (z : KK) = z := fun z =>
        congrArg Subtype.val (DFunLike.congr_fun h z)
      obtain ⟨hG, hA⟩ := isGalois_fixedFieldOfSet_range_and_surjective (hk := hk) hO
      obtain ⟨g, hg⟩ := hA (AlgEquiv.ofRingEquiv (f := ac f) fun l => h1 l)
      have h2 : (g : π.ker)⁻¹ * f ∈ N := (hfa _).1 (RingEquiv.ext fun z => by
        show ac (((g : π.ker)⁻¹ * f : π.ker) : E) z = z
        rw [Subgroup.coe_mul, Subgroup.coe_inv, ringAutAction_mul_apply₂]
        have h3 : ac (f : E) z = ac ((π.ker.subtype.comp N'.subtype) g) z := (hg z).symm
        rw [h3]
        exact ringAutAction_inv_apply_apply ac _ z)
      have h3 : f = (g : π.ker) * ((g : π.ker)⁻¹ * f) := by group
      rw [h3]
      exact mul_mem g.2 (hNN h2),
     fun hf => RingEquiv.ext fun z => Subtype.ext (z.2 _ ⟨⟨f, hf⟩, rfl⟩)⟩
  refine ⟨fixedFieldOfSet ac _ hk, inferInstance, inferInstance, fixedFieldOfSetAction hS, (fixedFieldOfSet ac _ hk).val,
    ⟨fun e s => Subtype.ext (hSemi e s), fun z => ?_, ⟨fun f c => Subtype.ext (hLin.1 f c), fun z => ?_⟩, hfa',
      ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j', hFix', hgen⟩, O', hP'⟩,
    fun e z => rfl, fun z hz => ⟨⟨z, by rintro _ ⟨g, rfl⟩; exact hz g g.2⟩, rfl⟩⟩
  · have : {e : E | fixedFieldOfSetAction hS e z = z} = {e | ac e z = z} := Set.ext fun e => Subtype.ext_iff
    rw [this]; exact hOpen z
  · have : {f : π.ker | (fixedFieldOfSetAction hS).comp π.ker.subtype f z = z} = {f : π.ker | ac (f : E) z = z} :=
      Set.ext fun e => Subtype.ext_iff
    rw [this]; exact hLin.2 z

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
