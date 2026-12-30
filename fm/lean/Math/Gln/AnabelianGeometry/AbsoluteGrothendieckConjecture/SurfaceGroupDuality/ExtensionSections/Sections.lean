import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.ExtensionSections.RelatorLift
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem twistedExtension_sections_exist : Sec_Cut p := by
  intro V _ _ _ _ _ _ g n s hP hs R _ _ _ hR ψ hψ c hc hc11 hcoc Z hZ hZr
  obtain ⟨hUG, hTR, hNA, hCS, hT2, hCSM⟩ := hR
  have hTc : IsCompact (Set.range (fun q : V × V => c q.1 q.2) ∪
      Set.range (fun j : Gen g n => Z (FreeGroup.of j))) :=
    (isCompact_range hc).union (Set.finite_range _).isCompact
  have hSA : ∀ r ∈ characterOrbitSet ψ (Set.range (fun q : V × V => c q.1 q.2) ∪
      Set.range (fun j : Gen g n => Z (FreeGroup.of j))),
      r ∈ (AddSubgroup.closure (characterOrbitSet ψ (Set.range (fun q : V × V => c q.1 q.2) ∪
        Set.range (fun j : Gen g n => Z (FreeGroup.of j))))).topologicalClosure :=
    fun r hr => AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure hr)
  obtain ⟨A, hAd⟩ : ∃ A : AddSubgroup R, A = (AddSubgroup.closure (characterOrbitSet ψ
      (Set.range (fun q : V × V => c q.1 q.2) ∪
        Set.range (fun j : Gen g n => Z (FreeGroup.of j))))).topologicalClosure := ⟨_, rfl⟩
  rw [← hAd] at hSA
  have hAc : IsCompact (A : Set R) := by rw [hAd]; exact isCompact_topologicalClosure_addSubgroupClosure p _ (isCompact_characterOrbitSet ψ _ hψ hTc)
  have hcA : ∀ v w : V, c v w ∈ A := fun v w => hSA _ (mem_characterOrbitSet_of_mem ψ _ _ (Or.inl ⟨(v, w), rfl⟩))
  have hZA1 : ∀ j, Z (FreeGroup.of j) ∈ A := fun j => hSA _ (mem_characterOrbitSet_of_mem ψ _ _ (Or.inr ⟨j, rfl⟩))
  have hψA : ∀ (v : V) (a : R), a ∈ A → (ψ v : R) * a ∈ A := by
    rw [hAd]; exact fun v => mul_mem_topologicalClosure_addSubgroupClosure _ _ (S_stab ψ _ v)
  let D : twistedCocycleData V R := ⟨ψ, c, A, hc11, hcoc, hcA, hψA, hψ, hc⟩
  have hEc : CompactSpace (twistedExtension D) := compactSpace_twistedExtension D hAc
  have hEP : ProP p (twistedExtension D) := twistedExtension_proP p D hP
  have hZ1 : Z 1 = 0 := by
    have h := hZ 1 1
    rw [mul_one, map_one, map_one, Units.val_one, one_mul, hc11, add_zero] at h
    linear_combination -h
  have hZA : ∀ w, Z w ∈ A := by
    intro w
    induction w using CompatibilityTheory.FreeGroup.induction_on with
    | C1 => rw [hZ1]; exact A.zero_mem
    | of j => exact hZA1 j
    | inv_of j hj =>
      have h := hZ (FreeGroup.of j)⁻¹ (FreeGroup.of j)
      rw [inv_mul_cancel, hZ1] at h
      have e : Z (FreeGroup.of j)⁻¹ = -((ψ (FreeGroup.lift s (FreeGroup.of j)⁻¹) : R) *
          Z (FreeGroup.of j)) - c (FreeGroup.lift s (FreeGroup.of j)⁻¹)
            (FreeGroup.lift s (FreeGroup.of j)) := by linear_combination -h
      rw [e]
      exact A.sub_mem (A.neg_mem (hψA _ _ hj)) (hcA _ _)
    | mul x y hx hy => rw [hZ]; exact A.add_mem (A.add_mem hx (hψA _ _ hy)) (hcA _ _)
  let σ : Gen g n → twistedExtension D := fun j => ⟨(s j, Z (FreeGroup.of j)), hZA _⟩
  let Φ : FreeGroup (Gen g n) →* twistedExtension D :=
    { toFun := fun w => ⟨(FreeGroup.lift s w, Z w), hZA w⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) hZ1)
      map_mul' := fun v w => Subtype.ext (Prod.ext (map_mul _ _ _) (hZ v w)) }
  have hΦ : Φ = FreeGroup.lift σ := FreeGroup.ext_hom _ _ fun j => by
    rw [FreeGroup.lift_apply_of]
    exact Subtype.ext (Prod.ext FreeGroup.lift_apply_of rfl)
  have hrel : FreeGroup.lift σ (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j) = 1 := by
    rw [← hΦ]
    apply Subtype.ext
    refine Prod.ext ?_ hZr
    show FreeGroup.lift s (surfaceRelator₄ fun j : Gen g n => FreeGroup.of j) = 1
    rw [freeGroup_lift_surfaceRelator]; exact hs.1
  obtain ⟨t, ht, htk⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_lim p s _ (universalProperty_relator_of_pres p s hs) (twistedExtension D) hEP σ hrel
  have hid : (twistedExtensionProj D).comp t = MonoidHom.id V :=
    AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_uniq p s _ (universalProperty_relator_of_pres p s hs) (by rw [freeGroup_lift_surfaceRelator]; exact hs.1) V hP _ _
      ((continuous_twistedExtensionProj D).comp ht) continuous_id (fun j => by
        show (t (s j)).1.1 = s j
        rw [htk j])
  have hf : ∀ v, (t v).1.1 = v := fun v => DFunLike.congr_fun hid v
  refine ⟨fun v => (t v).1.2, continuous_snd.comp (continuous_subtype_val.comp ht), fun v w => ?_,
    fun j => ?_⟩
  · have h := congrArg (fun x : twistedExtension D => x.1.2) (map_mul t v w)
    simp only [twistedExtension_val_mul, twistedCocycleMul, hf] at h
    exact h
  · show (t (s j)).1.2 = _
    rw [htk j]

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
