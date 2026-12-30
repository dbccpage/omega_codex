import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.InducedEdgeMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.InvariantBilinearForms

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem measure_quotient_eq_zero_of_openNormal_invariant (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (c : F) (hM : MaxCyc c) (t : F) (ht : t ∉ Cyc c) (W : Subgroup F) (hWn : W.Normal)
    (hWo : IsOpen (W : Set F)) (ν : measureModP p (F ⧸ Cyc c)) (hν : ∀ w ∈ W, measureSmul p w ν = ν) : ν = 0 := by
  classical
  have hcl : IsClosed ((Cyc c : Subgroup F) : Set F) := Subgroup.isClosed_topologicalClosure _
  have : TotallySeparatedSpace (F ⧸ Cyc c) := totallySeparatedSpace_quotient_of_isClosed _ hcl
  obtain ⟨n, hn⟩ := hP W hWo hWn
  obtain ⟨c0, hc0⟩ : ∃ c0 : F, c0 = c ^ (p ^ n) := ⟨_, rfl⟩
  have hc0W : c0 ∈ W := by
    rw [hc0, ← hn]
    exact W.pow_index_mem c
  have hpow : ∀ j : ℕ, 0 < j → c0 ^ j ≠ 1 := by
    intro j hj h
    rw [hc0, ← pow_mul] at h
    exact hM.1 (surfaceGroupTorsionFree_holds p F g a b hP hS c _
      (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos n) hj) h)
  have hc0C : ∀ j : ℕ, c0 ^ j ∈ Cyc c := fun j => by
    rw [hc0]
    exact (Cyc c).pow_mem ((Cyc c).pow_mem (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self c) _) _
  have hfree : ∀ x : F, x ∉ Cyc c → ∀ j : ℕ, 0 < j → x⁻¹ * c0 ^ j * x ∉ Cyc c := by
    intro x hx j hj h
    have h1 : c0 ^ j ∈ Cyc (x * c * x⁻¹) := (mem_cyc_conj_iff₂ x c _).2 h
    have h2 : c0 ^ j ∈ Cyc c ⊓ Cyc (x * c * x⁻¹) := ⟨hc0C j, h1⟩
    rw [maximalProcyclicMalnormal_holds p F g a b hP hS c x hM hx] at h2
    exact hpow j hj (Subgroup.mem_bot.1 h2)
  have hkill : ∀ f : locallyConstantModP p (F ⧸ Cyc c), f (QuotientGroup.mk 1) = 0 → ν f = 0 := by
    intro f hf
    refine invariantFunctional_vanishing_holds F hP (F ⧸ Cyc c) c0 {QuotientGroup.mk 1} ?_ ν ?_ f ?_
    · intro x hx j hj hfix
      induction x using QuotientGroup.induction_on with
      | H x =>
        have hxC : x ∉ Cyc c := fun h => hx (by
          rw [Set.mem_singleton_iff]
          exact QuotientGroup.eq.2 (by simpa using h))
        have hfix' : (QuotientGroup.mk (c0 ^ j * x) : F ⧸ Cyc c) = QuotientGroup.mk x := hfix
        have h3 := QuotientGroup.eq.1 hfix'.symm
        rw [← mul_assoc] at h3
        exact hfree x hxC j hj h3
    · intro f f' hff
      have e : f' = LocallyConstant.comap (smulContinuousMap c0) f := by
        ext x
        exact hff x
      rw [e, ← measureTranslate_apply, hν c0 hc0W]
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact hf
  have hval : ∀ f : locallyConstantModP p (F ⧸ Cyc c), ν f = f (QuotientGroup.mk 1) * ν 1 := by
    intro f
    have h4 := hkill (f - f (QuotientGroup.mk 1) • 1) (by
      simp only [LocallyConstant.coe_sub, LocallyConstant.coe_smul, LocallyConstant.coe_one,
        Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul] at h4
    exact sub_eq_zero.1 h4
  have hg0W : t * c0 * t⁻¹ ∈ W := hWn.conj_mem c0 hc0W t
  have hg0C : t * c0 * t⁻¹ ∉ Cyc c := by
    intro h
    have h1 : t * c0 * t⁻¹ ∈ Cyc (t * c * t⁻¹) := conj_mem_cyc_conj₅ t (by simpa using hc0C 1)
    have h2 : t * c0 * t⁻¹ ∈ Cyc c ⊓ Cyc (t * c * t⁻¹) := ⟨h, h1⟩
    rw [maximalProcyclicMalnormal_holds p F g a b hP hS c t hM ht] at h2
    have h3 : c0 = 1 := conj_eq_one_iff.1 (Subgroup.mem_bot.1 h2)
    exact hpow 1 one_pos (by simpa using h3)
  have hne : (QuotientGroup.mk 1 : F ⧸ Cyc c) ≠ QuotientGroup.mk (t * c0 * t⁻¹) := fun h =>
    hg0C (by simpa using QuotientGroup.eq.1 h)
  obtain ⟨S, hSc, h1S, h2S⟩ := bi_sep (Cyc c) hcl _ _ hne
  have e1 : ν (LocallyConstant.charFn (ZMod p) hSc) = ν 1 := by
    rw [hval, LocallyConstant.coe_charFn, Set.indicator_of_mem h1S]
    simp
  have e2 : ν (LocallyConstant.comap (smulContinuousMap (t * c0 * t⁻¹)) (LocallyConstant.charFn (ZMod p) hSc)) = 0 := by
    rw [hval]
    have e : LocallyConstant.comap (smulContinuousMap (t * c0 * t⁻¹)) (LocallyConstant.charFn (ZMod p) hSc)
        (QuotientGroup.mk 1 : F ⧸ Cyc c) =
        LocallyConstant.charFn (ZMod p) hSc (QuotientGroup.mk (t * c0 * t⁻¹ * 1) : F ⧸ Cyc c) := rfl
    rw [e, mul_one, LocallyConstant.coe_charFn, Set.indicator_of_notMem h2S, zero_mul]
  have e3 : ν (LocallyConstant.comap (smulContinuousMap (t * c0 * t⁻¹)) (LocallyConstant.charFn (ZMod p) hSc)) =
      ν (LocallyConstant.charFn (ZMod p) hSc) := by
    rw [← measureTranslate_apply, hν _ hg0W]
  have h10 : ν 1 = 0 := by rw [← e1, ← e3, e2]
  ext f
  rw [hval f, h10, mul_zero]
  rfl

theorem measure_part_eq_zero_of_openNormal_invariant (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    {k : ℕ} (c : Fin k → F) (s : Fin k) (hM : MaxCyc (c s)) (t : F) (ht : t ∉ Cyc (c s))
    (W : Subgroup F) (hWn : W.Normal) (hWo : IsOpen (W : Set F)) (μ : measureModP p (procyclicCosetSpace c))
    (hμ : ∀ w ∈ W, measureSmul p w μ = μ) : measureOrbitPart p c s μ = 0 := by
  rw [measureProj_eq_push_res, measure_quotient_eq_zero_of_openNormal_invariant p g a b hP hS (c s) hM t ht W hWn hWo (edgeMeasureRestrict p c s μ)
    (fun w hw => by rw [← measureRes_measureSmul, hμ w hw])]
  rfl
end
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
