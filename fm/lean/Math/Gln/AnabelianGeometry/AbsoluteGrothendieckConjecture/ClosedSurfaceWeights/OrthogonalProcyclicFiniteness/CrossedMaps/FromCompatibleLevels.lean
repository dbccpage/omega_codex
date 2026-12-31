import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.LevelHomomorphismLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.NonzeroClassStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.LevelAssemblyStatement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantFunctionalVanishing Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section main
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem crossed_sub_smul {X : Type} [TopologicalSpace X] [MulAction F X] [ContinuousConstSMul F X]
    {u d : F → measureModP p X} (hu : isCrossedMeasureMap p u) (hd : isCrossedMeasureMap p d) (s : ZMod p) :
    isCrossedMeasureMap p (fun x => u x - s • d x) := by
  refine ⟨fun x y => ?_, fun f => ?_⟩
  · have e : measureSmul p x (u y - s • d y) = measureSmul p x (u y) - s • measureSmul p x (d y) := by
      ext f; rfl
    show u (x * y) - s • d (x * y) = (u x - s • d x) + measureSmul p x (u y - s • d y)
    rw [hu.1, hd.1, e, smul_add]
    abel
  · have e : (fun g => (u g - s • d g) f) = fun g => u g f - s * d g f := by
      funext g; rfl
    show IsLocallyConstant fun g => (u g - s • d g) f
    rw [e]
    exact (hu.2 f).sub ((hd.2 f).comp (fun t => s * t))

theorem apply_levelIndicator_eq_of_levelPullback {C U : Subgroup F} (hU : IsOpen (U : Set F)) (hCU : C ≤ U)
    {d : F → measureModP p (F ⧸ C)} {wU : F → F ⧸ U → ZMod p}
    (h : ∀ (g : F) (φ : F ⧸ U → ZMod p), d g (cosetFunctionPullback p hU hCU φ) = ∑ᶠ q, φ q * wU g q)
    (g : F) (q0 : F ⧸ U) : d g (cosetIndicatorOnQuotient p hU hCU q0) = wU g q0 := by
  classical
  unfold cosetIndicatorOnQuotient
  rw [h, finsum_eq_single _ q0]
  · simp
  · intro q hq
    simp [hq]

theorem levelHom_eq_zero_of_le [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {C U U0 : Subgroup F}
    (w : F → measureModP p (F ⧸ C)) (hw : isCrossedMeasureMap p w) (hU : IsOpen (U : Set F)) (hCU : C ≤ U)
    (hU0 : IsOpen (U0 : Set F)) (hC0 : C ≤ U0) (hUU0 : U ≤ U0)
    (h0 : ∀ h ∈ U, w h (cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U)) = 0) :
    ∀ h ∈ U0, w h (cosetIndicatorOnQuotient p hU0 hC0 ((1 : F) : F ⧸ U0)) = 0 := by
  classical
  have : (U.subgroupOf U0).FiniteIndex := by
    obtain ⟨i⟩ := nonempty_fintype_quotient_subgroupOf (U := U0) hU
    exact Subgroup.finiteIndex_of_finite_quotient
  have hsh := shapiroForMeasures_holds p F C w hw U0 U hUU0 hU hCU (cosetIndicatorOnQuotient p hU0 hC0 ((1 : F) : F ⧸ U0))
    (cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U)) (levelIndicator_one_apply p hU0 hC0) (levelIndicator_one_apply p hU hCU)
  intro h hh
  rw [hsh.2 1 (fun x => by
    rw [MonoidHom.one_apply, toAdd_one, h0 _ (Subgroup.mem_subgroupOf.1 x.2)]) ⟨h, hh⟩]
  rw [MonoidHom.transfer_def (1 : U.subgroupOf U0 →* Multiplicative (ZMod p)) default]
  simp [Subgroup.leftTransversals.diff]

theorem crossedMapsSingleClass_of_compatibleLevels (hsel : compatibleLevelsNonzeroClass p) (hasm : compatibleLevelsAssemble p) : crossedMapsSingleClass p := by
  intro F _ _ _ _ _ _ g a b c hP hS hmax
  classical
  have hSF : Surf p (⊤ : Subgroup F) := ⟨g, a, b, hS⟩
  obtain ⟨U0, hU0, hC0, hχ⟩ := frattini_exists_open_hom_ne_zero_at_generator p hP hmax.1
  obtain ⟨w, hwc, hwp, h0, hh0, hw0⟩ := hsel F hP hSF c U0 hU0 hC0 hχ
  obtain ⟨d, hd, hdw⟩ := hasm F (Cyc c) U0 hU0 hC0 w hwc hwp
  set f0 := cosetIndicatorOnQuotient p hU0 hC0 ((1 : F) : F ⧸ U0) with hf0
  have hdf0 : d h0 f0 ≠ 0 := by
    rw [hf0, apply_levelIndicator_eq_of_levelPullback p hU0 hC0 (hdw U0 hU0 hC0 le_rfl)]
    exact hw0
  have hne : ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (hCU : Cyc c ≤ U), U ≤ U0 →
      ∃ z ∈ U, d z (cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U)) ≠ 0 := by
    intro U hU hCU hUU0
    by_contra hcon
    push_neg at hcon
    exact hdf0 (levelHom_eq_zero_of_le p d hd hU hCU hU0 hC0 hUU0 hcon h0 hh0)
  refine ⟨d, hd, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    apply hdf0
    rw [hm]
    show m f0 - m (LocallyConstant.comap (smulContinuousMap (X := F ⧸ Cyc c) h0) f0) = 0
    rw [hf0, comap_levelIndicator]
    have e : h0⁻¹ • ((1 : F) : F ⧸ U0) = ((1 : F) : F ⧸ U0) := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      exact quotient_mk_eq_mk_one_iff_mem.2 (U0.inv_mem hh0)
    rw [e, sub_self]
  · intro u hu
    have hprop : ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (hCU : Cyc c ≤ U), U ≤ U0 →
        ∃ s : ZMod p, ∀ h ∈ U, u h (cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U)) =
          s * d h (cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U)) := by
      intro U hU hCU hUU0
      obtain ⟨z, hz, hzne⟩ := hne U hU hCU hUU0
      exact levelHom_proportional_of_crossed p hP hSF c U hU hCU u d hu hd hz hzne
    obtain ⟨s, hs⟩ := hprop U0 hU0 hC0 le_rfl
    have hv : isCrossedMeasureMap p (fun x => u x - s • d x) := crossed_sub_smul p hu hd s
    have hvU : ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (hCU : Cyc c ≤ U), U ≤ U0 →
        ∀ h ∈ U, (u h - s • d h) (cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U)) = 0 := by
      intro U hU hCU hUU0
      obtain ⟨sU, hsU⟩ := hprop U hU hCU hUU0
      have h1 : ∀ h ∈ U, (u h - sU • d h) (cosetIndicatorOnQuotient p hU hCU ((1 : F) : F ⧸ U)) = 0 := by
        intro h hh
        rw [LinearMap.sub_apply, LinearMap.smul_apply, hsU h hh, smul_eq_mul, sub_self]
      have h2 := levelHom_eq_zero_of_le p (fun x => u x - sU • d x) (crossed_sub_smul p hu hd sU) hU hCU hU0 hC0
        hUU0 h1 h0 hh0
      have e2 : u h0 f0 = sU * d h0 f0 := by
        have := h2
        rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
        linear_combination this
      have e1 : u h0 f0 = s * d h0 f0 := hs h0 hh0
      have hss : sU = s := by
        have hm : (sU - s) * d h0 f0 = 0 := by linear_combination e1 - e2
        rcases mul_eq_zero.1 hm with h | h
        · linear_combination h
        · exact absurd h hdf0
      intro h hh
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hsU h hh, smul_eq_mul, hss, sub_self]
    obtain ⟨m, hm⟩ := coboundary_of_forall_level_coboundary p (fun x => u x - s • d x) U0 hU0 hC0
      (fun U hU hCU hUU0 => level_coboundary_of_hom_eq_zero p hU hCU hv (hvU U hU hCU hUU0))
    refine ⟨s, m, fun x => ?_⟩
    have e := hm x
    rw [← e]
    abel
end main
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
