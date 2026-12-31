import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.GenusZeroConverse
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SectionChangeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.SurfaceSystem

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb NoStableNoncuspidalProcyclic HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_end (hS : CurveUniqueness p) (hF : FixedElementsStatement p) (hL : LevelStatement p) (hR : RiemannHurwitzFormula p) (hE : FullTowerIsCurveTower p) :
    CurveOfOpenAndPoints p := by
  intro X A hO hP
  obtain ⟨T, hT, hTw⟩ := closedSurfaceTowers_E83 p X A hO (hS X A hP)
  have hD : T.D = ⊤ := eq_top_iff.2 fun d _ => show _ ∈ T.E from hT ▸ Subgroup.mem_top _
  obtain ⟨N, hN, -, hN2⟩ := hF X A T hTw (show IsOpen (T.D : Set X.F) by rw [hD]; exact isOpen_univ)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hN N.one_mem
  have hVo : IsOpen (V.toSubgroup : Set X.F) := V.isOpen
  have := (closedSurfaceTowers_Gal p X A T.toPre0 ⊤ isOpen_univ).1
  have := (closedSurfaceTowers_Gal p X A T.toPre0 V.toSubgroup hVo).1
  obtain ⟨m, w, Ω, _, _, _, _, θ, Y, hs, hθ, hY, hZ⟩ := hP V.toSubgroup hVo inferInstance
  choose g hg using fun j => ((closedSurfaceTowers_Om p X A T V.toSubgroup hVo).1 (w j) (hs.1 j)).1.exists
  have h1 := (hL X A T V.toSubgroup m w Ω θ Y g hVo (hD ▸ le_top) (hN2 _ hVo inferInstance hV) hs hθ hY hg
    fun io => hZ T g io hg).1
  have h2 := hR X A T V.toSubgroup hVo
  rw [h1, hD, top_inf_eq, Subgroup.relIndex_top_right, gV] at h2
  have h3 : V.toSubgroup.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen V.toSubgroup hVo
    exact Subgroup.index_ne_zero_of_finite
  have h4 := X.hyp.2.1.1
  refine hE X A T hT ?_
  push_cast [Nat.cast_sub (show 1 ≤ X.g by omega)] at h2
  have h5 : (X.g : ℤ) - 1 = (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) : ℤ) - 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.2 h3 : (V.toSubgroup.index : ℤ) ≠ 0) (by linarith)
  omega

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup F)}

def as_base (h1 : GalHypS p H0 F ρ) (h2 : SurfSys p ⊤ g a b) (h3 : CurveSurfaceGroup.Act p ρ1 ρ) (h4 : H2G p ρ1 a b)
    (h5 : OnlyWeightsZeroOne p ρ) : Base p where
  H0 := H0
  F := F
  ρ := ρ
  g := g
  α := a
  β := b
  hyp := ⟨h1, h2, fun σ l l' hl hl' => by
    rw [← h3.2.2.2 σ ⟨_, (h3.2.2.1 σ).1 σ.2⟩ rfl]
    exact h4 _ l l' hl hl'⟩
  w01 := h5

theorem as_fg (hP : ProP p F) (h2 : SurfSys p ⊤ g a b) :
    ∃ S : Finset F, (Subgroup.closure (S : Set F)).topologicalClosure = ⊤ := by
  classical
  refine ⟨Finset.univ.image fun i => ((Sum.elim a b i : (⊤ : Subgroup F)) : F), ?_⟩
  set H := (Subgroup.closure ((Finset.univ.image fun i => ((Sum.elim a b i : (⊤ : Subgroup F)) : F) : Finset F) : Set F)).topologicalClosure
    with hH
  have haH : ∀ i, ((Sum.elim a b i : (⊤ : Subgroup F)) : F) ∈ H := fun i =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z, z ∉ H := by
    by_contra hc
    push_neg at hc
    exact hne (eq_top_iff.2 fun z _ => hc z)
  have hU : IsOpen {w : F | z * w ∉ H} :=
    (Subgroup.isClosed_topologicalClosure _).isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU (by simpa using hz)
  let K : Subgroup F := N.toSubgroup
  have hKo : IsOpen (K : Set F) := N.isOpen'
  have hKn : K.Normal := N.isNormal'
  obtain ⟨k, hk⟩ := hP K hKo hKn
  have hidx : K.index ≠ 0 := by rw [hk]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : K.FiniteIndex := ⟨hidx⟩
  have hQ : IsPGroup p (F ⧸ K) := IsPGroup.of_card (n := k) (by rw [← hk]; rfl)
  let M : Subgroup (F ⧸ K) := H.map (QuotientGroup.mk' K)
  have hM : M ≠ ⊤ := by
    intro hMt
    have hzM : QuotientGroup.mk' K z ∈ M := hMt ▸ Subgroup.mem_top _
    obtain ⟨y, hy, hyz⟩ := hzM
    have h1 : y⁻¹ * z ∈ K := QuotientGroup.eq.1 hyz
    have h2 : z⁻¹ * y ∈ K := by simpa using K.inv_mem h1
    have h3 := hN h2
    simp only [Set.mem_setOf_eq, mul_inv_cancel_left] at h3
    exact h3 hy
  obtain ⟨χ, hχ1, hχ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ge_char p (F ⧸ K) hQ M hM
  let t1 : (⊤ : Subgroup F) →* Multiplicative (ZMod p) :=
    (χ.comp (QuotientGroup.mk' K)).comp (⊤ : Subgroup F).subtype
  have lc0 : IsLocallyConstant (χ.comp (QuotientGroup.mk' K)) :=
    AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.isLocallyConstant_of_open_le_ker _ K hKo fun w hw => by
      show χ (QuotientGroup.mk' K w) = 1
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff w).2 hw, map_one]
  have e : t1 = 1 := AbsoluteGrothendieck.SecondMomentModules.Mod.r1s_ext p h2 (AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups.isPGroup_multiplicative_zmod₇ p)
    (lc0.comp_continuous continuous_subtype_val) (IsLocallyConstant.const 1)
    (fun i => hχ _ ⟨_, haH (Sum.inl i), rfl⟩) fun i => hχ _ ⟨_, haH (Sum.inr i), rfl⟩
  apply hχ1
  ext q
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e ⟨q, Subgroup.mem_top q⟩)

def as_arith (h1 : GalHypS p H0 F ρ) (h2 : SurfSys p ⊤ g a b) (h3 : CurveSurfaceGroup.Act p ρ1 ρ) (h4 : H2G p ρ1 a b)
    (h5 : OnlyWeightsZeroOne p ρ) : Arith (as_base h1 h2 h3 h4 h5) where
  G1 := G1
  G1_open := h3.1
  ρ1 := ρ1
  cont := h3.2.1
  mem := h3.2.2.1
  res := h3.2.2.2
  marked := h4
  ht := AbsoluteGrothendieck.PuncturedLineInertia.langFixedVectorBasis_holds p G1 H0 F ρ1 ρ h3 (as_fg h1.2.2.1 h2) h1.2.2.2.2.2
end

theorem as_lc (hN : NoNodeRestrictsToInertia p) (hE : CurveOfOpenAndPoints p) (hT : TowerProperty p) (hO : TowerGroupOpen p) (hP : ClassPointsExist p) :
    LocalTheoremCompleteCurves p := by
  intro G1 H0 F _ _ _ _ _ _ ρ1 ρ g a b h1 h2 h3 h4 h5 h6 h7
  have hns := hN _ (as_arith h1 h2 h3 h4 h5) h7
  obtain ⟨T, hT⟩ := hT _ (as_arith h1 h2 h3 h4 h5) h6 hns
  exact hE _ (as_arith h1 h2 h3 h4 h5) ⟨T, hT, hO _ _ T hT⟩ (hP _ _ h6 hns)

theorem as_lcs (hN : NoNodeRestrictsToInertia p) (hE : CurveOfOpenAndPoints p) (hW : Tw_Cut p) (hF : ChangeOfSection p) (hT : TowerProperty p)
    (hO : TowerGroupOpen p) (hP : ClassPointsExist p) : LocalTheoremAnySection p := by
  intro G1 H0 F _ _ _ _ _ _ ρ1 ρ g a b h1 h2 h3 h4 h5 ⟨G3, H3, ρ3, ρ', k1, k2, k3, k4⟩ h7
  obtain ⟨l1, l2, l3, l4⟩ := hW G1 H0 F ρ1 ρ g a b G3 H3 ρ3 ρ' h1 h3 h4 h5 k1 k2 k3
  have hns := hN _ (as_arith l1 h2 k2 l2 l3) (l4 h7)
  obtain ⟨T, hT⟩ := hT _ (as_arith l1 h2 k2 l2 l3) k4 hns
  obtain ⟨m1, m2⟩ := hF _ _ (as_arith l1 h2 k2 l2 l3) (as_arith h1 h2 h3 h4 h5) (MulEquiv.refl F) continuous_id
    ⟨⊤, isOpen_univ, fun τ τ' _ e => k3 τ τ' (by simpa using e.symm)⟩
  exact hE _ (as_arith h1 h2 h3 h4 h5) (m1 ⟨T, hT, hO _ _ T hT⟩) (m2 (hP _ _ k4 hns))

theorem as_iff (hL : LocalTheoremAnySection p) (hC : LocalTheoremConverse p) : LocalTheoremEquivalence p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g a b hP hS hA hN
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => hL G1 H0 F ρ1 ρ g a b ⟨hp, ?_, hP, ⟨g, a, b, hS⟩, ?_, h1⟩ hS hA h3 h2 h4 hN,
    fun h => ?_⟩
  · have e : (H0 : Set (padicInertiaSubgroup p)) = Subtype.val ⁻¹' (G1 : Set (padicAbsGaloisGroup p)) := Set.ext hA.2.2.1
    rw [e]
    exact hA.1.preimage continuous_subtype_val
  · have e : (fun q : H0 × F => ρ q.1 q.2) = fun q : H0 × F => ρ1 ⟨_, (hA.2.2.1 q.1).1 q.1.2⟩ q.2 :=
      funext fun q => by rw [hA.2.2.2 q.1 _ rfl]
    show Continuous fun q : H0 × F => ρ q.1 q.2
    rw [e]
    exact hA.2.1.comp ((((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).subtype_mk _).prodMk
      continuous_snd)
  · obtain ⟨h1, h2, -, h4, -, h5⟩ := hC hp G1 H0 F ρ1 ρ g hS.1 hA h
    exact ⟨h1.2.2.2.2.2, h2, h5 a b hS, h4⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition
