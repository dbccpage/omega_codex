import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.ProductSplitting

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def locallyConstantStoneWeierstrass : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (S : Set (locallyConstantModP p X)),
    (1 : locallyConstantModP p X) ∈ S → (∀ f h, f ∈ S → h ∈ S → f + h ∈ S) → (∀ f h, f ∈ S → h ∈ S → f * h ∈ S) →
    (∀ (s : ZMod p) f, f ∈ S → s • f ∈ S) → (∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y) → ∀ f, f ∈ S

section defs
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)

def edgeOrbitConst (y : Fin k → ZMod p) : locallyConstantModP p (procyclicCosetSpace c) where
  toFun e := y e.1
  isLocallyConstant :=
    (IsLocallyConstant.of_discrete (fun j : Fin k => y j)).comp_continuous
      (continuous_sigma fun _ => continuous_const)
end defs

theorem measureSmul_one {F X : Type} [Group F] [TopologicalSpace X] [MulAction F X] [ContinuousConstSMul F X]
    (μ : measureModP p X) : measureSmul p (1 : F) μ = μ := by
  ext f
  show μ (LocallyConstant.comap (smulContinuousMap (1 : F)) f) = μ f
  congr 1
  ext e
  simp [LocallyConstant.coe_comap, smulContinuousMap]

theorem crossed_map_one_eq_zero {F X : Type} [Group F] [TopologicalSpace F] [TopologicalSpace X] [MulAction F X]
    [ContinuousConstSMul F X] (u : F → measureModP p X) (hu : isCrossedMeasureMap p u) : u 1 = 0 := by
  have h := hu.1 1 1
  rw [mul_one, measureSmul_one] at h
  have h2 : u 1 + u 1 = u 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

section main
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {k : ℕ}
  {c : Fin k → F} {d : F → measureModP p (procyclicCosetSpace c)} {μ : Fin k → measureModP p (procyclicCosetSpace c)}
  (hd : isCrossedMeasureMap p d) (hμ : isCoboundaryOnEdgeStabilisers p c d μ)

theorem evalAtTranslatedShiftedBase_one₂ (hd0 : isCrossedMeasureMap p d) (a : affineFunctionSpace p c) (i : Fin k) :
    evalAtTranslatedShiftedBase p c d μ a 1 i = evalAtShiftedBase p c μ a i := by
  simp only [evalAtTranslatedShiftedBase, evalAtShiftedBase, crossed_map_one_eq_zero p d hd0, measureSmul_one, zero_add]

def edgeCharacter (y : Fin k → ZMod p) (e : procyclicCosetSpace c) (a : affineFunctionSpace p c) : ZMod p :=
  edgeShiftedAffineValue p hd hμ a e + y e.1 * a.2 e

theorem treeCharacter_actA (y : Fin k → ZMod p) (e : procyclicCosetSpace c) (x : F) (a : affineFunctionSpace p c) :
    edgeCharacter p hd hμ y e (affineFunctionAction p c d x a) = edgeCharacter p hd hμ y (x⁻¹ • e) a := by
  unfold edgeCharacter
  rw [oA_actA]
  rfl

theorem treeCharacter_actA_inv (y : Fin k → ZMod p) (x : F) (e : procyclicCosetSpace c) :
    (fun a => edgeCharacter p hd hμ y e (affineFunctionAction p c d x⁻¹ a)) = edgeCharacter p hd hμ y (x • e) := by
  funext a
  rw [treeCharacter_actA, inv_inv]

theorem treeCharacter_mul {mul : affineFunctionSpace p c → affineFunctionSpace p c → affineFunctionSpace p c} {ν κ : Fin k → ZMod p}
    (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ) (y : Fin k → ZMod p)
    (hy : ∀ i, y i ^ 2 - (1 + ν i) * y i - κ i = 0) (e : procyclicCosetSpace c) (a b : affineFunctionSpace p c) :
    edgeCharacter p hd hμ y e (mul a b) = edgeCharacter p hd hμ y e a * edgeCharacter p hd hμ y e b := by
  have base : ∀ i a b, edgeCharacter p hd hμ y (baseEdge c i) (mul a b) =
      edgeCharacter p hd hμ y (baseEdge c i) a * edgeCharacter p hd hμ y (baseEdge c i) b := by
    intro i a b
    have h1 := hq i a b
    have h2 := hs.2.2.2.2.2 a b i 1
    have ev : ∀ a', edgeShiftedAffineValue p hd hμ a' (baseEdge c i) = evalAtShiftedBase p c μ a' i := fun a' => by
      have := oA_smul_baseEdge p hd hμ a' i 1
      rw [one_smul, evalAtTranslatedShiftedBase_one₂ p hd] at this
      exact this
    rw [one_smul, evalAtTranslatedShiftedBase_one₂ p hd, evalAtTranslatedShiftedBase_one₂ p hd] at h2
    unfold edgeCharacter
    rw [ev, ev, ev]
    show evalAtShiftedBase p c μ (mul a b) i + y i * (mul a b).2 (baseEdge c i) =
      (evalAtShiftedBase p c μ a i + y i * a.2 (baseEdge c i)) * (evalAtShiftedBase p c μ b i + y i * b.2 (baseEdge c i))
    rw [h2]
    linear_combination h1 + (-(a.2 (baseEdge c i) * b.2 (baseEdge c i))) * hy i
  obtain ⟨x, i, rfl⟩ : ∃ (x : F) (i : Fin k), e = x • baseEdge c i := ⟨_, _, edge_eq_out_smul_baseEdge c e⟩
  have hc : ∀ a', edgeCharacter p hd hμ y (x • baseEdge c i) a' =
      edgeCharacter p hd hμ y (baseEdge c i) (affineFunctionAction p c d x⁻¹ a') := fun a' => by
    rw [treeCharacter_actA, inv_inv]
  rw [hc, hc, hc, hs.2.2.2.2.1, base]

theorem continuous_treeCharacter (y : Fin k → ZMod p) : Continuous (edgeCharacter p hd hμ y) := by
  apply continuous_pi
  intro a
  have : (fun e => edgeCharacter p hd hμ y e a) = ⇑(edgeShiftedAffineValue p hd hμ a + edgeOrbitConst p c y * a.2) := by
    funext e
    rfl
  rw [this]
  exact LocallyConstant.continuous _

def characterVertexSet (y y' : Fin k → ZMod p) : Set (affineFunctionSpace p c → ZMod p) :=
  Set.range (edgeCharacter p hd hμ y) ∪ Set.range (edgeCharacter p hd hμ y')

abbrev characterVertex (y y' : Fin k → ZMod p) : Type := ↥(characterVertexSet p hd hμ y y')

def characterOriginVertex (y y' : Fin k → ZMod p) (e : procyclicCosetSpace c) : characterVertex p hd hμ y y' :=
  ⟨edgeCharacter p hd hμ y e, Or.inl ⟨e, rfl⟩⟩

def characterTerminalVertex (y y' : Fin k → ZMod p) (e : procyclicCosetSpace c) : characterVertex p hd hμ y y' :=
  ⟨edgeCharacter p hd hμ y' e, Or.inr ⟨e, rfl⟩⟩

instance instCompactSpaceCharacterVertex (y y' : Fin k → ZMod p) : CompactSpace (characterVertex p hd hμ y y') :=
  isCompact_iff_compactSpace.1
    ((isCompact_range (continuous_treeCharacter p hd hμ y)).union (isCompact_range (continuous_treeCharacter p hd hμ y')))

instance instSMulCharacterVertex (y y' : Fin k → ZMod p) : SMul F (characterVertex p hd hμ y y') :=
  ⟨fun x v => ⟨fun a => v.1 (affineFunctionAction p c d x⁻¹ a), by
    obtain ⟨v, hv⟩ := v
    rcases hv with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact Or.inl ⟨x • e, (treeCharacter_actA_inv p hd hμ y x e).symm⟩
    · exact Or.inr ⟨x • e, (treeCharacter_actA_inv p hd hμ y' x e).symm⟩⟩⟩

theorem characterVertex_smul_val (y y' : Fin k → ZMod p) (x : F) (v : characterVertex p hd hμ y y') (a : affineFunctionSpace p c) :
    (x • v).1 a = v.1 (affineFunctionAction p c d x⁻¹ a) := rfl

instance instMulActionCharacterVertex (y y' : Fin k → ZMod p) : MulAction F (characterVertex p hd hμ y y') where
  one_smul v := by
    obtain ⟨v, hv⟩ := v
    apply Subtype.ext
    funext a
    rw [characterVertex_smul_val]
    rcases hv with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp only [treeCharacter_actA, inv_inv, one_smul]
  mul_smul x x' v := by
    obtain ⟨v, hv⟩ := v
    apply Subtype.ext
    funext a
    rw [characterVertex_smul_val, characterVertex_smul_val, characterVertex_smul_val]
    rcases hv with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp only [treeCharacter_actA, inv_inv, mul_smul]

instance instContinuousSMulCharacterVertex (y y' : Fin k → ZMod p) : ContinuousSMul F (characterVertex p hd hμ y y') := by
  constructor
  apply continuous_induced_rng.2
  apply continuous_pi
  intro a
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, v₀⟩
  have hev : ∀ᶠ x in nhds x₀, affineFunctionAction p c d x⁻¹ a = affineFunctionAction p c d x₀⁻¹ a := by
    have e1 := (IsLocallyConstant.iff_eventually_eq _).1 (hd.2 a.2) x₀
    filter_upwards [e1, comap_ev p a.2 x₀] with x h1 h2
    simp only [affineFunctionAction, inv_inv, h1, h2]
  have hev2 : ∀ᶠ z in nhds (x₀, v₀), (fun z : F × characterVertex p hd hμ y y' => z.2.1 (affineFunctionAction p c d x₀⁻¹ a)) z =
      (fun z : F × characterVertex p hd hμ y y' => (z.1 • z.2).1 a) z := by
    filter_upwards [(continuous_fst.tendsto (x₀, v₀)).eventually hev] with z hz
    show z.2.1 (affineFunctionAction p c d x₀⁻¹ a) = z.2.1 (affineFunctionAction p c d z.1⁻¹ a)
    rw [hz]
  exact ContinuousAt.congr
    ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)).continuousAt hev2
end main

def charactersFormTree : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ d μ mul ν κ (y y' : Fin k → ZMod p) (hd : cocyclePartsSpanCrossedMaps p c d) (hμ : isCoboundaryOnEdgeStabilisers p c d μ),
    isEquivariantProduct p c d μ mul ν → hasQuadraticDefect p c μ mul κ → (∀ i, y i ≠ y' i ∧
      y i ^ 2 - (1 + ν i) * y i - κ i = 0 ∧ y' i ^ 2 - (1 + ν i) * y' i - κ i = 0) →
    isProfiniteTreeModP p c (characterVertex p hd.1 hμ y y') (characterOriginVertex p hd.1 hμ y y') (characterTerminalVertex p hd.1 hμ y y')

def characterTreeReduced : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ d μ mul ν κ (y y' : Fin k → ZMod p) (hd : cocyclePartsSpanCrossedMaps p c d) (hμ : isCoboundaryOnEdgeStabilisers p c d μ),
    isEquivariantProduct p c d μ mul ν → hasQuadraticDefect p c μ mul κ → (∀ i, y i ≠ y' i ∧
      y i ^ 2 - (1 + ν i) * y i - κ i = 0 ∧ y' i ^ 2 - (1 + ν i) * y' i - κ i = 0) →
    isReducedTree c (characterVertex p hd.1 hμ y y') (characterOriginVertex p hd.1 hμ y y') (characterTerminalVertex p hd.1 hμ y y')

theorem characterTree_of_charactersFormTree_of_reduced (htc : charactersFormTree p) (hred : characterTreeReduced p) : charactersFormReducedTree p := by
  intro F _ _ _ _ _ _ g a b k c H d μ mul ν κ y y' hd hμ hs hq hr
  exact ⟨characterVertex p hd.1 hμ y y', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, characterOriginVertex p hd.1 hμ y y', characterTerminalVertex p hd.1 hμ y y',
    htc F g a b k c H d μ mul ν κ y y' hd hμ hs hq hr, hred F g a b k c H d μ mul ν κ y y' hd hμ hs hq hr⟩
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
