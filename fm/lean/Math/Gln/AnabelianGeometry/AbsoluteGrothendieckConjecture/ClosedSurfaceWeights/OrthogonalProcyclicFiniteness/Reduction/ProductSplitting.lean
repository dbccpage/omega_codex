import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.QuadraticDefect
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.SingleClassCrossedMaps

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section defs
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)

def edgeOneAddOrbitConst (ν : Fin k → ZMod p) : locallyConstantModP p (procyclicCosetSpace c) where
  toFun e := 1 + ν e.1
  isLocallyConstant :=
    (IsLocallyConstant.of_discrete (fun j : Fin k => 1 + ν j)).comp_continuous
      (continuous_sigma fun _ => continuous_const)
end defs

def existsSymmetricSplittingForm : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F),
    orthogonalProcyclicHypotheses p g a b c → ∀ d μ, cocyclePartsSpanCrossedMaps p c d → isCoboundaryOnEdgeStabilisers p c d μ →
    ∀ o : locallyConstantModP p (procyclicCosetSpace c) → locallyConstantModP p (procyclicCosetSpace c),
      (∀ f i (x : F), o f (x • baseEdge c i) = (d x + measureSmul p x (μ i)) f) →
    ∃ (n : locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] ZMod p) (ν : Fin k → ZMod p),
      (∀ f h, n f h = n h f) ∧
      ∀ (x : F) f h, n (LocallyConstant.comap (smulContinuousMap x) f) (LocallyConstant.comap (smulContinuousMap x) h) -
          n f h = d x (o f * h + f * o h + edgeOneAddOrbitConst p c ν * f * h) - d x f * d x h

section glue
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)

theorem measureSmul_mul {X : Type} [TopologicalSpace X] [MulAction F X] [ContinuousConstSMul F X]
    (x y : F) (μ : measureModP p X) : measureSmul p (x * y) μ = measureSmul p x (measureSmul p y μ) := by
  ext f
  show μ (LocallyConstant.comap (smulContinuousMap (x * y)) f) =
    μ (LocallyConstant.comap (smulContinuousMap y) (LocallyConstant.comap (smulContinuousMap x) f))
  congr 1
  ext e
  simp [LocallyConstant.coe_comap, smulContinuousMap, mul_smul]

theorem edge_eq_out_smul_baseEdge (e : procyclicCosetSpace c) : e = (Quotient.out e.2) • baseEdge c e.1 := by
  obtain ⟨i, q⟩ := e
  show (⟨i, q⟩ : procyclicCosetSpace c) = ⟨i, (Quotient.out q) • (QuotientGroup.mk 1 : F ⧸ Cyc (c i))⟩
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.out_eq']

theorem locallyConstant_ext_smul_baseEdge (f f' : locallyConstantModP p (procyclicCosetSpace c)) (h : ∀ (x : F) i, f (x • baseEdge c i) = f' (x • baseEdge c i)) :
    f = f' := by
  ext e
  rw [edge_eq_out_smul_baseEdge c e]
  exact h _ _

variable {c}
variable (d : F → measureModP p (procyclicCosetSpace c)) (μ : Fin k → measureModP p (procyclicCosetSpace c))

def shiftedOrbitValue (i : Fin k) (f : locallyConstantModP p (procyclicCosetSpace c)) (x : F) : ZMod p := (d x + measureSmul p x (μ i)) f

variable {d μ}

theorem shiftedOrbitValue_mul_of_mem_cyc (hd : isCrossedMeasureMap p d) (hμ : isCoboundaryOnEdgeStabilisers p c d μ) (i : Fin k) (f : locallyConstantModP p (procyclicCosetSpace c)) (x y : F)
    (hy : y ∈ Cyc (c i)) : shiftedOrbitValue p d μ i f (x * y) = shiftedOrbitValue p d μ i f x := by
  unfold shiftedOrbitValue
  rw [hd.1 x y, measureSmul_mul, hμ i y hy, measureCoboundary]
  congr 1
  show d x + measureSmul p x (μ i - measureSmul p y (μ i)) + measureSmul p x (measureSmul p y (μ i)) = d x + measureSmul p x (μ i)
  rw [measureSmul_sub]
  abel

theorem comap_ev [CompactSpace F] (f : locallyConstantModP p (procyclicCosetSpace c)) (x₀ : F) :
    ∀ᶠ x in nhds x₀, LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) x) f =
      LocallyConstant.comap (smulContinuousMap x₀) f := by
  have h : ∀ i, ∀ᶠ x in nhds x₀, ∀ q : F ⧸ Cyc (c i), f ⟨i, x • q⟩ = f ⟨i, x₀ • q⟩ := by
    intro i
    have hlc : IsLocallyConstant fun z : F × (F ⧸ Cyc (c i)) => f ⟨i, z.1 • z.2⟩ :=
      f.isLocallyConstant.comp_continuous (continuous_sigmaMk.comp continuous_smul)
    have hlc2 : IsLocallyConstant fun q : F ⧸ Cyc (c i) => f ⟨i, x₀ • q⟩ :=
      f.isLocallyConstant.comp_continuous (continuous_sigmaMk.comp (continuous_const_smul x₀))
    have hK := (isCompact_univ (X := F ⧸ Cyc (c i))).eventually_forall_of_forall_eventually
      (x₀ := x₀) (P := fun x q => f ⟨i, x • q⟩ = f ⟨i, x₀ • q⟩) (by
        intro q _
        have e1 := (IsLocallyConstant.iff_eventually_eq _).1 hlc (x₀, q)
        have e2 := (continuous_snd.tendsto (x₀, q)).eventually
          ((IsLocallyConstant.iff_eventually_eq _).1 hlc2 q)
        filter_upwards [e1, e2] with z h1 h2
        exact h1.trans h2.symm)
    filter_upwards [hK] with x hx q using hx q (Set.mem_univ q)
  have hall := Filter.eventually_all.2 h
  filter_upwards [hall] with x hx
  ext ⟨i, q⟩
  exact hx i q

theorem isLocallyConstant_shiftedOrbitValue [CompactSpace F] (hd : isCrossedMeasureMap p d) (i : Fin k) (f : locallyConstantModP p (procyclicCosetSpace c)) :
    IsLocallyConstant (shiftedOrbitValue p d μ i f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  have e1 := (IsLocallyConstant.iff_eventually_eq _).1 (hd.2 f) x₀
  filter_upwards [e1, comap_ev p f x₀] with x h1 h2
  unfold shiftedOrbitValue
  rw [LinearMap.add_apply, LinearMap.add_apply, h1, measureSmul_apply, measureSmul_apply, h2]

def edgeShiftedValue [CompactSpace F] (hd : isCrossedMeasureMap p d) (hμ : isCoboundaryOnEdgeStabilisers p c d μ) (f : locallyConstantModP p (procyclicCosetSpace c)) :
    locallyConstantModP p (procyclicCosetSpace c) where
  toFun e := shiftedOrbitValue p d μ e.1 f (Quotient.out e.2)
  isLocallyConstant := by
    apply isLocallyConstant_of_forall_sigmaMk
    intro i s
    have hs : ((fun q : F ⧸ Cyc (c i) => shiftedOrbitValue p d μ i f (Quotient.out q)) ⁻¹' s) =
        QuotientGroup.mk '' (shiftedOrbitValue p d μ i f ⁻¹' s) := by
      ext q
      constructor
      · intro hq
        exact ⟨Quotient.out q, hq, QuotientGroup.out_eq' q⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul (Cyc (c i)) x
        show shiftedOrbitValue p d μ i f (Quotient.out (QuotientGroup.mk x : F ⧸ Cyc (c i))) ∈ s
        rw [hy, shiftedOrbitValue_mul_of_mem_cyc p hd hμ i f x y y.2]
        exact hx
    show IsOpen ((fun q : F ⧸ Cyc (c i) => shiftedOrbitValue p d μ i f (Quotient.out q)) ⁻¹' s)
    rw [hs]
    exact (QuotientGroup.isOpenMap_coe : IsOpenMap ((↑) : F → F ⧸ Cyc (c i))) _
      (isLocallyConstant_shiftedOrbitValue p hd i f s)

theorem edgeShiftedValue_smul_baseEdge [CompactSpace F] (hd : isCrossedMeasureMap p d) (hμ : isCoboundaryOnEdgeStabilisers p c d μ) (f : locallyConstantModP p (procyclicCosetSpace c))
    (i : Fin k) (x : F) : edgeShiftedValue p hd hμ f (x • baseEdge c i) = (d x + measureSmul p x (μ i)) f := by
  show shiftedOrbitValue p d μ i f (Quotient.out (x • (QuotientGroup.mk 1 : F ⧸ Cyc (c i)))) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul (Cyc (c i)) x
  rw [hy, shiftedOrbitValue_mul_of_mem_cyc p hd hμ i f x y y.2]
  rfl
end glue

section main
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {k : ℕ}
  {c : Fin k → F} {d : F → measureModP p (procyclicCosetSpace c)} {μ : Fin k → measureModP p (procyclicCosetSpace c)}
  (hd : isCrossedMeasureMap p d) (hμ : isCoboundaryOnEdgeStabilisers p c d μ)

theorem edgeShiftedValue_add (f f' : locallyConstantModP p (procyclicCosetSpace c)) :
    edgeShiftedValue p hd hμ (f + f') = edgeShiftedValue p hd hμ f + edgeShiftedValue p hd hμ f' := by
  apply locallyConstant_ext_smul_baseEdge; intro x i
  rw [LocallyConstant.add_apply, edgeShiftedValue_smul_baseEdge, edgeShiftedValue_smul_baseEdge, edgeShiftedValue_smul_baseEdge, map_add]

theorem edgeShiftedValue_smul (s : ZMod p) (f : locallyConstantModP p (procyclicCosetSpace c)) :
    edgeShiftedValue p hd hμ (s • f) = s • edgeShiftedValue p hd hμ f := by
  apply locallyConstant_ext_smul_baseEdge; intro x i
  rw [LocallyConstant.smul_apply, edgeShiftedValue_smul_baseEdge, edgeShiftedValue_smul_baseEdge, map_smul]

theorem edgeShiftedValue_zero : edgeShiftedValue p hd hμ 0 = 0 := by
  apply locallyConstant_ext_smul_baseEdge; intro x i
  rw [edgeShiftedValue_smul_baseEdge, map_zero, LocallyConstant.zero_apply]

def edgeShiftedAffineValue (a : affineFunctionSpace p c) : locallyConstantModP p (procyclicCosetSpace c) := a.1 • 1 + edgeShiftedValue p hd hμ a.2

theorem oA_smul_baseEdge (a : affineFunctionSpace p c) (i : Fin k) (x : F) :
    edgeShiftedAffineValue p hd hμ a (x • baseEdge c i) = evalAtTranslatedShiftedBase p c d μ a x i := by
  simp only [edgeShiftedAffineValue, LocallyConstant.add_apply, LocallyConstant.smul_apply, LocallyConstant.one_apply,
    edgeShiftedValue_smul_baseEdge, evalAtTranslatedShiftedBase, affineEval, smul_eq_mul]
  ring

theorem oA_add (a b : affineFunctionSpace p c) : edgeShiftedAffineValue p hd hμ (a + b) = edgeShiftedAffineValue p hd hμ a + edgeShiftedAffineValue p hd hμ b := by
  simp only [edgeShiftedAffineValue, Prod.fst_add, Prod.snd_add, edgeShiftedValue_add, add_smul]
  abel

theorem oA_smul (s : ZMod p) (a : affineFunctionSpace p c) : edgeShiftedAffineValue p hd hμ (s • a) = s • edgeShiftedAffineValue p hd hμ a := by
  simp only [edgeShiftedAffineValue, Prod.smul_fst, Prod.smul_snd, edgeShiftedValue_smul, smul_add, smul_eq_mul, mul_smul]

theorem oA_one : edgeShiftedAffineValue p hd hμ (1, 0) = 1 := by
  simp [edgeShiftedAffineValue, edgeShiftedValue_zero]

theorem oA_actA (x : F) (a : affineFunctionSpace p c) (e : procyclicCosetSpace c) :
    edgeShiftedAffineValue p hd hμ (affineFunctionAction p c d x a) e = edgeShiftedAffineValue p hd hμ a (x⁻¹ • e) := by
  rw [edge_eq_out_smul_baseEdge c e, smul_smul, oA_smul_baseEdge, oA_smul_baseEdge]
  simp only [evalAtTranslatedShiftedBase, affineEval, affineFunctionAction, hd.1 x⁻¹, measureSmul_mul, LinearMap.add_apply, measureSmul_apply]
  ring

theorem nuF_smul (ν : Fin k → ZMod p) (x : F) (e : procyclicCosetSpace c) : edgeOneAddOrbitConst p c ν (x • e) = edgeOneAddOrbitConst p c ν e :=
  rfl

def splittingProduct (n : locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] ZMod p) (ν : Fin k → ZMod p)
    (a b : affineFunctionSpace p c) : affineFunctionSpace p c :=
  (a.1 * b.1 + n a.2 b.2, edgeShiftedAffineValue p hd hμ a * b.2 + a.2 * edgeShiftedAffineValue p hd hμ b + edgeOneAddOrbitConst p c ν * a.2 * b.2)
end main

theorem productSplitting_of_existsSymmetricSplittingForm (hex : existsSymmetricSplittingForm p) : existsEquivariantProduct p := by
  intro F _ _ _ _ _ _ g a0 b0 k c H d μ hd hμ
  obtain ⟨n, ν, hsym, hCI⟩ := hex F g a0 b0 k c H d μ hd hμ (edgeShiftedValue p hd.1 hμ)
    (fun f i x => edgeShiftedValue_smul_baseEdge p hd.1 hμ f i x)
  refine ⟨splittingProduct p hd.1 hμ n ν, ν, fun a b => ?_, fun a b b' => ?_, fun s a b => ?_, fun a => ?_,
    fun x a b => ?_, fun a b i x => ?_⟩
  · refine Prod.ext ?_ ?_
    · show a.1 * b.1 + n a.2 b.2 = b.1 * a.1 + n b.2 a.2
      rw [hsym a.2 b.2]; ring
    · ext e
      simp only [splittingProduct, LocallyConstant.add_apply, LocallyConstant.mul_apply]
      ring
  · refine Prod.ext ?_ ?_
    · simp only [splittingProduct, Prod.fst_add, Prod.snd_add, map_add]; ring
    · ext e
      simp only [splittingProduct, oA_add, Prod.fst_add, Prod.snd_add, LocallyConstant.add_apply,
        LocallyConstant.mul_apply]
      ring
  · refine Prod.ext ?_ ?_
    · simp only [splittingProduct, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring
    · ext e
      simp only [splittingProduct, oA_smul, Prod.smul_fst, Prod.smul_snd, LocallyConstant.add_apply,
        LocallyConstant.mul_apply, LocallyConstant.smul_apply, smul_eq_mul]
      ring
  · simp only [splittingProduct, oA_one, map_zero, mul_zero, add_zero, mul_one, zero_add]
  · have hP : (splittingProduct p hd.1 hμ n ν a b).2 = a.1 • b.2 + b.1 • a.2 +
        (edgeShiftedValue p hd.1 hμ a.2 * b.2 + a.2 * edgeShiftedValue p hd.1 hμ b.2 + edgeOneAddOrbitConst p c ν * a.2 * b.2) := by
      ext e
      simp only [splittingProduct, edgeShiftedAffineValue, LocallyConstant.add_apply, LocallyConstant.mul_apply,
        LocallyConstant.smul_apply, LocallyConstant.one_apply, smul_eq_mul]
      ring
    refine Prod.ext ?_ ?_
    · have e1 := hCI x⁻¹ a.2 b.2
      have e2 : (affineFunctionAction p c d x (splittingProduct p hd.1 hμ n ν a b)).1 =
          (a.1 * b.1 + n a.2 b.2) + d x⁻¹ (splittingProduct p hd.1 hμ n ν a b).2 := rfl
      rw [e2, hP, map_add, map_add, map_smul, map_smul]
      simp only [splittingProduct, affineFunctionAction, smul_eq_mul]
      linear_combination (-1 : ZMod p) * e1
    · ext e
      show (splittingProduct p hd.1 hμ n ν a b).2 (x⁻¹ • e) =
        (splittingProduct p hd.1 hμ n ν (affineFunctionAction p c d x a) (affineFunctionAction p c d x b)).2 e
      simp only [splittingProduct, LocallyConstant.add_apply, LocallyConstant.mul_apply, oA_actA,
        nuF_smul]
      rfl
  · show (edgeShiftedAffineValue p hd.1 hμ a * b.2 + a.2 * edgeShiftedAffineValue p hd.1 hμ b + edgeOneAddOrbitConst p c ν * a.2 * b.2) (x • baseEdge c i) = _
    simp only [LocallyConstant.add_apply, LocallyConstant.mul_apply, oA_smul_baseEdge]
    rfl
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
