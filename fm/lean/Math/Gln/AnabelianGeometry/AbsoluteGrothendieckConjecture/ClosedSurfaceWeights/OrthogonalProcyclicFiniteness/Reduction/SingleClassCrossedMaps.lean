import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def crossedMapsSingleClass : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (c : F),
    ProP p F → SurfSys p ⊤ g a b → MaxCyc c →
    ∃ d : F → measureModP p (F ⧸ Cyc c), isCrossedMeasureMap p d ∧ (¬ ∃ m : measureModP p (F ⧸ Cyc c), ∀ x, d x = measureCoboundary p m x) ∧
      ∀ u : F → measureModP p (F ⧸ Cyc c), isCrossedMeasureMap p u → ∃ (l : ZMod p) (m : measureModP p (F ⧸ Cyc c)),
        ∀ x, u x = l • d x + measureCoboundary p m x

theorem isLocallyConstant_of_forall_sigmaMk {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] {Y : Type}
    (f : (Σ i, X i) → Y) (h : ∀ i, IsLocallyConstant fun x => f ⟨i, x⟩) : IsLocallyConstant f :=
  fun s => isOpen_sigma_iff.2 fun i => h i s

theorem isLocallyConstant_finset_sum_zmod {X : Type} [TopologicalSpace X] {ι : Type} (s : Finset ι) (φ : ι → X → ZMod p)
    (h : ∀ i, IsLocallyConstant (φ i)) : IsLocallyConstant fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem locallyConstant_zmod_sum_apply {X : Type} [TopologicalSpace X] {ι : Type} (s : Finset ι)
    (f : ι → locallyConstantModP p X) (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]

section glue
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)

def edgeOrbitInclusion (i : Fin k) : C(F ⧸ Cyc (c i), procyclicCosetSpace c) := ⟨Sigma.mk (β := fun j => F ⧸ Cyc (c j)) i, continuous_sigmaMk⟩

def edgeZeroExtensionFun (i : Fin k) (f : F ⧸ Cyc (c i) → ZMod p) : procyclicCosetSpace c → ZMod p
  | ⟨j, q⟩ => if h : j = i then f (h ▸ q) else 0

theorem extF_self (i : Fin k) (f : F ⧸ Cyc (c i) → ZMod p) (q : F ⧸ Cyc (c i)) :
    edgeZeroExtensionFun p c i f ⟨i, q⟩ = f q := by
  show (if h : i = i then f (h ▸ q) else 0) = f q
  rw [dif_pos rfl]

theorem edgeZeroExtensionFun_of_ne (i j : Fin k) (h : j ≠ i) (f : F ⧸ Cyc (c i) → ZMod p) (q : F ⧸ Cyc (c j)) :
    edgeZeroExtensionFun p c i f ⟨j, q⟩ = 0 := by
  show (if h : j = i then f (h ▸ q) else 0) = 0
  rw [dif_neg h]

def edgeZeroExtension (i : Fin k) (f : locallyConstantModP p (F ⧸ Cyc (c i))) : locallyConstantModP p (procyclicCosetSpace c) where
  toFun := edgeZeroExtensionFun p c i f
  isLocallyConstant := by
    apply isLocallyConstant_of_forall_sigmaMk
    intro j
    by_cases h : j = i
    · subst h
      convert f.isLocallyConstant using 1
      funext q
      exact extF_self p c j f q
    · have : (fun x => edgeZeroExtensionFun p c i f ⟨j, x⟩) = fun _ => 0 :=
        funext fun q => edgeZeroExtensionFun_of_ne p c i j h f q
      rw [this]
      exact IsLocallyConstant.const 0

theorem edgeZeroExtension_apply (i : Fin k) (f : locallyConstantModP p (F ⧸ Cyc (c i))) (e : procyclicCosetSpace c) :
    edgeZeroExtension p c i f e = edgeZeroExtensionFun p c i f e := rfl

def edgeZeroExtensionLinear (i : Fin k) : locallyConstantModP p (F ⧸ Cyc (c i)) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) where
  toFun := edgeZeroExtension p c i
  map_add' f f' := by
    ext ⟨j, q⟩
    by_cases h : j = i
    · subst h; simp [edgeZeroExtension_apply, extF_self]
    · simp [edgeZeroExtension_apply, edgeZeroExtensionFun_of_ne p c i j h]
  map_smul' s f := by
    ext ⟨j, q⟩
    by_cases h : j = i
    · subst h; simp [edgeZeroExtension_apply, extF_self]
    · simp [edgeZeroExtension_apply, edgeZeroExtensionFun_of_ne p c i j h]

def edgeMeasureRestrict (i : Fin k) (μ : measureModP p (procyclicCosetSpace c)) : measureModP p (F ⧸ Cyc (c i)) := μ.comp (edgeZeroExtensionLinear p c i)

def edgeMeasurePushforward (i : Fin k) (ν : measureModP p (F ⧸ Cyc (c i))) : measureModP p (procyclicCosetSpace c) :=
  ν.comp (LocallyConstant.comapₗ (ZMod p) (edgeOrbitInclusion c i))

theorem comap_ext_self (i : Fin k) (f : locallyConstantModP p (F ⧸ Cyc (c i))) :
    LocallyConstant.comap (edgeOrbitInclusion c i) (edgeZeroExtension p c i f) = f := by
  ext q
  simp [LocallyConstant.coe_comap, edgeOrbitInclusion, edgeZeroExtension_apply, extF_self]

theorem comap_ext_ne (i j : Fin k) (h : j ≠ i) (f : locallyConstantModP p (F ⧸ Cyc (c i))) :
    LocallyConstant.comap (edgeOrbitInclusion c j) (edgeZeroExtension p c i f) = 0 := by
  ext q
  simp [LocallyConstant.coe_comap, edgeOrbitInclusion, edgeZeroExtension_apply, edgeZeroExtensionFun_of_ne p c i j h]

theorem sum_edgeZeroExtension_comap (f : locallyConstantModP p (procyclicCosetSpace c)) :
    ∑ i, edgeZeroExtension p c i (LocallyConstant.comap (edgeOrbitInclusion c i) f) = f := by
  ext ⟨j, q⟩
  rw [locallyConstant_zmod_sum_apply, Finset.sum_eq_single j]
  · simp [edgeZeroExtension_apply, extF_self, LocallyConstant.coe_comap, edgeOrbitInclusion]
  · intro i _ hij
    rw [edgeZeroExtension_apply, edgeZeroExtensionFun_of_ne p c i j (Ne.symm hij)]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem indicator_mul_eq_edgeZeroExtension_comap (i : Fin k) (f : locallyConstantModP p (procyclicCosetSpace c)) :
    edgeOrbitIndicator p c i * f = edgeZeroExtension p c i (LocallyConstant.comap (edgeOrbitInclusion c i) f) := by
  ext ⟨j, q⟩
  by_cases h : j = i
  · subst h
    simp [edgeOrbitIndicator, edgeZeroExtension_apply, extF_self, LocallyConstant.coe_comap, edgeOrbitInclusion]
  · simp [edgeOrbitIndicator, edgeZeroExtension_apply, edgeZeroExtensionFun_of_ne p c i j h, h]

theorem comap_smul_ext (i : Fin k) (x : F) (f : locallyConstantModP p (F ⧸ Cyc (c i))) :
    LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) x) (edgeZeroExtension p c i f) =
      edgeZeroExtension p c i (LocallyConstant.comap (smulContinuousMap x) f) := by
  ext ⟨j, q⟩
  by_cases h : j = i
  · subst h
    simp [edgeZeroExtension_apply, extF_self, LocallyConstant.coe_comap, smulContinuousMap]
  · simp [edgeZeroExtension_apply, edgeZeroExtensionFun_of_ne p c i j h, LocallyConstant.coe_comap, smulContinuousMap]

theorem edgeMeasureRestrict_pushforward (i : Fin k) (ν : measureModP p (F ⧸ Cyc (c i))) : edgeMeasureRestrict p c i (edgeMeasurePushforward p c i ν) = ν := by
  ext f
  show ν (LocallyConstant.comap (edgeOrbitInclusion c i) (edgeZeroExtension p c i f)) = ν f
  rw [comap_ext_self]

theorem res_push_ne (i j : Fin k) (h : j ≠ i) (ν : measureModP p (F ⧸ Cyc (c j))) :
    edgeMeasureRestrict p c i (edgeMeasurePushforward p c j ν) = 0 := by
  ext f
  show ν (LocallyConstant.comap (edgeOrbitInclusion c j) (edgeZeroExtension p c i f)) = 0
  rw [comap_ext_ne p c i j h, map_zero]

theorem sum_push_res (μ : measureModP p (procyclicCosetSpace c)) : ∑ i, edgeMeasurePushforward p c i (edgeMeasureRestrict p c i μ) = μ := by
  ext f
  rw [LinearMap.sum_apply]
  show ∑ i, μ (edgeZeroExtension p c i (LocallyConstant.comap (edgeOrbitInclusion c i) f)) = μ f
  rw [← map_sum, sum_edgeZeroExtension_comap]

theorem measureProj_eq_push_res (i : Fin k) (μ : measureModP p (procyclicCosetSpace c)) : measureOrbitPart p c i μ = edgeMeasurePushforward p c i (edgeMeasureRestrict p c i μ) := by
  ext f
  show μ (edgeOrbitIndicator p c i * f) = μ (edgeZeroExtension p c i (LocallyConstant.comap (edgeOrbitInclusion c i) f))
  rw [indicator_mul_eq_edgeZeroExtension_comap]

theorem measureRes_measureSmul (i : Fin k) (x : F) (μ : measureModP p (procyclicCosetSpace c)) :
    edgeMeasureRestrict p c i (measureSmul p x μ) = measureSmul p x (edgeMeasureRestrict p c i μ) := by
  ext f
  show μ (LocallyConstant.comap (smulContinuousMap x) (edgeZeroExtension p c i f)) =
    μ (edgeZeroExtension p c i (LocallyConstant.comap (smulContinuousMap x) f))
  rw [comap_smul_ext]

theorem measurePush_measureSmul (i : Fin k) (x : F) (ν : measureModP p (F ⧸ Cyc (c i))) :
    edgeMeasurePushforward p c i (measureSmul p x ν) = measureSmul p x (edgeMeasurePushforward p c i ν) := by
  ext f
  show ν (LocallyConstant.comap (smulContinuousMap x) (LocallyConstant.comap (edgeOrbitInclusion c i) f)) =
    ν (LocallyConstant.comap (edgeOrbitInclusion c i) (LocallyConstant.comap (smulContinuousMap x) f))
  congr 1

theorem edgeMeasurePushforward_sub (i : Fin k) (ν ν' : measureModP p (F ⧸ Cyc (c i))) :
    edgeMeasurePushforward p c i (ν - ν') = edgeMeasurePushforward p c i ν - edgeMeasurePushforward p c i ν' := by ext f; rfl

theorem measureSmul_sum (x : F) (μ : Fin k → measureModP p (procyclicCosetSpace c)) :
    measureSmul p x (∑ i, μ i) = ∑ i, measureSmul p x (μ i) := by
  ext f
  simp [measureSmul, LinearMap.sum_apply]

theorem measureSmul_add {X : Type} [TopologicalSpace X] [MulAction F X] [ContinuousConstSMul F X] (x : F)
    (μ ν : measureModP p X) : measureSmul p x (μ + ν) = measureSmul p x μ + measureSmul p x ν := rfl

theorem measureSmul_sub {X : Type} [TopologicalSpace X] [MulAction F X] [ContinuousConstSMul F X] (x : F)
    (μ ν : measureModP p X) : measureSmul p x (μ - ν) = measureSmul p x μ - measureSmul p x ν := rfl

theorem edgeMeasurePushforward_add (i : Fin k) (ν ν' : measureModP p (F ⧸ Cyc (c i))) :
    edgeMeasurePushforward p c i (ν + ν') = edgeMeasurePushforward p c i ν + edgeMeasurePushforward p c i ν' := by ext f; rfl

theorem edgeMeasurePushforward_smul (i : Fin k) (s : ZMod p) (ν : measureModP p (F ⧸ Cyc (c i))) :
    edgeMeasurePushforward p c i (s • ν) = s • edgeMeasurePushforward p c i ν := by ext f; rfl

theorem edgeMeasureRestrict_add (i : Fin k) (μ μ' : measureModP p (procyclicCosetSpace c)) :
    edgeMeasureRestrict p c i (μ + μ') = edgeMeasureRestrict p c i μ + edgeMeasureRestrict p c i μ' := by ext f; rfl

theorem edgeMeasureRestrict_sub (i : Fin k) (μ μ' : measureModP p (procyclicCosetSpace c)) :
    edgeMeasureRestrict p c i (μ - μ') = edgeMeasureRestrict p c i μ - edgeMeasureRestrict p c i μ' := by ext f; rfl

theorem edgeMeasureRestrict_sum (i : Fin k) (μ : Fin k → measureModP p (procyclicCosetSpace c)) :
    edgeMeasureRestrict p c i (∑ j, μ j) = ∑ j, edgeMeasureRestrict p c i (μ j) := by
  ext f
  simp [edgeMeasureRestrict, LinearMap.sum_apply]

theorem edgeMeasurePushforward_coboundary (i : Fin k) (m : measureModP p (F ⧸ Cyc (c i))) (x : F) :
    edgeMeasurePushforward p c i (measureCoboundary p m x) = measureCoboundary p (edgeMeasurePushforward p c i m) x := by
  simp only [measureCoboundary]
  rw [edgeMeasurePushforward_sub, measurePush_measureSmul]

theorem edgeMeasure_coboundary_sum (μ : Fin k → measureModP p (procyclicCosetSpace c)) (x : F) :
    measureCoboundary p (∑ i, μ i) x = ∑ i, measureCoboundary p (μ i) x := by
  simp only [measureCoboundary, measureSmul_sum, Finset.sum_sub_distrib]

theorem measureProj_sum_push (D : ∀ i, F → measureModP p (F ⧸ Cyc (c i))) (i : Fin k) (x : F) :
    measureOrbitPart p c i (∑ j, edgeMeasurePushforward p c j (D j x)) = edgeMeasurePushforward p c i (D i x) := by
  rw [measureProj_eq_push_res, edgeMeasureRestrict_sum, Finset.sum_eq_single i]
  · rw [edgeMeasureRestrict_pushforward]
  · intro j _ hji
    exact res_push_ne p c i j hji _
  · intro h; exact absurd (Finset.mem_univ i) h
end glue

theorem crossedMapsSpanModCoboundaries_of_singleClass (h1 : crossedMapsSingleClass p) : crossedMapsSpanModCoboundaries p := by
  intro F _ _ _ _ _ _ g a b k c H
  have hD : ∀ i, ∃ d : F → measureModP p (F ⧸ Cyc (c i)), isCrossedMeasureMap p d ∧
      (¬ ∃ m : measureModP p (F ⧸ Cyc (c i)), ∀ x, d x = measureCoboundary p m x) ∧
      ∀ u : F → measureModP p (F ⧸ Cyc (c i)), isCrossedMeasureMap p u →
        ∃ (l : ZMod p) (m : measureModP p (F ⧸ Cyc (c i))), ∀ x, u x = l • d x + measureCoboundary p m x :=
    fun i => h1 F g a b (c i) H.1 H.2.1 (H.2.2.1 i)
  choose D hDc hDn hDs using hD
  refine ⟨fun x => ∑ i, edgeMeasurePushforward p c i (D i x), ⟨fun x y => ?_, fun f => ?_⟩, fun i hm => ?_,
    fun u hu => ?_⟩
  · have e1 : ∀ i, edgeMeasurePushforward p c i (D i (x * y)) =
        edgeMeasurePushforward p c i (D i x) + measureSmul p x (edgeMeasurePushforward p c i (D i y)) := by
      intro i
      rw [(hDc i).1 x y, edgeMeasurePushforward_add, measurePush_measureSmul]
    simp only [e1, Finset.sum_add_distrib, measureSmul_sum]
  · show IsLocallyConstant fun x => (∑ i, edgeMeasurePushforward p c i (D i x)) f
    have e : (fun x => (∑ i, edgeMeasurePushforward p c i (D i x)) f) =
        fun x => ∑ i, D i x (LocallyConstant.comap (edgeOrbitInclusion c i) f) := by
      funext x
      rw [LinearMap.sum_apply]
      rfl
    rw [e]
    exact isLocallyConstant_finset_sum_zmod p Finset.univ _ fun i => (hDc i).2 _
  · obtain ⟨m, hm⟩ := hm
    apply hDn i
    refine ⟨edgeMeasureRestrict p c i m, fun x => ?_⟩
    have hx : measureOrbitPart p c i (∑ j, edgeMeasurePushforward p c j (D j x)) = measureCoboundary p m x := hm x
    have := congrArg (edgeMeasureRestrict p c i) hx
    rw [measureProj_sum_push, edgeMeasureRestrict_pushforward] at this
    rw [this]
    simp only [measureCoboundary, edgeMeasureRestrict_sub, measureRes_measureSmul]
  · have hui : ∀ i, isCrossedMeasureMap p (fun x => edgeMeasureRestrict p c i (u x)) := fun i =>
      ⟨fun x y => by simp only [hu.1 x y, edgeMeasureRestrict_add, measureRes_measureSmul], fun f => hu.2 (edgeZeroExtension p c i f)⟩
    choose l m hlm using fun i => hDs i _ (hui i)
    refine ⟨l, ∑ i, edgeMeasurePushforward p c i (m i), fun x => ?_⟩
    show u x = ∑ i, l i • measureOrbitPart p c i (∑ j, edgeMeasurePushforward p c j (D j x)) +
      measureCoboundary p (∑ i, edgeMeasurePushforward p c i (m i)) x
    simp only [measureProj_sum_push]
    have e2 : ∀ i, edgeMeasurePushforward p c i (edgeMeasureRestrict p c i (u x)) =
        l i • edgeMeasurePushforward p c i (D i x) + measureCoboundary p (edgeMeasurePushforward p c i (m i)) x := by
      intro i
      have h' : edgeMeasureRestrict p c i (u x) = l i • D i x + measureCoboundary p (m i) x := hlm i x
      rw [h', edgeMeasurePushforward_add, edgeMeasurePushforward_smul, edgeMeasurePushforward_coboundary]
    conv_lhs => rw [← sum_push_res p c (u x)]
    rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_add_distrib, edgeMeasure_coboundary_sum]
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
