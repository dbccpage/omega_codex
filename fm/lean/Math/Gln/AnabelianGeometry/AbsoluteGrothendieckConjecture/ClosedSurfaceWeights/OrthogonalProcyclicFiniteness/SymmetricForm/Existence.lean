import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.SymmetricForm.FreeOffClosedSet
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.ProductSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.QuadraticRoots.InvariantBilinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.FreeActions.ProductFunctions

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms TensorProduct
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem mapX_apply_eq_smul {F X : Type} [Group F] [TopologicalSpace X] [MulAction F X]
    [ContinuousConstSMul F X] (g : F) (x : X) : smulContinuousMap g x = g • x := rfl

section fix
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} {c : Fin k → F}

theorem conj_mem_cyc_of_smul_edge_eq (x t : F) (i : Fin k)
    (h : x • (⟨i, QuotientGroup.mk t⟩ : procyclicCosetSpace c) = ⟨i, QuotientGroup.mk t⟩) :
    t⁻¹ * x * t ∈ Cyc (c i) := by
  have hq : (QuotientGroup.mk (x * t) : F ⧸ Cyc (c i)) = QuotientGroup.mk t := by
    have h' : (⟨i, x • (QuotientGroup.mk t : F ⧸ Cyc (c i))⟩ : procyclicCosetSpace c) = ⟨i, QuotientGroup.mk t⟩ := h
    have := Sigma.mk.inj_iff.mp h'
    exact eq_of_heq this.2
  have := QuotientGroup.eq.mp hq
  have h3 : (x * t)⁻¹ * t = (t⁻¹ * x * t)⁻¹ := by group
  rw [h3] at this
  simpa using (Cyc (c i)).inv_mem this

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem smul_free_off_diagonal {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (H : orthogonalProcyclicHypotheses p g a b c) (x : F)
    (z : procyclicCosetSpace c × procyclicCosetSpace c) (hz : z.1 ≠ z.2) (hx : x • z = z) : x = 1 := by
  obtain ⟨hP, hS, hMax, hNC, _⟩ := H
  obtain ⟨⟨i, q⟩, ⟨j, r⟩⟩ := z
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective r
  have h1 : t⁻¹ * x * t ∈ Cyc (c i) := conj_mem_cyc_of_smul_edge_eq x t i (congrArg Prod.fst hx)
  have h2 : s⁻¹ * x * s ∈ Cyc (c j) := conj_mem_cyc_of_smul_edge_eq x s j (congrArg Prod.snd hx)
  have h3 : t⁻¹ * x * t ∈ Cyc ((t⁻¹ * s) * c j * (t⁻¹ * s)⁻¹) := by
    apply bi_conj
    have : (t⁻¹ * s)⁻¹ * (t⁻¹ * x * t) * (t⁻¹ * s) = s⁻¹ * x * s := by group
    rw [this]
    exact h2
  have hone : t⁻¹ * x * t = 1 := by
    by_cases hij : i = j
    · subst hij
      by_cases hts : t⁻¹ * s ∈ Cyc (c i)
      · exfalso
        apply hz
        show (⟨i, QuotientGroup.mk t⟩ : procyclicCosetSpace c) = ⟨i, QuotientGroup.mk s⟩
        congr 1
        exact QuotientGroup.eq.mpr hts
      · have := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.maximalProcyclicMalnormal_holds p F g a b hP hS (c i) (t⁻¹ * s) (hMax i) hts
        have hmem : t⁻¹ * x * t ∈ Cyc (c i) ⊓ Cyc ((t⁻¹ * s) * c i * (t⁻¹ * s)⁻¹) :=
          Subgroup.mem_inf.mpr ⟨h1, h3⟩
        rw [this] at hmem
        exact Subgroup.mem_bot.mp hmem
    · have := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.nonConjProcyclicMeetTrivial_holds p F g a b hP hS (c i) (c j) (hMax i) (hMax j)
        (hNC i j hij) (t⁻¹ * s)
      have hmem : t⁻¹ * x * t ∈ Cyc (c i) ⊓ Cyc ((t⁻¹ * s) * c j * (t⁻¹ * s)⁻¹) :=
        Subgroup.mem_inf.mpr ⟨h1, h3⟩
      rw [this] at hmem
      exact Subgroup.mem_bot.mp hmem
  have : x = t * (t⁻¹ * x * t) * t⁻¹ := by group
  rw [this, hone]
  group
end fix

theorem isLocallyConstant_comap_mapX {F X : Type} [Group F] [TopologicalSpace F] [TopologicalSpace X]
    [CompactSpace X] [MulAction F X] [ContinuousSMul F X] (φ : locallyConstantModP p X) :
    IsLocallyConstant (fun x : F => LocallyConstant.comap (smulContinuousMap (X := X) x) φ) := by
  have h := fr_sec_lc (φ.comap ⟨fun q : F × X => q.1 • q.2, continuous_smul⟩)
  have e : (fun x : F => LocallyConstant.comap (smulContinuousMap (X := X) x) φ) = fun x =>
      (φ.comap ⟨fun q : F × X => q.1 • q.2, continuous_smul⟩).comap
        ⟨fun y => (x, y), by fun_prop⟩ := by
    funext x
    ext y
    rfl
  rw [e]
  exact h

section form
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} {c : Fin k → F}
  (d : F → measureModP p (procyclicCosetSpace c)) (o : locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c))

def twistedProductFunction (f h : locallyConstantModP p (procyclicCosetSpace c)) : locallyConstantModP p (procyclicCosetSpace c) := o f * h + f * o h + f * h

def defectBilinearForm (x : F) : locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p) (fun f h => d x (twistedProductFunction p o f h) - d x f * d x h)
    (fun f f' h => by simp only [twistedProductFunction, map_add, add_mul, mul_add]; ring)
    (fun s f h => by
      simp only [twistedProductFunction, map_smul, smul_mul_assoc, mul_smul_comm, smul_add, smul_eq_mul, map_add]; ring)
    (fun f h h' => by simp only [twistedProductFunction, map_add, add_mul, mul_add]; ring)
    (fun s f h => by
      simp only [twistedProductFunction, map_smul, smul_mul_assoc, mul_smul_comm, smul_add, smul_eq_mul, map_add]; ring)

theorem symmetricForm_B_apply (x : F) (f h : locallyConstantModP p (procyclicCosetSpace c)) :
    defectBilinearForm p d o x f h = d x (twistedProductFunction p o f h) - d x f * d x h := rfl

theorem symmetricForm_B_symm (x : F) (f h : locallyConstantModP p (procyclicCosetSpace c)) : defectBilinearForm p d o x f h = defectBilinearForm p d o x h f := by
  rw [symmetricForm_B_apply, symmetricForm_B_apply,
    show twistedProductFunction p o f h = twistedProductFunction p o h f by unfold twistedProductFunction; ring]
  ring

variable {d o}

theorem symmetricForm_o_apply_smul (hd : isCrossedMeasureMap p d) (μ : Fin k → measureModP p (procyclicCosetSpace c))
    (hov : ∀ f i (x : F), o f (x • baseEdge c i) = (d x + measureSmul p x (μ i)) f) (x : F)
    (f : locallyConstantModP p (procyclicCosetSpace c)) (e : procyclicCosetSpace c) :
    o f (x • e) = o (LocallyConstant.comap (smulContinuousMap x) f) e + d x f := by
  rw [edge_eq_out_smul_baseEdge c e, smul_smul, hov, hov, hd.1 x, measureSmul_mul]
  simp only [LinearMap.add_apply, measureSmul_apply]
  ring

theorem symmetricForm_Q_comap (hd : isCrossedMeasureMap p d) (μ : Fin k → measureModP p (procyclicCosetSpace c))
    (hov : ∀ f i (x : F), o f (x • baseEdge c i) = (d x + measureSmul p x (μ i)) f) (x : F)
    (f h : locallyConstantModP p (procyclicCosetSpace c)) :
    LocallyConstant.comap (smulContinuousMap x) (twistedProductFunction p o f h) =
      twistedProductFunction p o (LocallyConstant.comap (smulContinuousMap x) f) (LocallyConstant.comap (smulContinuousMap x) h) +
        d x f • LocallyConstant.comap (smulContinuousMap x) h + d x h • LocallyConstant.comap (smulContinuousMap x) f := by
  ext e
  simp only [twistedProductFunction, LocallyConstant.coe_comap_apply, mapX_apply_eq_smul, LocallyConstant.add_apply,
    LocallyConstant.mul_apply, LocallyConstant.smul_apply, smul_eq_mul]
  rw [symmetricForm_o_apply_smul p hd μ hov x f e, symmetricForm_o_apply_smul p hd μ hov x h e]
  ring

theorem symmetricForm_B_mul_crossed (hd : isCrossedMeasureMap p d) (μ : Fin k → measureModP p (procyclicCosetSpace c))
    (hov : ∀ f i (x : F), o f (x • baseEdge c i) = (d x + measureSmul p x (μ i)) f) (x y : F)
    (f h : locallyConstantModP p (procyclicCosetSpace c)) :
    defectBilinearForm p d o (x * y) f h = defectBilinearForm p d o x f h +
      defectBilinearForm p d o y (LocallyConstant.comap (smulContinuousMap x) f) (LocallyConstant.comap (smulContinuousMap x) h) := by
  simp only [symmetricForm_B_apply, hd.1 x y, LinearMap.add_apply, measureSmul_apply]
  rw [symmetricForm_Q_comap p hd μ hov x f h]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem symmetricForm_B_isLocallyConstant (hd : isCrossedMeasureMap p d) (f h : locallyConstantModP p (procyclicCosetSpace c)) :
    IsLocallyConstant fun x => defectBilinearForm p d o x f h :=
  (hd.2 _).sub ((hd.2 f).mul (hd.2 h))
end form

section meas
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {k : ℕ}
  {c : Fin k → F} (d : F → measureModP p (procyclicCosetSpace c)) (o : locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c))

def defectMeasure (x : F) : measureModP p (procyclicCosetSpace c × procyclicCosetSpace c) :=
  TensorProduct.lift (defectBilinearForm p d o x) ∘ₗ
    (LinearEquiv.ofBijective (locallyConstantTensorToProd p) (bi_P_bij p (X := procyclicCosetSpace c) (Y := procyclicCosetSpace c))).symm.toLinearMap

theorem symmetricForm_M_P_eq_lift (x : F) (t : locallyConstantModP p (procyclicCosetSpace c) ⊗[ZMod p] locallyConstantModP p (procyclicCosetSpace c)) :
    defectMeasure p d o x (locallyConstantTensorToProd p t) = TensorProduct.lift (defectBilinearForm p d o x) t := by
  have : (LinearEquiv.ofBijective (locallyConstantTensorToProd p) (bi_P_bij p (X := procyclicCosetSpace c) (Y := procyclicCosetSpace c))).symm
      (locallyConstantTensorToProd p t) = t :=
    (LinearEquiv.ofBijective (locallyConstantTensorToProd p) (bi_P_bij p (X := procyclicCosetSpace c) (Y := procyclicCosetSpace c))).symm_apply_apply t
  simp only [defectMeasure, LinearMap.comp_apply, LinearEquiv.coe_coe, this]

theorem symmetricForm_M_P_tmul (x : F) (f h : locallyConstantModP p (procyclicCosetSpace c)) :
    defectMeasure p d o x (locallyConstantTensorToProd p (f ⊗ₜ h)) = defectBilinearForm p d o x f h := by
  rw [symmetricForm_M_P_eq_lift, TensorProduct.lift.tmul]
end meas

theorem existsSymmetricSplittingForm_of_V0 (hV0 : AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps.surfaceRegularCrossedMapsCoboundary p) : existsSymmetricSplittingForm p := by
  intro F _ _ _ _ _ _ g a b k c H d μ hcoc hfix o hov
  classical
  by_cases hk : k = 0
  · have hz : ∀ f : locallyConstantModP p (procyclicCosetSpace c), f = 0 := fun f => by
      ext e
      have := e.1.2
      omega
    have hm : ∀ (m : measureModP p (procyclicCosetSpace c)) (f : locallyConstantModP p (procyclicCosetSpace c)), m f = 0 := fun m f => by
      rw [hz f, map_zero]
    refine ⟨0, fun _ => 0, fun f h => rfl, fun x f h => ?_⟩
    simp only [LinearMap.zero_apply, sub_self, hm, mul_zero]
  obtain ⟨hP, hS, hMax, hNC, hO⟩ := H
  have H : orthogonalProcyclicHypotheses p g a b c := ⟨hP, hS, hMax, hNC, hO⟩
  have hI : Infinite F := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (c i0))
    exact (hMax i0).1 (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.surfaceGroupTorsionFree_holds p F g a b hP hS (c i0) n hn hpow)
  have hd := hcoc.1
  haveI := bi_cs c
  haveI := bi_t2E c
  haveI := bi_tdE c
  let oL : locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) :=
    { toFun := o
      map_add' := fun f f' => locallyConstant_ext_smul_baseEdge p c _ _ (fun x i => by
        rw [LocallyConstant.add_apply, hov, hov, hov, map_add])
      map_smul' := fun s f => locallyConstant_ext_smul_baseEdge p c _ _ (fun x i => by
        rw [LocallyConstant.smul_apply, hov, hov, map_smul, RingHom.id_apply]) }
  have hovL : ∀ f i (x : F), oL f (x • baseEdge c i) = (d x + measureSmul p x (μ i)) f := hov
  have hbij := bi_P_bij p (X := procyclicCosetSpace c) (Y := procyclicCosetSpace c)
  have hPc : ∀ (x : F) (f h : locallyConstantModP p (procyclicCosetSpace c)),
      LocallyConstant.comapₗ (ZMod p) (smulContinuousMap (X := procyclicCosetSpace c × procyclicCosetSpace c) x) (locallyConstantTensorToProd p (f ⊗ₜ h)) =
        locallyConstantTensorToProd p (LocallyConstant.comap (smulContinuousMap x) f ⊗ₜ LocallyConstant.comap (smulContinuousMap x) h) := by
    intro x f h
    ext z
    show locallyConstantTensorToProd p (f ⊗ₜ h) (x • z) = _
    rw [bi_P_tmul, bi_P_tmul]
    rfl
  let σ : C(procyclicCosetSpace c × procyclicCosetSpace c, procyclicCosetSpace c × procyclicCosetSpace c) := ⟨Prod.swap, continuous_swap⟩
  have hPσ : ∀ f h : locallyConstantModP p (procyclicCosetSpace c),
      LocallyConstant.comapₗ (ZMod p) σ (locallyConstantTensorToProd p (f ⊗ₜ h)) = locallyConstantTensorToProd p (h ⊗ₜ f) := by
    intro f h
    ext z
    show locallyConstantTensorToProd p (f ⊗ₜ h) (z.2, z.1) = _
    rw [bi_P_tmul, bi_P_tmul, mul_comm]
  have hMcr : ∀ x y : F, defectMeasure p d oL (x * y) = defectMeasure p d oL x + measureSmul p x (defectMeasure p d oL y) := by
    intro x y
    have e : defectMeasure p d oL (x * y) ∘ₗ locallyConstantTensorToProd p = (defectMeasure p d oL x + measureSmul p x (defectMeasure p d oL y)) ∘ₗ locallyConstantTensorToProd p := by
      apply TensorProduct.ext'
      intro f h
      show defectMeasure p d oL (x * y) (locallyConstantTensorToProd p (f ⊗ₜ h)) = defectMeasure p d oL x (locallyConstantTensorToProd p (f ⊗ₜ h)) +
        defectMeasure p d oL y (LocallyConstant.comapₗ (ZMod p) (smulContinuousMap (X := procyclicCosetSpace c × procyclicCosetSpace c) x) (locallyConstantTensorToProd p (f ⊗ₜ h)))
      rw [hPc]
      simp only [symmetricForm_M_P_tmul]
      exact symmetricForm_B_mul_crossed p hd μ hovL x y f h
    ext φ
    obtain ⟨t, rfl⟩ := hbij.2 φ
    exact LinearMap.congr_fun e t
  have hMlc : ∀ φ : locallyConstantModP p (procyclicCosetSpace c × procyclicCosetSpace c), IsLocallyConstant fun x => defectMeasure p d oL x φ := by
    intro φ
    obtain ⟨t, rfl⟩ := hbij.2 φ
    simp only [symmetricForm_M_P_eq_lift]
    induction t using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
      exact IsLocallyConstant.const 0
    | tmul f h =>
      simp only [TensorProduct.lift.tmul]
      exact symmetricForm_B_isLocallyConstant p hd f h
    | add t1 t2 h1 h2 =>
      simp only [map_add]
      exact h1.add h2
  have hMs : ∀ (x : F) (φ : locallyConstantModP p (procyclicCosetSpace c × procyclicCosetSpace c)), defectMeasure p d oL x (LocallyConstant.comap σ φ) = defectMeasure p d oL x φ := by
    intro x
    have e : defectMeasure p d oL x ∘ₗ LocallyConstant.comapₗ (ZMod p) σ ∘ₗ locallyConstantTensorToProd p = defectMeasure p d oL x ∘ₗ locallyConstantTensorToProd p := by
      apply TensorProduct.ext'
      intro f h
      show defectMeasure p d oL x (LocallyConstant.comapₗ (ZMod p) σ (locallyConstantTensorToProd p (f ⊗ₜ h))) = defectMeasure p d oL x (locallyConstantTensorToProd p (f ⊗ₜ h))
      rw [hPσ]
      simp only [symmetricForm_M_P_tmul]
      exact symmetricForm_B_symm p d oL x h f
    intro φ
    obtain ⟨t, rfl⟩ := hbij.2 φ
    exact LinearMap.congr_fun e t
  obtain ⟨N, hNs, hNe⟩ := exists_symmetric_coboundary_off_closed p hP hI (hV0 F g a b hP hS) {z : procyclicCosetSpace c × procyclicCosetSpace c | z.1 = z.2}
    (fun g' z hz => by show g' • z.1 = g' • z.2; rw [hz]) σ (fun z => rfl) (fun g' z => rfl)
    (fun z hz => Prod.ext hz.symm hz) (fun g' z hz hgz => smul_free_off_diagonal p H g' z hz hgz) (defectMeasure p d oL)
    ⟨hMcr, hMlc⟩ hMs
  let R : F → measureModP p (procyclicCosetSpace c × procyclicCosetSpace c) := fun x => defectMeasure p d oL x - measureCoboundary p N x
  have hRI : ∀ (x : F) (φ : locallyConstantModP p (procyclicCosetSpace c × procyclicCosetSpace c)), (∀ z : procyclicCosetSpace c × procyclicCosetSpace c, z.1 = z.2 → φ z = 0) →
      R x φ = 0 := by
    intro x φ hφ
    show defectMeasure p d oL x φ - (N φ - N (LocallyConstant.comap (smulContinuousMap x) φ)) = 0
    rw [hNe x φ hφ, sub_self]
  let fst : C(procyclicCosetSpace c × procyclicCosetSpace c, procyclicCosetSpace c) := ContinuousMap.fst
  let u : F → measureModP p (procyclicCosetSpace c) := fun x => (R x).comp (LocallyConstant.comapₗ (ZMod p) fst)
  have hcomap_mul : ∀ (x y : F) (φ : locallyConstantModP p (procyclicCosetSpace c × procyclicCosetSpace c)),
      LocallyConstant.comap (smulContinuousMap (x * y)) φ =
        LocallyConstant.comap (smulContinuousMap y) (LocallyConstant.comap (smulContinuousMap x) φ) := by
    intro x y φ
    ext z
    simp only [LocallyConstant.coe_comap_apply, mapX_apply_eq_smul, mul_smul]
  have hu : isCrossedMeasureMap p u := by
    refine ⟨fun x y => ?_, fun ψ => ?_⟩
    · ext ψ
      have e1 : LocallyConstant.comapₗ (ZMod p) fst (LocallyConstant.comap (smulContinuousMap x) ψ) =
          LocallyConstant.comap (smulContinuousMap x) (LocallyConstant.comapₗ (ZMod p) fst ψ) := by
        ext z
        rfl
      show (defectMeasure p d oL (x * y) - measureCoboundary p N (x * y)) (LocallyConstant.comapₗ (ZMod p) fst ψ) =
        (defectMeasure p d oL x - measureCoboundary p N x) (LocallyConstant.comapₗ (ZMod p) fst ψ) +
          (defectMeasure p d oL y - measureCoboundary p N y) (LocallyConstant.comapₗ (ZMod p) fst (LocallyConstant.comap (smulContinuousMap x) ψ))
      rw [e1, hMcr]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, measureCoboundary, measureSmul_apply, hcomap_mul]
      ring
    · show IsLocallyConstant fun x => defectMeasure p d oL x (LocallyConstant.comapₗ (ZMod p) fst ψ) -
        (N (LocallyConstant.comapₗ (ZMod p) fst ψ) -
          N (LocallyConstant.comap (smulContinuousMap x) (LocallyConstant.comapₗ (ZMod p) fst ψ)))
      exact (hMlc _).sub ((IsLocallyConstant.const _).sub ((isLocallyConstant_comap_mapX p _).comp N))
  obtain ⟨l, m, hlm⟩ := hcoc.2.2 u hu
  let n : locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) →ₗ[ZMod p] ZMod p :=
    LinearMap.mk₂ (ZMod p) (fun f h => -(m (f * h) + N (locallyConstantTensorToProd p (f ⊗ₜ h))))
      (fun f f' h => by simp only [add_mul, map_add, TensorProduct.add_tmul]; ring)
      (fun s f h => by
        simp only [smul_mul_assoc, map_smul, ← TensorProduct.smul_tmul', smul_eq_mul]; ring)
      (fun f h h' => by simp only [mul_add, map_add, TensorProduct.tmul_add]; ring)
      (fun s f h => by
        simp only [mul_smul_comm, map_smul, TensorProduct.tmul_smul, smul_eq_mul]; ring)
  refine ⟨n, fun i => -l i, fun f h => ?_, fun x f h => ?_⟩
  · show -(m (f * h) + N (locallyConstantTensorToProd p (f ⊗ₜ h))) = -(m (h * f) + N (locallyConstantTensorToProd p (h ⊗ₜ f)))
    rw [mul_comm, ← hPσ h f]
    exact congrArg (fun v => -(m (h * f) + v)) (hNs _)
  · show -(m (LocallyConstant.comap (smulContinuousMap x) f * LocallyConstant.comap (smulContinuousMap x) h) +
        N (locallyConstantTensorToProd p (LocallyConstant.comap (smulContinuousMap x) f ⊗ₜ LocallyConstant.comap (smulContinuousMap x) h))) -
        -(m (f * h) + N (locallyConstantTensorToProd p (f ⊗ₜ h))) = _
    have hnu : o f * h + f * o h + edgeOneAddOrbitConst p c (fun i => -l i) * f * h =
        twistedProductFunction p oL f h + ∑ i, (-l i) • (edgeOrbitIndicator p c i * (f * h)) := by
      ext e
      simp only [twistedProductFunction, LocallyConstant.add_apply, LocallyConstant.mul_apply, locallyConstant_zmod_sum_apply,
        LocallyConstant.smul_apply, smul_eq_mul]
      show _ = o f e * h e + f e * o h e + f e * h e +
        ∑ i, -l i * ((if e.1 = i then 1 else 0) * (f e * h e))
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      show o f e * h e + f e * o h e + (1 + -l e.1) * f e * h e = _
      ring
    have e1 : d x (o f * h + f * o h + edgeOneAddOrbitConst p c (fun i => -l i) * f * h) =
        d x (twistedProductFunction p oL f h) - ∑ i, l i * measureOrbitPart p c i (d x) (f * h) := by
      rw [hnu, map_add, map_sum]
      simp only [map_smul, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
      rw [sub_eq_add_neg]
      rfl
    have e2 : defectBilinearForm p d oL x f h = R x (locallyConstantTensorToProd p (f ⊗ₜ h)) + N (locallyConstantTensorToProd p (f ⊗ₜ h)) -
        N (locallyConstantTensorToProd p (LocallyConstant.comap (smulContinuousMap x) f ⊗ₜ LocallyConstant.comap (smulContinuousMap x) h)) := by
      have h1 : R x (locallyConstantTensorToProd p (f ⊗ₜ h)) = defectMeasure p d oL x (locallyConstantTensorToProd p (f ⊗ₜ h)) -
          (N (locallyConstantTensorToProd p (f ⊗ₜ h)) -
            N (LocallyConstant.comapₗ (ZMod p) (smulContinuousMap x) (locallyConstantTensorToProd p (f ⊗ₜ h)))) := rfl
      rw [h1, hPc, symmetricForm_M_P_tmul]
      ring
    have e3 : R x (locallyConstantTensorToProd p (f ⊗ₜ h)) = u x (f * h) := by
      have h0 := hRI x (locallyConstantTensorToProd p (f ⊗ₜ h) - LocallyConstant.comapₗ (ZMod p) fst (f * h)) (by
        intro z hz
        rw [LocallyConstant.sub_apply, bi_P_tmul]
        show f z.1 * h z.2 - (f * h) z.1 = 0
        rw [hz, LocallyConstant.mul_apply, sub_self])
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have e4 : u x (f * h) = ∑ i, l i * measureOrbitPart p c i (d x) (f * h) +
        (m (f * h) - m (LocallyConstant.comap (smulContinuousMap x) f * LocallyConstant.comap (smulContinuousMap x) h)) := by
      have hcm : LocallyConstant.comap (smulContinuousMap x) (f * h) =
          LocallyConstant.comap (smulContinuousMap x) f * LocallyConstant.comap (smulContinuousMap x) h := by
        ext e
        rfl
      have hbm : measureCoboundary p m x (f * h) = m (f * h) -
          m (LocallyConstant.comap (smulContinuousMap x) f * LocallyConstant.comap (smulContinuousMap x) h) := by
        rw [← hcm]
        rfl
      rw [hlm x, LinearMap.add_apply, LinearMap.sum_apply, hbm]
      simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [e1]
    have e5 := symmetricForm_B_apply p d oL x f h
    linear_combination e5 - e2 - e3 - e4
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
