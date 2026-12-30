import Gln.AnabelianGeometry.TeichmullerForms.Moduli.TowerComponents.Transversals
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Points
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Twist
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Components
open Filter Topology Transfer GenericCurve
open HyperbolicCurveLGroup (Aut inn continuous_innerAut)

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {𝒳 𝒴 : GenericCurve g P} {X Y : MarkedCurve g P}
  {α β : Aut P}

scoped instance instMulActionAutCarrierToTopTotallyDisconnectedSpaceToProfiniteMarkedCurve : MulAction (Aut P) (MarkedCurve g P) where
  smul (α : P ≃ₜ* P) X :=
    { X with
      action := MulSemiringAction.compHom X.E α.symm.toMonoidHom
      isGaloisGroup := @IsGaloisGroup.of_mulEquiv P X.F X.E _ _ _ _ X.action X.isGaloisGroup P _
        (MulSemiringAction.compHom X.E α.symm.toMonoidHom) α.symm.toMulEquiv fun _ _ => rfl
      isOpen y := (X.isOpen y).preimage α.symm.continuous
      unramified V hV hc γ hγ := (map_eq_one_iff _ α.symm.injective).1 (X.unramified V hV hc (α.symm γ) hγ) }
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable (α X) in
theorem induces_smul : X.Induces (α • X) (.refl X.F) α (.refl Qbar) :=
  ⟨fun _ => rfl, .refl X.E, fun _ => rfl, fun γ y => congrArg (fun δ : P => δ • y) (α.inv_apply_self γ).symm⟩

theorem isomorphic_of_smul (h : (α • X).Isomorphic (α • Y)) : X.Isomorphic Y := by
  obtain ⟨e, h⟩ := h
  have h : X.Induces Y e (α⁻¹ * α : Aut P) (.refl Qbar) :=
    ((induces_smul X α).trans h).trans (induces_smul Y α).symm
  exact ⟨e, by rwa [inv_mul_cancel] at h⟩

variable (𝒳) in
def curves : Set (MarkedCurve g P) := {X | ∃ w, Nonempty (𝒳.Specialization w X)}

variable (𝒳) in
def orbit : Set (MarkedCurve g P) := {X | ∃ α : Aut P, α • X ∈ curves 𝒳}

variable (𝒳) in
def symmetries : Subgroup (Aut P × (𝒳.K ≃+* 𝒳.K)) where
  carrier := {x | 𝒳.curve.Induces 𝒳.curve x.1 x.2}
  one_mem' := ProCurve.Induces.refl _
  mul_mem' h h' := ProCurve.Induces.trans h' h
  inv_mem' := ProCurve.Induces.symm

theorem innerAut_mem_symmetries (δ : P) : (inn δ, 1) ∈ symmetries 𝒳 :=
  ⟨MulSemiringAction.toRingEquiv P _ δ, smul_algebraMap δ, fun γ y =>
    show δ • γ • y = (δ * γ * δ⁻¹) • δ • y by simp [mul_smul]⟩

variable (𝒳) in
def stabilizer : Subgroup (Aut P) where
  carrier := {α | ∃ σ : 𝒳.K ≃ₐ[Qbar] 𝒳.K, (α, σ.toRingEquiv) ∈ symmetries 𝒳}
  one_mem' := ⟨1, (symmetries 𝒳).one_mem⟩
  mul_mem' := fun ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨σ * τ, ((symmetries 𝒳).mul_mem h h' :)⟩
  inv_mem' := fun ⟨σ, h⟩ => ⟨σ⁻¹, ((symmetries 𝒳).inv_mem h :)⟩

theorem mem_curves_of_induces (hX : X ∈ curves 𝒳) {σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K}
    (h : 𝒳.curve.Induces 𝒴.curve α σ.toRingEquiv) {e} (he : X.Induces Y e α (.refl Qbar)) : Y ∈ curves 𝒴 :=
  let ⟨w, ⟨r⟩⟩ := hX
  ⟨w.comap σ.symm.toAlgHom, r.nonempty_of_induces h σ.commutes (by simp) he⟩

theorem inv_smul_mem_curves (hX : X ∈ curves 𝒳) {e} (he : X.Induces Y e α (.refl Qbar)) :
    α⁻¹ • Y ∈ curves 𝒳 :=
  mem_curves_of_induces (α := α⁻¹ * α) (σ := 1) hX (inv_mul_cancel α ▸ (symmetries 𝒳).one_mem)
    (he.trans (induces_smul Y α⁻¹))

variable (𝒳) in
structure Transversal where
  carrier : Set (Aut P)
  isCompact : IsCompact carrier
  existsUnique : ∀ α, ∃! t : carrier, t.1⁻¹ * α ∈ stabilizer 𝒳

instance instCompactSpaceElemAutCarrierToTopTotallyDisconnectedSpaceToProfiniteCarrier (T : Transversal 𝒳) : CompactSpace T.carrier := isCompact_iff_compactSpace.1 T.isCompact

variable [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
include hg hP

theorem smul_mem_curves_iff (hX : X ∈ curves 𝒳) :
    α • X ∈ curves 𝒴 ↔ ∃ σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K, 𝒳.curve.Induces 𝒴.curve α σ.toRingEquiv := by
  refine ⟨fun ⟨v, ⟨r'⟩⟩ => ?_, fun ⟨σ, h⟩ => mem_curves_of_induces hX h (induces_smul X α)⟩
  obtain ⟨w, ⟨r⟩⟩ := hX
  obtain ⟨r⟩ := r.nonempty_twist (induces_smul X α)
  obtain ⟨σ, h⟩ := r.exists_induces hg hP r'
  exact ⟨σ, ((𝒳.induces_twist α).trans h :)⟩

theorem smul_mem_iff_mem_stabilizer (hX : β • X ∈ curves 𝒳) : α • X ∈ curves 𝒳 ↔ α * β⁻¹ ∈ stabilizer 𝒳 :=
  .trans (by rw [mul_smul, inv_smul_smul]) (smul_mem_curves_iff (α := α * β⁻¹) hg hP hX)

theorem exists_partition : ∃ (r : ℕ) (𝒳 : Fin r → GenericCurve g P), ∀ X, ∃! i, X ∈ orbit (𝒳 i) := by
  obtain ⟨r, 𝒳, h⟩ := exists_components hg hP
  refine ⟨r, 𝒳, fun X => ?_⟩
  obtain ⟨𝒴, hX⟩ := exists_specialization X hg hP
  refine (existsUnique_congr fun i => ?_).1 (h 𝒴)
  refine .trans ?_ (exists_congr fun α => (smul_mem_curves_iff hg hP hX).symm)
  exact ⟨fun ⟨α, σ, h⟩ => ⟨α.symm, σ.symm, h.symm⟩, fun ⟨α, σ, h⟩ => ⟨α.symm, σ.symm, h.symm⟩⟩

theorem mem_symmetries_of_forall {σ : 𝒳.K ≃+* 𝒳.K}
    (h : ∀ N, ∃ β, (β, σ) ∈ symmetries 𝒳 ∧ β * α⁻¹ ∈ congruenceSubgroup N) : (α, σ) ∈ symmetries 𝒳 := by
  have := isTopologicalGroup_aut hP
  obtain ⟨N₀, rigid⟩ := 𝒳.exists_rigid_level hg hP
  obtain ⟨β₀, h₀, hN₀⟩ := h N₀
  suffices α ∈ Set.range (inn · * β₀) by
    obtain ⟨δ, rfl⟩ := this
    simpa using mul_mem (innerAut_mem_symmetries δ) h₀
  refine (isCompact_range (continuous_innerAut.mul continuous_const)).isClosed.closure_subset <|
    (mem_closure_iff_nhds_basis (hasBasis_nhds α hP)).2 fun N _ => ?_
  obtain ⟨β, hβ, hN⟩ := h (N ⊓ N₀)
  have h₁ : (β * β₀⁻¹, 1) ∈ symmetries 𝒳 := by simpa using mul_mem hβ (inv_mem h₀)
  have h₂ : β * β₀⁻¹ ∈ congruenceSubgroup N₀ := by
    simpa [mul_assoc] using mul_mem (congruenceSubgroup_mono inf_le_right hN) (inv_mem hN₀)
  obtain ⟨δ, hδ⟩ := rigid _ h₁ h₂
  exact ⟨β, ⟨δ, mul_eq_of_eq_mul_inv (HyperbolicCurveLGroup.Aut.ext fun γ => (hδ γ).symm)⟩,
    congruenceSubgroup_mono inf_le_left hN⟩

variable (𝒳) in
theorem isClosed_stabilizer : IsClosed (stabilizer 𝒳 : Set (Aut P)) := by
  let K₀ := 𝒳.moduliField (trivialLevel P)
  have : Algebra.IsAlgebraic K₀ 𝒳.K := 𝒳.isAlgebraic_moduliField _ hg
  have : IsAlgClosure K₀ 𝒳.K := ⟨inferInstance, this⟩
  have closed : IsClosed {x : Aut P × (𝒳.K ≃ₐ[K₀] 𝒳.K) | (x.1, x.2.toRingEquiv) ∈ symmetries 𝒳} := by
    refine isClosed_iff_frequently.2 fun ⟨α, σ⟩ h => mem_symmetries_of_forall hg hP fun N => ?_
    obtain ⟨S, -, hS⟩ := 𝒳.exists_finset_induces N hg hP
    have near : ∀ᶠ τ in 𝓝 σ, ∀ f ∈ S, (σ * τ⁻¹) (𝒳.val f) = 𝒳.val f := S.eventually_all.2 fun f _ =>
      ((stabilizer_isOpen_of_isIntegral (K := K₀) (𝒳.val f)).preimage (f := (σ * ·⁻¹))
        (by fun_prop)).mem_nhds (by simp)
    obtain ⟨⟨β, τ⟩, hβτ, hβ, hτ⟩ :=
      (h.and_eventually (prod_mem_nhds ((hasBasis_nhds α hP).mem_of_mem (i := N) trivial) near)).exists
    obtain ⟨u, hu, hN⟩ : ∃ u, (u, σ.toRingEquiv * τ.toRingEquiv⁻¹) ∈ symmetries 𝒳 ∧ u ∈ congruenceSubgroup N :=
      hS _ hτ
    exact ⟨u * β, by simpa using mul_mem hu hβτ, by simpa [mul_assoc] using mul_mem hN hβ⟩
  convert isClosedMap_fst_of_compactSpace _ closed
  refine subset_antisymm (fun α ⟨σ, h⟩ => ?_) (Set.image_subset_iff.2 fun x h => ⟨x.2.restrictScalars Qbar, h⟩)
  have fixes := (𝒳.mapsTo_iff_fixes (trivialLevel P) hg σ).1 (ProCurve.Induces.mapsTo h fun _ => trivial)
  exact ⟨(α, .ofRingEquiv (f := σ.toRingEquiv) fun a => fixes a a.2), h, rfl⟩

variable (𝒳) in
theorem nonempty_transversal : Nonempty (Transversal 𝒳) :=
  have := compactSpace_aut hP
  let ⟨T, closed, hT⟩ := exists_closed_transversal_aut hP (isClosed_stabilizer 𝒳 hg hP)
  ⟨T, closed.isCompact, hT⟩

theorem Transversal.existsUnique_smul_mem (T : Transversal 𝒳) (hX : X ∈ orbit 𝒳) :
    ∃! t : T.carrier, t.1⁻¹ • X ∈ curves 𝒳 := by
  obtain ⟨α, h⟩ := hX
  simpa only [smul_mem_iff_mem_stabilizer hg hP h] using T.existsUnique α⁻¹

end MainClauses.AnabelianReciprocity.Forms.Moduli.Components
