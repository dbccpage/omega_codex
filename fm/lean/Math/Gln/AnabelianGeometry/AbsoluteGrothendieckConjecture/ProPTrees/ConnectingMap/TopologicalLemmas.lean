import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.DefectIdentities

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {A : Type} [AddCommGroup A]

theorem isLocallyConstant_of_mul_right_invariant {U : Subgroup F} (hU : IsOpen (U : Set F)) {θ : F → A}
    (hθ : ∀ x, ∀ u ∈ U, θ (x * u) = θ x) : IsLocallyConstant θ := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun z => x⁻¹ * z) ⁻¹' (U : Set F), hU.preimage (continuous_const.mul continuous_id),
    by simp [U.one_mem], fun z hz => ?_⟩
  have e : z = x * (x⁻¹ * z) := by group
  rw [e]
  exact hθ x _ hz

theorem isLocallyConstant_of_mul_left_invariant {U : Subgroup F} (hU : IsOpen (U : Set F)) {θ : F → A}
    (hθ : ∀ x, ∀ u ∈ U, θ (u * x) = θ x) : IsLocallyConstant θ := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun z => z * x⁻¹) ⁻¹' (U : Set F), hU.preimage (continuous_id.mul continuous_const),
    by simp [U.one_mem], fun z hz => ?_⟩
  have e : z = (z * x⁻¹) * x := by group
  rw [e]
  exact hθ x _ hz

theorem isLocallyConstant_edge_of_forall {k : ℕ} (c : Fin k → F) (fE : procyclicCosetSpace c → A)
    (h : ∀ i, IsLocallyConstant fun x : F => fE ⟨i, (x : F ⧸ Cyc (c i))⟩) : IsLocallyConstant fE := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  rw [isOpen_sigma_iff]
  intro i
  rw [← (QuotientGroup.isQuotientMap_mk (Cyc (c i))).isOpen_preimage]
  exact (h i).isOpen_fiber y

theorem isLocallyConstant_cocycleDefect {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V] (v0 : V)
    (ψ : F → LocallyConstant V A) {U : Subgroup F} (hU : IsOpen (U : Set F))
    (hψ : ∀ g, ∀ u ∈ U, ψ (g * u) = ψ g) :
    IsLocallyConstant (fun q : F × F => cocycleDefect v0 ψ q.1 q.2) := by
  have h0 : IsLocallyConstant (fun g : F => ψ g v0) :=
    isLocallyConstant_of_mul_right_invariant hU (fun x u hu => by rw [hψ x u hu])
  have h1 : IsLocallyConstant (fun q : F × F => ψ q.1 v0) := h0.comp_continuous continuous_fst
  have h3 : IsLocallyConstant (fun q : F × F => ψ (q.1 * q.2) v0) :=
    h0.comp_continuous (continuous_fst.mul continuous_snd)
  have h2 : IsLocallyConstant (fun q : F × F => ψ q.2 (q.1⁻¹ • v0)) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro q0
    have hc : Continuous (fun q : F × F => q.1⁻¹ • v0) := continuous_fst.inv.smul continuous_const
    refine ⟨(fun q : F × F => q.1⁻¹ • v0) ⁻¹' ((ψ q0.2) ⁻¹' {ψ q0.2 (q0.1⁻¹ • v0)}) ∩
        (fun q : F × F => q0.2⁻¹ * q.2) ⁻¹' (U : Set F),
      ((ψ q0.2).isLocallyConstant.isOpen_fiber _).preimage hc |>.inter
        (hU.preimage (continuous_const.mul continuous_snd)), ⟨rfl, by simp [U.one_mem]⟩, ?_⟩
    rintro q ⟨hq1, hq2⟩
    have e : q.2 = q0.2 * (q0.2⁻¹ * q.2) := by group
    show ψ q.2 (q.1⁻¹ • v0) = ψ q0.2 (q0.1⁻¹ • v0)
    rw [e, hψ _ _ hq2]
    exact hq1
  exact (h1.add h2).sub h3

theorem additive_eqOn_cyc_of_apply_eq (c : F) (f1 f2 : F → A) (h1 : IsLocallyConstant fun z : Cyc c => f1 z)
    (h2 : IsLocallyConstant fun z : Cyc c => f2 z)
    (ha1 : ∀ x ∈ Cyc c, ∀ y ∈ Cyc c, f1 (x * y) = f1 x + f1 y)
    (ha2 : ∀ x ∈ Cyc c, ∀ y ∈ Cyc c, f2 (x * y) = f2 x + f2 y) (hc : f1 c = f2 c) :
    ∀ z ∈ Cyc c, f1 z = f2 z := by
  have hmem : ∀ j : ℤ, c ^ j ∈ Cyc c := fun j =>
    (Subgroup.le_topologicalClosure _) (Subgroup.zpow_mem_zpowers c j)
  have hcc : c ∈ Cyc c := by simpa using hmem 1
  have hci : c⁻¹ ∈ Cyc c := (Cyc c).inv_mem hcc
  have one1 : f1 1 = 0 := by
    have := ha1 1 (Cyc c).one_mem 1 (Cyc c).one_mem; rw [mul_one] at this; exact left_eq_add.mp this
  have one2 : f2 1 = 0 := by
    have := ha2 1 (Cyc c).one_mem 1 (Cyc c).one_mem; rw [mul_one] at this; exact left_eq_add.mp this
  have inv1 : f1 c⁻¹ = - f1 c := by
    have := ha1 c hcc c⁻¹ hci; rw [mul_inv_cancel, one1] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have inv2 : f2 c⁻¹ = - f2 c := by
    have := ha2 c hcc c⁻¹ hci; rw [mul_inv_cancel, one2] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hz : ∀ j : ℤ, f1 (c ^ j) = f2 (c ^ j) := by
    intro j
    induction j using Int.induction_on with
    | zero => simp [one1, one2]
    | succ i ih => rw [zpow_add_one, ha1 _ (hmem i) _ hcc, ha2 _ (hmem i) _ hcc, ih, hc]
    | pred i ih => rw [zpow_sub_one, ha1 _ (hmem _) _ hci, ha2 _ (hmem _) _ hci, ih, inv1, inv2, hc]
  let S : Set (Cyc c) := {z | f1 z = f2 z}
  have hS : IsClosed S := by
    have := (h1.sub h2).isClosed_fiber 0
    convert this using 1
    ext z
    simp [S, sub_eq_zero]
  intro z hzc
  have hcl : (⟨z, hzc⟩ : Cyc c) ∈ closure S := by
    rw [closure_subtype]
    have hzc' : z ∈ closure (Subgroup.zpowers c : Set F) := by
      rw [← Subgroup.topologicalClosure_coe]; exact hzc
    refine closure_mono ?_ hzc'
    rintro y ⟨j, rfl⟩
    exact ⟨⟨c ^ j, hmem j⟩, hz j, rfl⟩
  rw [hS.closure_eq] at hcl
  exact hcl
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
