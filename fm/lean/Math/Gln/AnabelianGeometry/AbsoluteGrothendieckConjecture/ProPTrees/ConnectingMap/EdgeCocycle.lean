import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.TopologicalLemmas

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {R : Type} [CommRing R]
  {k : ℕ} (c : Fin k → F) (T χ : Fin k → F → R)
  (hT : ∀ i x, ∀ y ∈ Cyc (c i), T i (x * y) = T i x + χ i y)

def edgeDifference (g : F) (e : procyclicCosetSpace c) : R :=
  Quotient.liftOn' e.2 (fun x => T e.1 x - T e.1 (g⁻¹ * x)) (fun x y hxy => by
    rw [QuotientGroup.leftRel_apply] at hxy
    have e1 : y = x * (x⁻¹ * y) := by group
    have e2 : g⁻¹ * y = g⁻¹ * x * (x⁻¹ * y) := by group
    show T e.1 x - T e.1 (g⁻¹ * x) = T e.1 y - T e.1 (g⁻¹ * y)
    rw [e2, e1, hT _ _ _ hxy, ← e1, hT _ _ _ hxy]
    ring)

theorem edgeDifference_mk (g : F) (i : Fin k) (x : F) :
    edgeDifference c T χ hT g ⟨i, (x : F ⧸ Cyc (c i))⟩ = T i x - T i (g⁻¹ * x) := rfl

theorem exists_edge_eq_mk (e : procyclicCosetSpace c) : ∃ (i : Fin k) (x : F), e = ⟨i, (x : F ⧸ Cyc (c i))⟩ := by
  obtain ⟨i, q⟩ := e
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨i, x, rfl⟩

theorem smul_edge_mk (g : F) (i : Fin k) (x : F) :
    g • (⟨i, (x : F ⧸ Cyc (c i))⟩ : procyclicCosetSpace c) = ⟨i, ((g * x : F) : F ⧸ Cyc (c i))⟩ := by
  show (⟨i, g • (x : F ⧸ Cyc (c i))⟩ : procyclicCosetSpace c) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul]

theorem baseEdge_eq_mk_one (i : Fin k) : baseEdge c i = ⟨i, ((1 : F) : F ⧸ Cyc (c i))⟩ := rfl

variable (hTl : ∀ i, IsLocallyConstant (T i))

def edgeCocycle (θ : Fin k → R) (g : F) : LocallyConstant (procyclicCosetSpace c) R where
  toFun e := θ e.1 * edgeDifference c T χ hT g e
  isLocallyConstant := isLocallyConstant_edge_of_forall c _ (fun i => by
    show IsLocallyConstant fun x : F => θ i * (T i x - T i (g⁻¹ * x))
    exact IsLocallyConstant.mul (IsLocallyConstant.const _) ((hTl i).sub
      ((hTl i).comp_continuous (continuous_const.mul continuous_id))))

theorem edgeCocycle_apply (θ : Fin k → R) (g : F) (e : procyclicCosetSpace c) :
    edgeCocycle c T χ hT hTl θ g e = θ e.1 * edgeDifference c T χ hT g e := rfl

theorem phi_crossed (θ : Fin k → R) (g g' : F) (e : procyclicCosetSpace c) :
    edgeCocycle c T χ hT hTl θ (g * g') e = edgeCocycle c T χ hT hTl θ g e + edgeCocycle c T χ hT hTl θ g' (g⁻¹ • e) := by
  obtain ⟨i, x, rfl⟩ := exists_edge_eq_mk c e
  rw [smul_edge_mk]
  simp only [edgeCocycle_apply, edgeDifference_mk, mul_inv_rev, mul_assoc]
  ring

theorem edgeCocycle_one (θ : Fin k → R) : edgeCocycle c T χ hT hTl θ 1 = 0 := by
  ext e
  obtain ⟨i, x, rfl⟩ := exists_edge_eq_mk c e
  simp [edgeCocycle_apply, edgeDifference_mk]

theorem edgeCocycle_mul_of_mem (θ : Fin k → R) {U : Subgroup F} (hU : ∀ i x, ∀ u ∈ U, T i (u * x) = T i x)
    (g : F) (u : F) (hu : u ∈ U) : edgeCocycle c T χ hT hTl θ (g * u) = edgeCocycle c T χ hT hTl θ g := by
  ext e
  obtain ⟨i, x, rfl⟩ := exists_edge_eq_mk c e
  simp only [edgeCocycle_apply, edgeDifference_mk, mul_inv_rev, mul_assoc]
  rw [hU i _ _ (U.inv_mem hu)]

theorem edgeCocycle_generator_base (θ : Fin k → R) (hχ : ∀ i, χ i (c i) = 1) (i : Fin k) :
    edgeCocycle c T χ hT hTl θ (c i) (baseEdge c i) = θ i := by
  rw [baseEdge_eq_mk_one, edgeCocycle_apply, edgeDifference_mk, mul_one]
  have hc : c i ∈ Cyc (c i) := (Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers (c i))
  have h := hT i (c i)⁻¹ (c i) hc
  rw [inv_mul_cancel, hχ i] at h
  rw [h]
  ring
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
