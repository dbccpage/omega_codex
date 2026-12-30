import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section
variable {F B : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

theorem self_mem_procyclic₂ (x : F) : x ∈ Cyc x := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)

theorem procyclic_le_of_isClosed {K : Subgroup F} (hK : IsClosed (K : Set F)) {x : F} (h : x ∈ K) : Cyc x ≤ K :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h) hK

theorem procyclic_le_procyclic_of_mem {x y : F} (h : x ∈ Cyc y) : Cyc x ≤ Cyc y := procyclic_le_of_isClosed (Subgroup.isClosed_topologicalClosure _) h

theorem map_mem_procyclic_map₂ (φ : F →* B) (hφ : Continuous φ) {x y : F} (hy : y ∈ Cyc x) : φ y ∈ Cyc (φ x) :=
  procyclic_le_of_isClosed (K := (Cyc (φ x)).comap φ) ((Subgroup.isClosed_topologicalClosure _).preimage hφ) (self_mem_procyclic₂ (φ x)) hy

theorem procyclic_map_eq_of_eq (φ : F →* B) (hφ : Continuous φ) {x y : F} (h : Cyc x = Cyc y) : Cyc (φ x) = Cyc (φ y) :=
  le_antisymm (procyclic_le_procyclic_of_mem (map_mem_procyclic_map₂ φ hφ (h ▸ self_mem_procyclic₂ x))) (procyclic_le_procyclic_of_mem (map_mem_procyclic_map₂ φ hφ (h ▸ self_mem_procyclic₂ y)))

theorem conj_mem_procyclic_conj₄ (t : F) {x y : F} (hy : y ∈ Cyc x) : t * y * t⁻¹ ∈ Cyc (t * x * t⁻¹) :=
  map_mem_procyclic_map₂ (MulAut.conj t).toMonoidHom (show Continuous fun z : F => t * z * t⁻¹ by fun_prop) hy

theorem procyclic_conj_eq_of_eq (t : F) {x y : F} (h : Cyc x = Cyc y) : Cyc (t * x * t⁻¹) = Cyc (t * y * t⁻¹) :=
  procyclic_map_eq_of_eq (MulAut.conj t).toMonoidHom (show Continuous fun z : F => t * z * t⁻¹ by fun_prop) h

theorem mem_procyclic_conj_iff (t c d : F) : d ∈ Cyc (t * c * t⁻¹) ↔ t⁻¹ * d * t ∈ Cyc c := by
  constructor
  · intro h
    have := conj_mem_procyclic_conj₄ t⁻¹ h
    rwa [inv_inv, show t⁻¹ * (t * c * t⁻¹) * t = c by group] at this
  · intro h
    have := conj_mem_procyclic_conj₄ t h
    rwa [show t * (t⁻¹ * d * t) * t⁻¹ = d by group] at this

theorem procyclic_inv₂ (x : F) : Cyc x⁻¹ = Cyc x :=
  le_antisymm (procyclic_le_procyclic_of_mem (inv_mem (self_mem_procyclic₂ x))) (procyclic_le_procyclic_of_mem (inv_mem_iff.1 (self_mem_procyclic₂ x⁻¹) |> fun h => by
    simpa using inv_mem (self_mem_procyclic₂ x⁻¹)))

theorem procyclic_conj_onto_iff (f a b : F) : Onto 1 f (Cyc a) (Cyc b) ↔ Cyc a = Cyc (f * b * f⁻¹) := by
  rw [Subgroup.ext_iff]
  exact forall_congr' fun d => by rw [mem_procyclic_conj_iff]; rfl

theorem mem_procyclic_subtype_iff {V : Subgroup F} (a b : V) : a ∈ Cyc b ↔ (a : F) ∈ Cyc (b : F) := by
  have h1 : a ∈ Cyc b ↔ a ∈ closure ((Subgroup.zpowers b : Subgroup V) : Set V) := Iff.rfl
  have h2 : (a : F) ∈ Cyc (b : F) ↔ (a : F) ∈ closure ((Subgroup.zpowers (b : F) : Subgroup F) : Set F) := Iff.rfl
  have h3 : (Subtype.val : V → F) '' ((Subgroup.zpowers b : Subgroup V) : Set V) =
      ((Subgroup.zpowers (b : F) : Subgroup F) : Set F) := by
    ext z
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k, rfl⟩, rfl⟩
  rw [h1, h2, ← h3]
  exact closure_subtype

theorem map_eq_one_of_mem_procyclic {P : Type} [Group P] (ψ : F →* P) (hψ : IsLocallyConstant ψ) {a y : F} (ha : ψ a = 1)
    (hy : y ∈ Cyc a) : ψ y = 1 :=
  procyclic_le_of_isClosed (K := ψ.ker) (hψ.isClosed_fiber 1) ha hy

theorem eq_one_of_mem_procyclic_of_characters [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {u z : F} (hu : u ∈ Cyc z)
    (h : ∀ m : ℕ, 0 < m → ∃ χ : F →* Multiplicative (ZMod m), IsLocallyConstant χ ∧
      χ z = Multiplicative.ofAdd 1 ∧ χ u = 1) : u = 1 := by
  by_contra hne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := u)) (Set.mem_compl_singleton_iff.2 (Ne.symm hne))
  have hfi : Subgroup.FiniteIndex N.toSubgroup := N.toOpenSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨χ, hχ, hz, h1⟩ := h N.toSubgroup.index (Nat.pos_of_ne_zero hfi.index_ne_zero)
  have ho : IsOpen ({x : F | u⁻¹ * x ∈ N.toSubgroup} ∩ {x : F | χ x = 1}) :=
    (N.toOpenSubgroup.isOpen.preimage (continuous_const.mul continuous_id)).inter (hχ.isOpen_fiber 1)
  obtain ⟨_, ⟨h2, h3⟩, a, rfl⟩ := mem_closure_iff.1 (show u ∈ closure (Subgroup.zpowers z : Set F) from hu) _ ho
    ⟨by simpa using N.toSubgroup.one_mem, h1⟩
  have h4 : χ (z ^ a) = 1 := h3
  rw [map_zpow, hz, ← ofAdd_zsmul, zsmul_one, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
  obtain ⟨c, rfl⟩ := h4
  have h5 : z ^ ((N.toSubgroup.index : ℤ) * c) ∈ N.toSubgroup := by
    rw [zpow_mul, zpow_natCast]
    exact zpow_mem (N.toSubgroup.pow_index_mem z) c
  have h6 : u⁻¹ * z ^ ((N.toSubgroup.index : ℤ) * c) ∈ N.toSubgroup := h2
  have h7 : u ∈ N.toSubgroup := inv_mem_iff.1 ((mul_mem_cancel_right h5).1 h6)
  exact hN h7 rfl
end

theorem exists_values_by_height_recursion {V B X : Type} [Finite V] (vx : B → V) (ht : V → ℕ) (b0 : V → B) (hb : ∀ v : V, vx (b0 v) = v)
    (Good : V → (B → X) → Prop) (pres : V → (B → X) → X)
    (hG : ∀ (v : V) (u u' : B → X), (∀ b : B, vx b = v → u b = u' b) → Good v u → Good v u')
    (hP : ∀ (v : V) (u u' : B → X), (∀ b : B, ht (vx b) < ht v → u b = u' b) → pres v u = pres v u')
    (u0 : B → X) (h0 : ∀ v : V, Good v u0)
    (hs : ∀ (v : V) (u : B → X), (∀ w : V, Good w u) → ∃ u' : B → X, Good v u' ∧ u' (b0 v) = pres v u) :
    ∃ u : B → X, (∀ v : V, Good v u) ∧ ∀ v : V, u (b0 v) = pres v u := by
  have key : ∀ N : ℕ, ∃ u : B → X, (∀ v : V, Good v u) ∧ ∀ v : V, ht v < N → u (b0 v) = pres v u := by
    intro N
    induction N with
    | zero => exact ⟨u0, h0, fun v h => absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨u, hu, hv⟩ := ih
      choose U hU1 hU2 using fun v : V => hs v u hu
      refine ⟨fun b => if ht (vx b) = N then U (vx b) b else u b, fun v => ?_, fun v hN => ?_⟩
      · by_cases h : ht v = N
        · exact hG v _ _ (fun b hb' => by subst hb'; simp only [if_pos h]) (hU1 v)
        · exact hG v _ _ (fun b hb' => by subst hb'; simp only [if_neg h]) (hu v)
      · rw [← hP v u _ (fun b hb' => by rw [if_neg (by omega)])]
        by_cases h : ht v = N
        · simp only [hb, if_pos h, hU2]
        · simp only [hb, if_neg h]
          exact hv v (by omega)
  obtain ⟨N, hN⟩ := (Set.finite_range ht).bddAbove
  obtain ⟨u, h1, h2⟩ := key (N + 1)
  exact ⟨u, h1, fun v => h2 v (Nat.lt_succ_of_le (hN ⟨v, rfl⟩))⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching
