import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.ConjugateVertexGroups

namespace AbsoluteGrothendieck.LevelTreeComparison.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g k n : ℕ} {α β : Fin g → F} {x : Fin n → F} {G : CuspidalGraphOfGroups F k n}

def PreservesGraphGenerators (G : CuspidalGraphOfGroups F k n) (κ : F ≃* F) : Prop := Continuous κ ∧ ∀ b : GraphFlag k n, ∃ (b' : GraphFlag k n) (f : F),
  b'.isLeft = b.isLeft ∧ (G.D (G.vx b)).map κ.toMonoidHom = cj f (G.D (G.vx b')) ∧ f⁻¹ * κ (G.y b) * f = G.y b'
theorem PreservesGraphGenerators.cyc {κ : F ≃* F} (h : PreservesGraphGenerators G κ) {a b f : F} (hf : f⁻¹ * κ a * f = b) :
    (Cyc a).map κ.toMonoidHom = cj f (Cyc b) := by
  rw [procyclic_map_of_continuous _ h.1, ← Cyc_conj_eq_cj, ← hf]; congr 1; simp [mul_assoc]
theorem PreservesGraphGenerators.orientation_map₂ {κ : F ≃* F} (h : PreservesGraphGenerators G κ) {V X : Subgroup F} {c : F} (o : IsFlagGenerator G V X c) :
    IsFlagGenerator G (V.map κ.toMonoidHom) (X.map κ.toMonoidHom) (κ c) := by
  obtain ⟨b, f, rfl, rfl, rfl⟩ := o
  obtain ⟨b', f', -, h1, h2⟩ := h.2 b
  exact ⟨b', κ f * f', by rw [map_cj_mulEquiv, h1, cj_mul_left], by rw [map_cj_mulEquiv, h.cyc h2, cj_mul_left], by
    rw [← h2]; simp [mul_assoc]⟩
theorem eq_on_cyc_of_eq_on_zpow {c : F} {φ ψ : F → F} (h1 : Continuous φ) (h2 : Continuous ψ) (h : ∀ m : ℤ, φ (c ^ m) = ψ (c ^ m))
    {d : F} (hd : d ∈ Cyc c) : φ d = ψ d :=
  closure_minimal (t := {a | φ a = ψ a}) (by rintro _ ⟨m, rfl⟩; exact h m) (isClosed_eq h1 h2) hd
variable (H : IsRigidMarkedGraph p α β x G)
include H
theorem PreservesGraphGenerators.ed {κ : F ≃* F} (h : PreservesGraphGenerators G κ) {C : Subgroup F} (hC : C ∈ conjCyclicGroups G.c) : C.map κ.toMonoidHom ∈ conjCyclicGroups G.c := by
  obtain ⟨e, f, rfl⟩ := hC
  obtain ⟨b', f', h0, -, h2⟩ := h.2 (Sum.inl (e, true))
  rw [map_cj_mulEquiv, CuspidalGraphOfGroups.c, h.cyc h2, ← cj_mul_left]
  rcases b' with ⟨e', _ | _⟩ | j
  · exact ⟨e', κ f * f' * (G.t e')⁻¹, by rw [← conj_originFlagGroup_eq_conj_edgeGroup H.hG.1, inv_mul_cancel_right]⟩
  · exact ⟨e', _, rfl⟩
  · simp at h0
theorem vertexGroups_eq_edge_ends_or_swap {e : Fin k} {f : F} {V1 V2 : Subgroup F} (h1 : V1 ∈ conjVertexGroups G) (h2 : V2 ∈ conjVertexGroups G) (hne : V1 ≠ V2)
    (l1 : cj f (Cyc (G.c e)) ≤ V1) (l2 : cj f (Cyc (G.c e)) ≤ V2) :
    (V1 = cj f (G.D (G.vt e)) ∧ V2 = cj (f * G.t e) (G.D (G.vo e))) ∨
      (V2 = cj f (G.D (G.vt e)) ∧ V1 = cj (f * G.t e) (G.D (G.vo e))) := by
  have a := (edgeGroup_two_ends H e f).2.2
  rcases a V1 h1 (flagGroup_inf_ne_bot_of_le H (Or.inl ⟨e, f, rfl⟩) l1) with b | b <;>
    rcases a V2 h2 (flagGroup_inf_ne_bot_of_le H (Or.inl ⟨e, f, rfl⟩) l2) with c | c
  exacts [absurd (b.trans c.symm) hne, Or.inl ⟨b, c⟩, Or.inr ⟨c, b⟩, absurd (b.trans c.symm) hne]
theorem edgeGroup_eq_of_le_two_vertexGroups {C C' V1 V2 : Subgroup F} (hC : C ∈ conjCyclicGroups G.c) (hC' : C' ∈ conjCyclicGroups G.c) (h1 : V1 ∈ conjVertexGroups G)
    (h2 : V2 ∈ conjVertexGroups G) (hne : V1 ≠ V2) (l1 : C ≤ V1) (l2 : C ≤ V2) (l3 : C' ≤ V1) (l4 : C' ≤ V2) : C' = C := by
  obtain ⟨e, f, rfl⟩ := hC
  obtain ⟨e', f', rfl⟩ := hC'
  refine conj_edgeGroup_eq_of_same_ends H.hP H.hG H.hR ?_
  rcases vertexGroups_eq_edge_ends_or_swap H h1 h2 hne l1 l2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases vertexGroups_eq_edge_ends_or_swap H h1 h2 hne l3 l4 with ⟨c, d⟩ | ⟨c, d⟩ <;>
    simp only [← a, ← b, ← c, ← d, and_self, true_or, or_true]
theorem map_eq_self_of_fixes_flag_vertex {κ : F ≃* F} (h : PreservesGraphGenerators G κ) {X V : Subgroup F} (hX : X ∈ conjCyclicGroups G.c ∪ conjCyclicGroups x) (hV : V ∈ conjVertexGroups G)
    (hl : X ≤ V) (a1 : X.map κ.toMonoidHom = X) (a2 : V.map κ.toMonoidHom = V) {d : F} (hd : d ∈ X) : κ d = d := by
  obtain ⟨c, o⟩ := exists_isFlagGenerator H hX hV hl
  have o' := h.orientation_map₂ o
  rw [a1, a2] at o'
  rw [o.cyc] at hd
  exact eq_on_cyc_of_eq_on_zpow (ψ := id) h.1 continuous_id (fun m => by rw [map_zpow, isFlagGenerator_unique H o' o]; rfl) hd
theorem map_eq_inv_of_swaps_vertexGroups {κ : F ≃* F} (h : PreservesGraphGenerators G κ) {C V1 V2 : Subgroup F} (hC : C ∈ conjCyclicGroups G.c) (h1 : V1 ∈ conjVertexGroups G)
    (h2 : V2 ∈ conjVertexGroups G) (hne : V1 ≠ V2) (l1 : C ≤ V1) (l2 : C ≤ V2) (a1 : V1.map κ.toMonoidHom = V2)
    (a2 : V2.map κ.toMonoidHom = V1) {d : F} (hd : d ∈ C) : κ d = d⁻¹ := by
  have a3 : C.map κ.toMonoidHom = C := edgeGroup_eq_of_le_two_vertexGroups H hC (h.ed H hC) h1 h2 hne l1 l2 (a2 ▸ Subgroup.map_mono l2)
    (a1 ▸ Subgroup.map_mono l1)
  obtain ⟨e, f, rfl⟩ := hC
  obtain ⟨o1, o2, -⟩ := edgeGroup_two_ends H e f
  have o3 := h.orientation_map₂ o1
  rw [a3] at o3
  have o4 : κ (f * G.c e * f⁻¹) = (f * G.c e * f⁻¹)⁻¹ := by
    rcases vertexGroups_eq_edge_ends_or_swap H h1 h2 hne l1 l2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [← a, a1, b] at o3; exact isFlagGenerator_unique H o3 o2
    · rw [← a, a2, b] at o3; exact isFlagGenerator_unique H o3 o2
  rw [o1.cyc] at hd
  exact eq_on_cyc_of_eq_on_zpow (ψ := fun a => a⁻¹) h.1 continuous_inv (fun m => by rw [map_zpow, o4, inv_zpow]) hd
omit H in
theorem isLocallyConstant_of_open_left_invariant {Y : Type} {U : Subgroup F} (hU : IsOpen (U : Set F)) {a : F → Y} (h : ∀ u ∈ U, ∀ f : F, a (u * f) = a f) :
    IsLocallyConstant a :=
  (IsLocallyConstant.iff_exists_open _).2 fun f => ⟨(fun b => b * f⁻¹) ⁻¹' U, hU.preimage (by fun_prop), by simp,
    fun b hb => by rw [← h _ hb f, inv_mul_cancel_right]⟩
theorem conjVertexGroups_iff_of_edge_invariant {U : Subgroup F} (hU : IsOpen (U : Set F)) (b : Subgroup F → Prop)
    (h1 : ∀ V ∈ conjVertexGroups G, ∀ u ∈ U, b (cj u V) ↔ b V)
    (h2 : ∀ C ∈ conjCyclicGroups G.c, ∀ V1 ∈ conjVertexGroups G, ∀ V2 ∈ conjVertexGroups G, C ≤ V1 → C ≤ V2 → (b V1 ↔ b V2)) :
    ∀ V1 ∈ conjVertexGroups G, ∀ V2 ∈ conjVertexGroups G, b V1 ↔ b V2 := by
  classical
  rintro _ ⟨v, f, rfl⟩ _ ⟨w, f', rfl⟩
  have := H.hG.2.2.1 (fun v f => if b (cj f (G.D v)) then 1 else 0)
    (fun v => isLocallyConstant_of_open_left_invariant hU fun u hu f => by simp only [cj_mul_left, h1 _ ⟨v, f, rfl⟩ u hu])
    (fun v f d hd => by simp only [cj_mul_left, cj_eq_self_of_mem hd]) (fun e f => by
      obtain ⟨o1, o2, -⟩ := edgeGroup_two_ends H e f
      simp only [h2 _ ⟨e, f, rfl⟩ _ o1.vt _ o2.vt (o1.le H) (o2.le H)]) v w f f'
  by_cases a : b (cj f (G.D v)) <;> by_cases c : b (cj f' (G.D w)) <;> simp_all
theorem sum_vertex_eulerChar_add_two : ∑ v : Fin (G.r + 1), (2 * G.gv v + G.nv v - 2) + 2 = 2 * g + n := by
  have h1 : ∑ v : Fin (G.r + 1), G.nv v = 2 * k + n := by
    have := Fintype.card_congr ((Equiv.sigmaCongrRight G.ev).trans (Equiv.sigmaFiberEquiv G.vx))
    simpa [mul_comm] using this
  have h2 : ∑ v : Fin (G.r + 1), (2 * G.gv v + G.nv v - 2 + 2) = ∑ v : Fin (G.r + 1), (2 * G.gv v + G.nv v) :=
    Finset.sum_congr rfl fun v _ => by have := (H.hG.1.1 v).2.1.2.1; omega
  have h3 : _ = _ := H.hG.2.2.2.1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega
end
end AbsoluteGrothendieck.LevelTreeComparison.Lv
