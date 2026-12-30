import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Rigidity.ProfiniteGroupLemmas

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups yG)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n k' n' : ℕ} {G : CuspidalGraphOfGroups F k n} {N : Subgroup F} {S : NodalGraphShape k' n'} {A : Grd N S}
  {pv : Fin (S.r + 1) → Fin (G.r + 1)} {fv : Fin (S.r + 1) → F} {pb : GraphFlag k' n' → GraphFlag k n} {fb : GraphFlag k' n' → F}

theorem conj_mem_of_mem_procyclic {H : Subgroup F} (hH : IsClosed (H : Set F)) {y z d : F} (hz : z ∈ Cyc y) (h : d⁻¹ * y * d ∈ H) :
    d⁻¹ * z * d ∈ H := by
  have hc : IsClosed (H.comap (MulAut.conj d⁻¹).toMonoidHom : Set F) :=
    hH.preimage (f := fun a : F => d⁻¹ * a * d⁻¹⁻¹) ((continuous_const.mul continuous_id).mul continuous_const)
  have := ProfiniteSurfaceGroupLocal.Malnormality.procyclic_le_of_isClosed₄ hc (a := y) (by simpa using h) hz
  simpa using this

theorem pow_mem_procyclic_pow {y z : F} (hz : z ∈ Cyc y) (m : ℕ) : z ^ m ∈ Cyc (y ^ m) :=
  map_mem_closure (f := fun a : F => a ^ m) (continuous_pow m) hz fun a ⟨i, hi⟩ =>
    ⟨i, by rw [← hi]; simp only [← zpow_natCast, ← zpow_mul, mul_comm]⟩

theorem covering_one_le_legs (hC : Cov G N S A pv fv pb fb) (hn : 1 ≤ n) : 1 ≤ n' := by
  obtain ⟨b, ⟨hb, -⟩, -⟩ := hC.2.2.2.1 (Sum.inr ⟨0, hn⟩) 1
  rcases b with ⟨e, c⟩ | j
  · obtain ⟨e1, h1, h2, -⟩ := hC.2.2.2.2.1 e
    cases c
    · rw [h2] at hb; cases hb
    · rw [h1] at hb; cases hb
  · exact j.pos

theorem covering_flag_over_leg (hC : Cov G N S A pv fv pb fb) {b : GraphFlag k' n'} {j : Fin n} (hb : pb b = Sum.inr j) :
    ∃ j' : Fin n', b = Sum.inr j' := by
  rcases b with ⟨e, c⟩ | j
  · obtain ⟨e1, h1, h2, -⟩ := hC.2.2.2.2.1 e
    cases c
    · rw [h2] at hb; cases hb
    · rw [h1] at hb; cases hb
  · exact ⟨j, rfl⟩

theorem covering_flag_over_edge (hC : Cov G N S A pv fv pb fb) {b : GraphFlag k' n'} {e : Fin k} (hb : pb b = Sum.inl (e, true)) :
    ∃ e' : Fin k', b = Sum.inl (e', true) ∧ pb (Sum.inl (e', false)) = Sum.inl (e, false) ∧
      (A.t e' : F) * fb (Sum.inl (e', false)) = fb (Sum.inl (e', true)) * G.t e := by
  rcases b with ⟨e', c⟩ | j
  · obtain ⟨e1, h1, h2, h3⟩ := hC.2.2.2.2.1 e'
    cases c
    · rw [h2] at hb; cases hb
    · rw [h1] at hb; cases hb; exact ⟨e', rfl, h2, h3⟩
  · obtain ⟨j1, h1⟩ := hC.2.2.2.2.2 j
    rw [h1] at hb; cases hb

theorem conj_mem_vertexGroup_covering_iff (hC : Cov G N S A pv fv pb fb) {w : Fin (S.r + 1)} {u a : N} {d : F} (hd : d ∈ G.D (pv w)) :
    ((u : F) * fv w * d)⁻¹ * a * (u * fv w * d) ∈ G.D (pv w) ↔ u⁻¹ * a * u ∈ A.D w := by
  rw [hC.1, ← mul_mem_cancel_left hd, ← mul_mem_cancel_right (inv_mem hd)]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  refine iff_of_eq (congrArg _ ?_)
  group

theorem covering_exists_flag_factor (hC : Cov G N S A pv fv pb fb) (b : GraphFlag k' n') {d : F} (hd : d ∈ G.D (pv (S.vx b))) (u : F) :
    ∃ c ∈ G.D (pv (S.vx b)), u * fv (S.vx b) * d = u * fb b * c :=
  ⟨_, mul_mem (inv_mem (hC.2.2.1 b).2.1) hd, by group⟩

theorem eq_const_of_graph_invariant {p : ℕ} (hC : Cov G N S A pv fv pb fb) (hS : S.IsStableConnectedWithLeg) (b : Fin (G.r + 1) → F → ZMod p)
    (h1 : ∀ u ∈ N, ∀ (v : Fin (G.r + 1)) (f : F), b v (u * f) = b v f)
    (h2 : ∀ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G.D v, b v (f * d) = b v f)
    (h3 : ∀ (e : Fin k) (f : F), b (G.vo e) (f * G.t e) = b (G.vt e) f) (v : Fin (G.r + 1)) (f : F) :
    b v f = b (pv 0) (fv 0) := by
  obtain ⟨w, ⟨rfl, u, hu, d, hd, rfl⟩, -⟩ := hC.2.1 v f
  rw [h2 _ _ _ hd, h1 _ hu]
  have h4 : ∀ c : GraphFlag k' n', b (pv (S.vx c)) (fv (S.vx c)) = b (G.vx (pb c)) (fb c) := fun c => by
    rw [(hC.2.2.1 c).1, ← h2 _ _ _ (hC.2.2.1 c).2.1, mul_inv_cancel_left]
  refine hS.2.2 {w | b (pv w) (fv w) = b (pv 0) (fv 0)} rfl (fun e' => ?_) w
  obtain ⟨e, e1, e2, e3⟩ := hC.2.2.2.2.1 e'
  have : b (pv (S.vo e')) (fv (S.vo e')) = b (pv (S.vt e')) (fv (S.vt e')) := by
    rw [h4, h4, e1, e2, ← h1 _ (A.t e').2, e3]
    exact h3 e _
  simp only [Set.mem_ofPred_eq, this]

theorem loop_element_not_mem_vertexGroup (hP : PresAll G) (e : Fin k) (h : G.vo e = G.vt e) : G.t e ∉ G.D (G.vt e) := by
  intro ht
  obtain ⟨a, ⟨-, -, h1, h2⟩, -⟩ := hP (Multiplicative (ZMod 2)) (fun _ => 1) (fun _ => Multiplicative.ofAdd 1)
    (fun v => IsLocallyConstant.const 1) fun e => by simp
  have h3 := (h1 _ ⟨_, ht⟩).symm.trans (h2 e)
  rw [h, mul_left_inj, mul_right_inj] at h3
  exact absurd (show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 from h3) (by decide)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
