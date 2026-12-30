import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.LevelExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.EdgelessGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MaximalProcyclic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.SingleClassCrossedMaps

namespace AbsoluteGrothendieck.LevelTreeComparison.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g k n : ℕ} {α β : Fin g → F} {x : Fin n → F} {G : CuspidalGraphOfGroups F k n}

theorem cj_eq_cj_of_inv_mul_mem {f f' : F} {X : Subgroup F} (h : f⁻¹ * f' ∈ X) : cj f' X = cj f X := by
  rw [← mul_inv_cancel_left f f', cj_mul_left, cj_eq_self_of_mem h]
theorem vertex_eq_of_conj_vertexGroup_le (hR : G.Rig) {v w : Fin (G.r + 1)} {f f' : F} (h : cj f (G.D v) ≤ cj f' (G.D w)) :
    v = w ∧ f⁻¹ * f' ∈ G.D w :=
  hR.1 v w _ fun d hd => by simpa [mul_assoc] using mem_cj_iff.1 (h (mul_mul_inv_mem_conjSubgroup f hd))
theorem conj_vertexGroup_eq_end_of_mem_edgeGroup (hR : G.Rig) {e : Fin k} {v : Fin (G.r + 1)} {f f' d : F} (h0 : d ≠ 1) (h1 : d ∈ cj f (Cyc (G.c e)))
    (h2 : d ∈ cj f' (G.D v)) :
    cj f' (G.D v) = cj f (G.D (G.vt e)) ∨ cj f' (G.D v) = cj (f * G.t e) (G.D (G.vo e)) := by
  rcases hR.2.1 e v (f⁻¹ * f') (f⁻¹ * d * f) (by simpa [mul_assoc, inv_mul_eq_one] using h0) (mem_cj_iff.1 h1)
    (by simpa [mul_assoc] using mem_cj_iff.1 h2) with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact Or.inl (cj_eq_cj_of_inv_mul_mem h)
  · exact Or.inr (cj_eq_cj_of_inv_mul_mem (by simpa [mul_assoc] using h))
theorem conj_vertexGroup_target_ne_origin (hR : G.Rig) (e : Fin k) (f : F) : cj f (G.D (G.vt e)) ≠ cj (f * G.t e) (G.D (G.vo e)) := fun h => by
  obtain ⟨h1, h2⟩ := vertex_eq_of_conj_vertexGroup_le hR h.le
  exact hR.2.2.1 e h1.symm (by rw [h1]; simpa using h2)
theorem conj_vertexGroup_eq_of_mem_legGroup (hR : G.Rig) {j : Fin n} {v : Fin (G.r + 1)} {f f' d : F} (h0 : d ≠ 1)
    (h1 : d ∈ cj f (Cyc (G.y (Sum.inr j)))) (h2 : d ∈ cj f' (G.D v)) :
    cj f' (G.D v) = cj f (G.D (G.vx (Sum.inr j))) := by
  obtain ⟨rfl, h⟩ := hR.2.2.2 j v (f⁻¹ * f') (f⁻¹ * d * f) (by simpa [mul_assoc, inv_mul_eq_one] using h0)
    (mem_cj_iff.1 h1) (by simpa [mul_assoc] using mem_cj_iff.1 h2)
  exact cj_eq_cj_of_inv_mul_mem h
theorem conj_flagGroup_le_conj_vertexGroup (hS : G.Str p x) (b : GraphFlag k n) (f : F) : cj f (Cyc (G.y b)) ≤ cj f (G.D (G.vx b)) :=
  cj_le_cj_iff.2 (procyclic_le_of_isClosed₄ (hS.1 _).1 (G.hy b))
theorem t_conj_flag_generator_eq_c_inv (hS : G.Str p x) (e : Fin k) : G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ = (G.c e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (hS.2.1 e)
theorem procyclic_inv_eq (a : F) : Cyc a⁻¹ = Cyc a := by rw [Cyc, Subgroup.zpowers_inv]; rfl
theorem conj_originFlagGroup_eq_conj_edgeGroup (hS : G.Str p x) (e : Fin k) (f : F) :
    cj (f * G.t e) (Cyc (G.y (Sum.inl (e, false)))) = cj f (Cyc (G.c e)) := by
  rw [cj_mul_left, ← Cyc_conj_eq_cj (G.t e), t_conj_flag_generator_eq_c_inv hS, procyclic_inv_eq]

theorem exists_coboundary_of_edge_function (hP : ProP p F) (hG : G.Good p x g) (hR : G.Rig) (h : Fin k → F → ZMod p)
    (h1 : ∀ e : Fin k, IsLocallyConstant (h e)) (h2 : ∀ (e : Fin k) (f : F), ∀ d ∈ Cyc (G.c e), h e (f * d) = h e f) :
    ∃ (φ : Subgroup F → ZMod p) (M : Subgroup F), IsOpen (M : Set F) ∧
      (∀ m ∈ M, ∀ (v : Fin (G.r + 1)) (f : F), φ (cj m (cj f (G.D v))) = φ (cj f (G.D v))) ∧
      ∀ (e : Fin k) (f : F), φ (cj f (G.D (G.vt e))) - φ (cj (f * G.t e) (G.D (G.vo e))) = h e f := by
  classical
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨e0⟩⟩
  · exact ⟨fun _ => 0, ⊤, isOpen_univ, fun _ _ _ _ => rfl, fun e => hk.elim e⟩
  obtain ⟨V, _, _, _, _, _, _, o, t, w, hT, a1, -, -, a4⟩ := Pt.pt_tree hP hG.1 hG.2.2.1 hG.2.2.2.2.1 e0
  let h' : procyclicCosetSpace G.c → ZMod p := fun a => Quotient.liftOn' a.2 (h a.1) fun f f' hf => by
    rw [← h2 a.1 f _ (QuotientGroup.leftRel_apply.1 hf), mul_inv_cancel_left]
  have hl : IsLocallyConstant h' := isLocallyConstant_of_forall_sigmaMk _ fun i s =>
    (QuotientGroup.isQuotientMap_mk (Cyc (G.c i))).isOpen_preimage.1 (h1 i s)
  obtain ⟨f0, hf0⟩ := hT.2.2.2.2.2.2 ⟨h', hl⟩
  obtain ⟨M, hM, -, hM2⟩ := Pt.pt_unif (A := F) (f0 : V → ZMod p) f0.isLocallyConstant
  let φ : Subgroup F → ZMod p := fun W =>
    if H : ∃ a : Fin (G.r + 1) × F, W = cj a.2 (G.D a.1) then f0 (H.choose.2 • w H.choose.1) else 0
  have hφ : ∀ (v : Fin (G.r + 1)) (f : F), φ (cj f (G.D v)) = f0 (f • w v) := fun v f => by
    have H : ∃ a : Fin (G.r + 1) × F, cj f (G.D v) = cj a.2 (G.D a.1) := ⟨(v, f), rfl⟩
    obtain ⟨b1, b2⟩ := vertex_eq_of_conj_vertexGroup_le hR H.choose_spec.le
    simp only [φ, dif_pos H]
    rw [← a1, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at b2
    rw [b2, ← b1]
  refine ⟨φ, M, hM, fun m hm v f => by rw [← cj_mul_left, hφ, hφ, mul_smul, hM2 m hm], fun e f => ?_⟩
  have h3 := hf0 (f • baseEdge G.c e)
  rw [hT.2.2.1, hT.2.2.2.1, (a4 e).1, (a4 e).2] at h3
  rw [hφ, hφ, mul_smul, h3]
  change h e (f * 1) = _
  rw [mul_one]

theorem conj_edgeGroup_eq_of_same_ends (hP : ProP p F) (hG : G.Good p x g) (hR : G.Rig) {e e' : Fin k} {f f' : F}
    (h : (cj f' (G.D (G.vt e')) = cj f (G.D (G.vt e)) ∧ cj (f' * G.t e') (G.D (G.vo e')) = cj (f * G.t e) (G.D (G.vo e))) ∨
      (cj f' (G.D (G.vt e')) = cj (f * G.t e) (G.D (G.vo e)) ∧ cj (f' * G.t e') (G.D (G.vo e')) = cj f (G.D (G.vt e)))) :
    cj f' (Cyc (G.c e')) = cj f (Cyc (G.c e)) := by
  classical
  by_contra hne
  obtain ⟨W, w1, w2, w3⟩ : ∃ W : Subgroup F, IsOpen (W : Set F) ∧ Cyc (G.c e) ≤ W ∧ ¬ (e' = e ∧ f⁻¹ * f' ∈ W) := by
    by_cases he : e' = e
    · subst he
      obtain ⟨W, w1, w2, w3⟩ := Pt.pt_sep (Cyc (G.c e')) (Subgroup.isClosed_topologicalClosure _) (f⁻¹ * f')
        fun h => hne (cj_eq_cj_of_inv_mul_mem h)
      exact ⟨W, w1, w2, fun h => w3 h.2⟩
    · exact ⟨⊤, isOpen_univ, le_top, fun h => he h.1⟩
  obtain ⟨φ, -, -, -, h3⟩ := exists_coboundary_of_edge_function hP hG hR (fun i a => if i = e ∧ f⁻¹ * a ∈ W then 1 else 0) (fun i => by
      refine (IsLocallyConstant.iff_exists_open _).2 fun a => ⟨(fun b => a⁻¹ * b) ⁻¹' W, w1.preimage (by fun_prop),
        by simp, fun b hb => ?_⟩
      rw [← mul_inv_cancel_left a b, ← mul_assoc]; simp only [W.mul_mem_cancel_right hb])
    fun i a d hd => by
      by_cases hi : i = e
      · subst hi; rw [← mul_assoc]; simp only [W.mul_mem_cancel_right (w2 hd)]
      · simp [hi]
  have a1 := h3 e f
  have a2 := h3 e' f'
  rw [if_neg w3] at a2
  rw [if_pos ⟨rfl, by simp⟩] at a1
  rcases h with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [b1, b2] at a2
  · exact one_ne_zero (a1.symm.trans a2)
  · rw [sub_eq_zero.1 a2, sub_self] at a1; exact zero_ne_one a1
end
end AbsoluteGrothendieck.LevelTreeComparison.Lv
