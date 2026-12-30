import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.InvariantFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.VertexFlagGroups

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem levelIdentification_acyclic [CompactSpace π.ker] (c : Cx π x N N') (L : Lv x N) (hL : LIs π L) {k : ℕ} (G : CuspidalGraphOfGroups L.F1 k L.n1)
    {A : Fin (G.r + 1) → Subgroup π.ker} {X : GraphFlag k L.n1 → Subgroup π.ker} (h : Sys π x N N' G.vx A X)
    (hD : ∀ v : Fin (G.r + 1), L.pre (G.D v) = Im p N (A v))
    (hy : ∀ b : GraphFlag k L.n1, L.pre (Cyc (G.y b)) = Im p N (X b))
    (hr : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1)
    (he : ∀ e : Fin k, ∃ u : N, L.q u = G.t e ∧ X (Sum.inl (e, true)) = cj (u : π.ker) (X (Sum.inl (e, false))) ∧
      cj (u : π.ker) (A (G.vo e)) ≠ A (G.vt e)) (hCu : LevelCusps₂ π x N' = ∅)
    (hc : ∀ (U : Subgroup π.ker) (b : Subgroup π.ker → Prop), IsOpen (U : Set π.ker) → U ≤ N' →
      (∀ V ∈ LevelVertices₂ π x N', ∀ u ∈ U, b (cj u V) ↔ b V) →
      (∀ C ∈ LevelEdges₂ π x N', ∀ V1 ∈ LevelVertices₂ π x N', ∀ V2 ∈ LevelVertices₂ π x N', C ≤ V1 → C ≤ V2 → (b V1 ↔ b V2)) →
      ∀ V1 ∈ LevelVertices₂ π x N', ∀ V2 ∈ LevelVertices₂ π x N', b V1 ↔ b V2)
    (hX : ∀ (U : Subgroup π.ker) (η : Subgroup π.ker → Subgroup π.ker → ZMod p), IsOpen (U : Set π.ker) → U ≤ N' →
      (∀ C V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 → η C V1 + η C V2 = 0 ∧ ∀ u ∈ U, η (cj u C) (cj u V1) = η C V1) →
      ∃ (f : Subgroup π.ker → ZMod p) (U2 : Subgroup π.ker), IsOpen (U2 : Set π.ker) ∧ U2 ≤ U ∧
        (∀ V ∈ LevelVertices₂ π x N', ∀ u ∈ U2, f (cj u V) = f V) ∧
        ∀ C V1 V2 : Subgroup π.ker, Ends π x N' C V1 V2 → f V2 - f V1 = η C V2) : NodalSurfaceGroup.JumpMapSurjective p G := by
  classical
  intro b b1 b2
  have hU := hL.2.1
  have hn : L.n1 = 0 := hL.2.2.2.2.2.1.1
  let H : GraphFlag k L.n1 → L.F1 → ZMod p := fun φ f => match φ with
    | Sum.inl (e, false) => -b e (f * (G.t e)⁻¹)
    | Sum.inl (e, true) => b e f
    | Sum.inr _ => 0
  have H1 : ∀ φ, IsLocallyConstant (H φ) := by
    rintro (⟨e, _ | _⟩ | j)
    · exact ((b1 e).comp_continuous (continuous_id.mul continuous_const)).neg
    · exact b1 e
    · exact IsLocallyConstant.const _
  have H2 : ∀ φ f, ∀ d ∈ Cyc (G.y φ), H φ (f * d) = H φ f := by
    rintro (⟨e, _ | _⟩ | j) f d hd
    · have := b2 e (f * (G.t e)⁻¹) (G.t e * d * (G.t e)⁻¹) ((LevelTreeComparison.Gd.mem_cyc_edge_iff_halfEdge hr e false _).2 (by
        simpa [LevelTreeComparison.Gd.halfEdgeConjugator, mul_assoc] using hd))
      show -b e _ = -b e _
      rw [← this]
      congr 2
      group
    · exact b2 e f d hd
    · rfl
  obtain ⟨U, U1, U2⟩ := id_open H H1
  let η : Subgroup π.ker → Subgroup π.ker → ZMod p := fun Y W =>
    if hh : ∃ a : GraphFlag k L.n1 × N, Y = cj (a.2 : π.ker) (X a.1) ∧ W = cj (a.2 : π.ker) (A (G.vx a.1)) then
      H hh.choose.1 (L.q hh.choose.2) else 0
  have η1 : ∀ (φ : GraphFlag k L.n1) (u : N), η (cj (u : π.ker) (X φ)) (cj (u : π.ker) (A (G.vx φ))) = H φ (L.q u) := by
    intro φ u
    have hh : ∃ a : GraphFlag k L.n1 × N, cj (u : π.ker) (X φ) = cj (a.2 : π.ker) (X a.1) ∧
      cj (u : π.ker) (A (G.vx φ)) = cj (a.2 : π.ker) (A (G.vx a.1)) := ⟨(φ, u), rfl, rfl⟩
    simp only [η, dif_pos hh]
    obtain ⟨e1, e2⟩ := hh.choose_spec
    generalize hh.choose = a at e1 e2
    obtain ⟨ψ, w⟩ := a
    obtain rfl : φ = ψ := (h.2.2 _ (c.conj_mem_levelFlags_of_pair u.2 (h.2.1 φ).1) _ (c.conj_mem_levelVertices_of_pair u.2 (h.1 _)) (cj_le_cj_iff.2 (h.2.1 φ).2.1)
      (id_Im_ne u.2 (h.2.1 φ).2.2)).unique ⟨u, u.2, rfl, rfl⟩ ⟨w, w.2, e1, e2⟩
    have e3 : L.q (u⁻¹ * w) ∈ Cyc (G.y φ) := by
      rw [← mem_pre', hy]
      exact Subgroup.mem_sup_left ⟨(u⁻¹ * w).2, mem_normaliser_iff_conj_eq.2 (by
        rw [Subgroup.coe_mul, cj_mul_left, ← e1, Subgroup.coe_inv, cj_inv_cj₂])⟩
    rw [← H2 φ (L.q u) _ e3, ← map_mul, mul_inv_cancel_left]
  have η0 : ∀ Y W, (¬ ∃ a : GraphFlag k L.n1 × N, Y = cj (a.2 : π.ker) (X a.1) ∧ W = cj (a.2 : π.ker) (A (G.vx a.1))) →
    η Y W = 0 := fun Y W hh => dif_neg hh
  clear_value η
  have η2 : ∀ s ∈ L.pre U, ∀ Y W, η (cj s Y) (cj s W) = η Y W := by
    intro s hs Y W
    obtain ⟨s1, s2⟩ := (mem_levelPreimage_iff L).1 hs
    by_cases hh : ∃ a : GraphFlag k L.n1 × N, Y = cj (a.2 : π.ker) (X a.1) ∧ W = cj (a.2 : π.ker) (A (G.vx a.1))
    · obtain ⟨⟨φ, u⟩, rfl, rfl⟩ := hh
      rw [← cj_mul_left, ← cj_mul_left, η1]
      exact (η1 φ (⟨s, s1⟩ * u)).trans (by rw [map_mul, U2 _ s2])
    · rw [η0 _ _ hh, η0]
      rintro ⟨⟨φ, u⟩, e1, e2⟩
      exact hh ⟨(φ, (⟨s, s1⟩ : N)⁻¹ * u), by rw [Subgroup.coe_mul, cj_mul_left, ← e1]; exact (cj_inv_cj₂ _ _).symm,
        by rw [Subgroup.coe_mul, cj_mul_left, ← e2]; exact (cj_inv_cj₂ _ _).symm⟩
  choose u u0 u1 u2 using he
  have en : ∀ (e : Fin k) (m : N), Ends π x N' (cj (m : π.ker) (X (Sum.inl (e, true))))
      (cj ((m * u e : N) : π.ker) (A (G.vo e))) (cj (m : π.ker) (A (G.vt e))) := fun e m => by
    rw [Subgroup.coe_mul, cj_mul_left]
    exact c.id_jEn m.2 ⟨(h.2.1 _).1.resolve_right (by rw [hCu]; exact id), c.conj_mem_levelVertices_of_pair (u e).2 (h.1 _), h.1 _, u2 e,
      by rw [u1]; exact cj_le_cj_iff.2 (h.2.1 (Sum.inl (e, false))).2.1, (h.2.1 (Sum.inl (e, true))).2.1⟩
  have η3 : ∀ (e : Fin k) (m : N), η (cj (m : π.ker) (X (Sum.inl (e, true))))
      (cj ((m * u e : N) : π.ker) (A (G.vo e))) = -b e (L.q m) := fun e m => by
    rw [u1, ← cj_mul_left]
    refine (η1 (Sum.inl (e, false)) (m * u e)).trans ?_
    show -b e _ = _
    rw [map_mul, u0, mul_inv_cancel_right]
  have oU : IsOpen (L.pre U : Set π.ker) := hL.1.isOpenEmbedding_subtypeVal.isOpenMap _ (U1.preimage hU.1)
  have η4 : ∀ Y V1 V2 : Subgroup π.ker, Ends π x N' Y V1 V2 → η Y V1 + η Y V2 = 0 := by
    intro Y V1 V2 hY
    by_cases hi : Im p N Y = Op p N
    · rw [η0, η0, add_zero] <;> rintro ⟨⟨φ, w⟩, e1, -⟩ <;> exact id_Im_ne w.2 (h.2.1 φ).2.2 (e1 ▸ hi)
    obtain ⟨e, m, rfl⟩ : ∃ (e : Fin k) (m : N), Y = cj (m : π.ker) (X (Sum.inl (e, true))) := by
      obtain ⟨⟨e, _ | _⟩ | j, ⟨w, hw, e1, -⟩, -⟩ := h.2.2 Y (Or.inl hY.1) V1 hY.2.1 hY.2.2.2.2.1 hi
      · exact ⟨e, ⟨w, hw⟩ * (u e)⁻¹, by rw [u1, Subgroup.coe_mul, cj_mul_left, Subgroup.coe_inv, cj_inv_cj₂]; exact e1⟩
      · exact ⟨e, ⟨w, hw⟩, e1⟩
      · exact absurd j.pos (by omega)
    have e1 : η _ (cj (m : π.ker) (A (G.vt e))) = b e (L.q m) := η1 (Sum.inl (e, true)) m
    rcases c.id_two hY (en e m) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [e1, η3] <;> simp
  obtain ⟨f, U3, o3, l3, f1, f2⟩ := hX (L.pre U ⊓ N') η (oU.inter c.op) inf_le_right fun Y V1 V2 hY =>
    ⟨η4 Y V1 V2 hY, fun s hs => η2 s hs.1 _ _⟩
  obtain ⟨j, hj⟩ := id_pow hL.2.2.1 U1
  have f3 := id_inv c hL.1 (pre_leN L U) j (fun g hg => (mem_pre' L (⟨g, hg⟩ ^ p ^ j)).2 (by
    rw [map_pow]; exact hj _)) o3 (l3.trans inf_le_left) (l3.trans inf_le_right) f f1
    (fun s hs C V1 V2 hC => by rw [f2 _ _ _ (c.id_jEn (pre_leN L U hs) hC), f2 _ _ _ hC, η2 s hs]) hc
  have f4 : ∀ (v : Fin (G.r + 1)) (m m' : N), L.q (m⁻¹ * m') ∈ G.D v →
      f (cj (m' : π.ker) (A v)) = f (cj (m : π.ker) (A v)) := fun v m m' hm => by
    rw [← mem_pre', hD] at hm
    obtain ⟨o, ho, a, ha, e⟩ := id_mem_Im.1 hm
    have e3 : (m' : π.ker) = m * o * (m : π.ker)⁻¹ * (m * a) := by
      rw [mul_assoc, inv_mul_cancel_left, mul_assoc, ← e]; simp
    rw [e3, cj_mul_left, cj_mul_left (m : π.ker) a, mem_normaliser_iff_conj_eq.1 ha.2]
    exact f3 _ (conj_mem_proPResidual (Subgroup.le_normalizer m.2) ho) _ (c.conj_mem_levelVertices_of_pair m.2 (h.1 v))
  choose sc hsc using hU.2.1
  have f5 : ∀ (v : Fin (G.r + 1)) (m : N), f (cj (sc (L.q m) : π.ker) (A v)) = f (cj (m : π.ker) (A v)) :=
    fun v m => f4 v _ _ (by rw [map_mul, hsc, map_inv, inv_mul_cancel]; exact one_mem _)
  refine ⟨fun v y => f (cj (sc y : π.ker) (A v)), fun v s => ?_, fun v y d hd => f4 v _ _ ?_, fun e y => ?_⟩
  · have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hL.1).isCompact
    rw [← (hU.1.isClosedMap.isQuotientMap hU.1 hU.2.1).isOpen_preimage]
    have lc : IsLocallyConstant fun m : N => f (cj (sc (L.q m) : π.ker) (A v)) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun m => ?_
      have o4 : IsOpen {m' : N | (m' : π.ker) * (m : π.ker)⁻¹ ∈ U3} :=
        o3.preimage (continuous_subtype_val.mul continuous_const)
      filter_upwards [o4.mem_nhds (by simp [U3.one_mem])] with m' hm
      rw [f5, f5, ← f1 _ (c.conj_mem_levelVertices_of_pair m.2 (h.1 v)) _ hm, ← cj_mul_left, inv_mul_cancel_right]
    exact lc s
  · rwa [map_mul, map_inv, hsc, hsc, inv_mul_cancel_left]
  · obtain ⟨m, rfl⟩ := hU.2.1 y
    show f (cj (sc (L.q m) : π.ker) _) - f (cj (sc (L.q m * G.t e) : π.ker) _) = _
    rw [← u0, ← map_mul, f5, f5, f2 _ _ _ (en e m)]
    exact η1 (Sum.inl (e, true)) m
end
end AbsoluteGrothendieck.ClosedGroupLevels.Id
