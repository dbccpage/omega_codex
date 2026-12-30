import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.VertexGroupInjectivity.FlagGroupsMalnormal

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.NodalDataConverse AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms MulAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem edgeGroups_maximal_nonconjugate (hp : p ≠ 2) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {n : ℕ} {x : Fin n → F} {k : ℕ} (G : CuspidalGraphOfGroups F k n) (hP : ProP p F)
    (hS : G.Str p x) (hC : G.Conn p) (hR : G.Pres p) : G.Cls x := by
  rcases k with _ | k
  · exact ⟨fun e => e.elim0, fun e => e.elim0⟩
  obtain ⟨V, _, _, _, _, _, _, o, t, w, hT, hst, -, hdis, hend⟩ := pt_tree hP hS hC hR 0
  have := bi_cs G.c
  have := bi_t2E G.c
  have hsame : ∀ (v v' : Fin (G.r + 1)) (f f' : F), f • w v = f' • w v' → v = v' ∧ f'⁻¹ * f ∈ G.D v := by
    intro v v' f f' h
    have h' : (f'⁻¹ * f) • w v = w v' := by rw [mul_smul, h, inv_smul_smul]
    obtain rfl := hdis v v' _ h'
    exact ⟨rfl, hst v ▸ h'⟩
  let en : Bool → procyclicCosetSpace G.c → V := fun s z => if s then t z else o z
  have hmk : ∀ (e : Fin (k + 1)) (f : F), (⟨e, (f : F ⧸ Cyc (G.c e))⟩ : procyclicCosetSpace G.c) = f • baseEdge G.c e := fun e f =>
    congrArg (Sigma.mk e) (congrArg QuotientGroup.mk (mul_one f).symm)
  have hen : ∀ (s : Bool) (e : Fin (k + 1)) (f : F),
      en s (f • baseEdge G.c e) = (f * edgeEndTransporter G e s) • w (G.vx (Sum.inl (e, s))) := by
    intro s e f
    cases s
    · show o _ = (f * G.t e) • _
      rw [hT.2.2.1, (hend e).1, mul_smul]
      rfl
    · show t _ = (f * 1) • _
      rw [hT.2.2.2.1, (hend e).2, mul_one]
      rfl
  have hfx : ∀ (e : Fin (k + 1)) (f d : F), d • f • baseEdge G.c e = f • baseEdge G.c e ↔ f⁻¹ * d * f ∈ Cyc (G.c e) := by
    intro e f d
    rw [smul_smul, ← hmk, ← hmk]
    refine ⟨fun h => ?_, fun h => congrArg (Sigma.mk e) (QuotientGroup.eq.2 (by rwa [← mul_assoc])).symm⟩
    have := QuotientGroup.eq.1 (sigma_mk_injective h).symm
    rwa [← mul_assoc] at this
  have hfx1 : ∀ (e : Fin (k + 1)) (d : F), d • baseEdge G.c e = baseEdge G.c e ↔ d ∈ Cyc (G.c e) := fun e d => by
    simpa using hfx e 1 d
  have hloc : ∀ (d : F) (z z' : procyclicCosetSpace G.c) (s s' : Bool), d ≠ 1 → d • z = z → d • z' = z' → en s z = en s' z' →
      z = z' := by
    rintro d ⟨e, y⟩ ⟨e', y'⟩ s s' hd hz hz' h
    induction y using QuotientGroup.induction_on with | _ f => ?_
    induction y' using QuotientGroup.induction_on with | _ f' => ?_
    rw [hmk] at hz hz' h ⊢
    rw [hmk] at h ⊢
    rw [hen, hen] at h
    obtain ⟨h1, h2⟩ := hsame _ _ _ _ h
    have h3 := (mem_edge_procyclic_iff_conj_mem_flag_procyclic hS e s _).1 ((hfx e f d).1 hz)
    have h4 := (mem_edge_procyclic_iff_conj_mem_flag_procyclic hS e' s' _).1 ((hfx e' f' d).1 hz')
    obtain ⟨h5, h6⟩ := flagGroup_malnormal hp hP hS _ _ h1.symm _ _ h2 (fun h0 => hd (by
      rw [← conj_eq_one_iff (a := (f * edgeEndTransporter G e s)⁻¹), ← h0]
      group)) h3 (by convert h4 using 1; group)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h5)
    have h7 := (hfx1 e _).2 ((mem_edge_procyclic_iff_conj_mem_flag_procyclic hS e s (f'⁻¹ * f)).2 (by convert h6 using 1; group))
    rwa [mul_smul, inv_smul_eq_iff] at h7
  have hone : ∀ (d : F) (z z' : procyclicCosetSpace G.c), d ≠ 1 → d • z = z → d • z' = z' → z = z' := by
    intro d z z' hd hz hz'
    have hcl : ∀ a : procyclicCosetSpace G.c, IsClosed (stabilizer F a : Set F) := fun a =>
      isClosed_eq (continuous_id.smul continuous_const) continuous_const
    refine fixed_edge_unique_of_no_common_end hP hT (stabilizer F z ⊓ stabilizer F z') ((hcl z).inter (hcl z')) (fun a b ha hb h => ?_) z z'
      (fun _ h => h.1) fun _ h => h.2
    have ha' := ha d ⟨hz, hz'⟩
    have hb' := hb d ⟨hz, hz'⟩
    rcases h with h | h | h | h
    · exact hloc d a b false false hd ha' hb' h
    · exact hloc d a b true true hd ha' hb' h
    · exact hloc d a b false true hd ha' hb' h
    · exact hloc d a b true false hd ha' hb' h
  have hc1 : ∀ e, G.c e ≠ 1 := fun e => (flagGroup_malnormal_at_vertex hp hP hS _ ⟨Sum.inl (e, true), rfl⟩ ⟨Sum.inl (e, true), rfl⟩).1
  have hcf : ∀ e, G.c e • baseEdge G.c e = baseEdge G.c e := fun e => (hfx1 e _).2 (grp_self _)
  refine ⟨fun e => ⟨⟨hc1 e, fun c' hc' s hs => ?_⟩, ?_⟩, ?_⟩
  · refine (hfx1 e s).1 (hone (G.c e) _ _ (hc1 e) ?_ (hcf e))
    rw [smul_smul, grp_cyc_comm (hc' (grp_self _)) hs, mul_smul, hcf]
  · rintro ⟨j, u, hu⟩
    obtain ⟨s, hs⟩ := hS.2.2 j
    have h1 : (u * s⁻¹)⁻¹ * G.c e * (u * s⁻¹) ∈ Cyc (G.y (Sum.inr j)) := by
      rw [hs]
      convert pt_conj_mem (s * u⁻¹) hu using 2 <;> group
    have hle : Cyc (G.y (Sum.inr j)) ≤ G.D (G.vx (Sum.inr j)) :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G.hy _)) (hS.1 _).1
    have h2 : G.c e • (u * s⁻¹) • w (G.vx (Sum.inr j)) = (u * s⁻¹) • w (G.vx (Sum.inr j)) := by
      have := hle h1
      rwa [← hst, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at this
    obtain ⟨b, hb⟩ : ∃ b : Bool, en b (baseEdge G.c e) = (u * s⁻¹) • w (G.vx (Sum.inr j)) := by
      by_cases hne : (u * s⁻¹) • w (G.vx (Sum.inr j)) = t (baseEdge G.c e)
      · exact ⟨true, hne.symm⟩
      have hcl : ∀ a : V, IsClosed (stabilizer F a : Set F) := fun a =>
        isClosed_eq (continuous_id.smul continuous_const) continuous_const
      obtain ⟨z, h3, h4⟩ := ProPTreeDecomposition.EffectiveTreeProperty.tr_star_main p F (k + 1) G.c V o t hP hT _ _ _ ((hcl _).inter (hcl _)) hne
        fun g (hg : g ∈ stabilizer F _ ⊓ stabilizer F _) => ⟨hg.1, hg.2⟩
      obtain rfl := hone (G.c e) z _ (hc1 e) (h4 _ ⟨h2, by
        show G.c e • t _ = t _
        rw [← hT.2.2.2.1, hcf]⟩) (hcf e)
      exact h3.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    rw [← one_smul F (baseEdge G.c e), hen, one_mul] at hb
    obtain ⟨h3, h4⟩ := hsame _ _ _ _ hb
    have h5 := (flagGroup_malnormal hp hP hS _ _ h3.symm _ _ h4 (fun h0 => hc1 e (by
      rw [← conj_eq_one_iff (a := (edgeEndTransporter G e b)⁻¹), ← h0]
      group)) ((mem_edge_procyclic_iff_conj_mem_flag_procyclic hS e b _).1 (grp_self _)) (by convert h1 using 1; group)).1
    exact Sum.inl_ne_inr h5
  · rintro e e' hne ⟨s, hs⟩
    have h1 := grp_self (G.c e')
    rw [hs] at h1
    have h2 := hone (G.c e') (s • baseEdge G.c e) _ (hc1 e') ((hfx e s _).2 (mem_cyclicClosure_of_conj_mem s (by convert h1 using 1; group)))
      (hcf e')
    exact hne (congrArg Sigma.fst h2)

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
