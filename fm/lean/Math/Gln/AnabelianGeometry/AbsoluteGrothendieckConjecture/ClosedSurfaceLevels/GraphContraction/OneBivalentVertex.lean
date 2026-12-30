import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.GraphContraction.Acyclicity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.ContractedEdge

namespace AbsoluteGrothendieck.ClosedGroupLevels.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt AbsoluteGrothendieck.LevelTreeComparison.Gd
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {x : Fin n → F} {G : CuspidalGraphOfGroups F k n}

theorem exists_contraction_of_one_bivalent_vertex {g : ℕ} (hg : 3 ≤ 2 * g + n) (hS : IsStructureWithBivalentVertices p G x) (hC : G.Conn p) (hU : NodalSurfaceGroup.JumpMapSurjective p G)
    (hN : ∑ v : Fin (G.r + 1), (2 * G.gv v + G.nv v) + 2 = 2 * g + n + 2 * (G.r + 1)) {w : Fin (G.r + 1)}
    (hw : Mid G w) : ∃ (k' : ℕ) (G' : CuspidalGraphOfGroups F k' n) (φ : Fin (G'.r + 1) → Fin (G.r + 1)), k = k' + 1 ∧
      IsGraphContraction p G G' φ ∧ IsStructureWithBivalentVertices p G' x ∧ G'.Conn p ∧ NodalSurfaceGroup.JumpMapSurjective p G' ∧
      ∑ v : Fin (G'.r + 1), (2 * G'.gv v + G'.nv v) + 2 = 2 * g + n + 2 * (G'.r + 1) := by
  classical
  obtain ⟨e0, s0, h1, h1'⟩ := exists_nonloop_edge_at_bivalent_vertex hg hC hN hw
  obtain ⟨b2, h2, h21, h2a⟩ := exists_other_flag_of_two_flags hw.2.1 _ h1
  obtain ⟨k', ε, hk, hεi, hε, -⟩ := exists_injective_fin_missing_point e0
  obtain ⟨r, φ, hr, hφi, hφ, hsum⟩ := exists_injective_fin_missing_point w
  obtain _ | r := r
  · exact ((hφ _).2 h1').elim fun u => u.elim0
  have hio := mem_range_flagInclusion_iff (n := n) hε s0
  generalize hb1 : (Sum.inl (e0, s0) : GraphFlag k n) = b1 at h1 h21 h2a hio
  generalize hb1' : (Sum.inl (e0, !s0) : GraphFlag k n) = b1' at h1' hio
  have hex : ∀ v, ∃ u, φ u = if v = w then G.vx b1' else v := fun v => (hφ _).2 (by split_ifs <;> assumption)
  choose ρ hρ using hex
  have hφw : ∀ v, φ v ≠ w := fun v => (hφ _).1 ⟨v, rfl⟩
  have hρφ : ∀ v, ρ (φ v) = v := fun v => hφi (by rw [hρ, if_neg (hφw v)])
  obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : F, Cyc (τ * G.y b1 * τ⁻¹) = Cyc (G.y b1') ∧
      (if G.vt e0 = w then τ else 1) * G.t e0 * (if G.vo e0 = w then τ else 1)⁻¹ = 1 := by
    subst hb1 hb1'
    cases s0
    · refine ⟨G.t e0, by rw [eq_inv_of_mul_eq_one_left (hS.2.1 e0), cyc_inv_eq₂]; rfl, ?_⟩
      rw [if_neg (c := G.vt e0 = w) h1', if_pos (c := G.vo e0 = w) h1, one_mul, mul_inv_cancel]
    · refine ⟨(G.t e0)⁻¹, ?_, ?_⟩
      · rw [eq_inv_of_mul_eq_one_right (hS.2.1 e0), ← cyc_inv_eq₂]
        congr 1
        simp [mul_assoc]
      · rw [if_pos (c := G.vt e0 = w) h1, if_neg (c := G.vo e0 = w) h1', inv_mul_cancel, inv_one, mul_one]
  let σ : Fin (G.r + 1) → F := fun v => if v = w then τ else 1
  have hσ : ∀ v, ∀ d ∈ G.D v, σ v * d * (σ v)⁻¹ ∈ G.D (φ (ρ v)) := by
    intro v d hd
    rw [hρ]
    by_cases h : v = w
    · subst h
      simp only [σ, if_true]
      rw [hw.2.2 b1 h1] at hd
      exact cyc_flag_le_vertexGroup (fun v => (hS.1 v).1) b1' (hτ1 ▸ pt_conj_mem τ hd)
    · simpa only [σ, if_neg h, one_mul, inv_one, mul_one] using hd
  have h2' : b2 ≠ b1' := fun h => h1' (h ▸ h2)
  let μ : GraphFlag k' n → GraphFlag k n := fun b => Equiv.swap b2 b1' (flagInclusion n ε b)
  have hμ : ∀ b, G.vx (μ b) = φ (ρ (G.vx (flagInclusion n ε b))) ∧ Cyc (σ (G.vx (flagInclusion n ε b)) * G.y (flagInclusion n ε b) *
      (σ (G.vx (flagInclusion n ε b)))⁻¹) = Cyc (G.y (μ b)) := by
    intro b
    have h3 := (hio _).1 ⟨b, rfl⟩
    by_cases h : flagInclusion n ε b = b2
    · simp only [μ, σ, h, h2, hρ, if_true, Equiv.swap_apply_left, true_and]
      exact (cyc_conj_eq_cyc_conj τ ((hw.2.2 b2 h2).symm.trans (hw.2.2 b1 h1))).trans hτ1
    · have h4 : G.vx (flagInclusion n ε b) ≠ w := fun h5 => (h2a _ h5).elim h3.1 h
      simp only [μ, σ, hρ, if_neg h4, Equiv.swap_apply_of_ne_of_ne h h3.2, one_mul, inv_one, mul_one, true_and]
  have hμs : ∀ b, G.vx b ≠ w → ∃ b', μ b' = b := by
    intro b hb
    obtain ⟨b', h⟩ := (hio (Equiv.swap b2 b1' b)).2 (by
      by_cases h : b = b1'
      · rw [h, Equiv.swap_apply_right]
        exact ⟨h21, h2'⟩
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h' : b = b2 => hb (h' ▸ h2)) h]
        exact ⟨fun h' : b = b1 => hb (h' ▸ h1), h⟩)
    exact ⟨b', by simp only [μ, h, Equiv.swap_apply_self]⟩
  have hbij : ∀ v, Function.Bijective fun b : {b : GraphFlag k' n // ρ (G.vx (flagInclusion n ε b)) = v} =>
      (⟨μ b.1, by rw [(hμ _).1, b.2]⟩ : {b : GraphFlag k n // G.vx b = φ v}) := by
    refine fun v => ⟨fun a b h => Subtype.ext (flagInclusion_injective hεi ((Equiv.swap b2 b1').injective
      (congrArg Subtype.val h))), fun b => ?_⟩
    obtain ⟨b', h⟩ := hμs b.1 (fun h => hφw v (b.2.symm.trans h))
    exact ⟨⟨b', hφi (by rw [← (hμ _).1, h, b.2])⟩, Subtype.ext h⟩
  let E := fun v => (Equiv.ofBijective _ (hbij v)).symm
  have hE : ∀ v b, Cyc ((contractedGraph G φ ρ σ ε hσ E).y (E v b).1) = Cyc (G.y b.1) := fun v b =>
    (hμ _).2.trans (congrArg (fun a => Cyc (G.y a))
      (congrArg Subtype.val ((Equiv.ofBijective _ (hbij v)).apply_symm_apply b)))
  refine ⟨k', contractedGraph G φ ρ σ ε hσ E, φ, hk, ⟨hφi, fun _ => rfl, fun v => ⟨fun h => ?_, ?_⟩, fun b => ⟨μ b, hμ b⟩,
    fun b => ?_⟩, C_str p G φ ρ σ ε hσ E hE hS, C_conn p G φ ρ σ ε hσ E (fun e => ?_) hρφ hC,
    sur_contractedGraph G φ ρ σ ε hσ E hεi (fun u => ?_) hU, ?_⟩
  · obtain ⟨u, rfl⟩ := (hφ v).2 (by
      rintro rfl
      have h3 := h.1.2.1
      rw [hw.1, hw.2.1] at h3
      omega)
    exact ⟨u, rfl, (contractedGraph_big_iff p G φ ρ σ ε hσ E hE u).2 h⟩
  · rintro ⟨u, rfl, h⟩
    exact (contractedGraph_big_iff p G φ ρ σ ε hσ E hE u).1 h
  · by_cases h : G.vx b = w
    · obtain ⟨b', h3⟩ := (hio b2).2 ⟨h21, h2'⟩
      refine ⟨b', conjCyc_symm₂ ⟨σ (G.vx (flagInclusion n ε b')), ?_⟩⟩
      exact cyc_conj_eq_cyc_conj _ (by rw [h3, ← hw.2.2 b2 h2, hw.2.2 b h])
    · obtain ⟨b', rfl⟩ := hμs b h
      exact ⟨b', 1, by rw [one_mul, inv_one, mul_one]; exact (hμ b').2.symm⟩
  · by_cases h : e = e0
    · subst h
      refine Or.inr ⟨hφi ?_, hτ2⟩
      rw [hρ, hρ]
      subst hb1 hb1'
      cases s0
      · rw [if_pos (c := G.vo e = w) h1, if_neg (c := G.vt e = w) h1']
        rfl
      · rw [if_pos (c := G.vt e = w) h1, if_neg (c := G.vo e = w) h1']
        rfl
    · exact Or.inl ((hε e).2 h)
  · by_cases h : u = w
    · refine Or.inr ⟨e0, fun e' h' => (hε e0).1 ⟨e', h'⟩ rfl, hτ2, if_neg (hφw _), ?_⟩
      rw [hρ, if_pos h, h]
      subst hb1 hb1'
      cases s0
      · exact Or.inl ⟨h1, rfl⟩
      · exact Or.inr ⟨h1, rfl⟩
    · exact Or.inl ⟨by rw [hρ, if_neg h], if_neg h⟩
  · rw [hsum, hw.1, hw.2.1] at hN
    show ∑ v, (2 * G.gv (φ v) + G.nv (φ v)) + 2 = 2 * g + n + 2 * (r + 1)
    omega

end
end AbsoluteGrothendieck.ClosedGroupLevels.Gd
