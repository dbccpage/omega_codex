import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.FormalModule.Lattice

namespace AbsoluteGrothendieck.HolonomyTower.Int
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n : ℕ}
  {io : ℂ_[p] →+* CC} {L : LeafModule₂ p CC 1 h R f} {r : Fin 2 → ℝ} {wt : Fin n → ℤ}
  (E : it_Env L r) (hN : Nice io L r) (c : EigenbasisCoordinates L wt)

include hN in
theorem smul_co_mem_lattice {ψ : Fin R → LeafSeriesFractionField 1 CC} (hψ : ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)) {lam : LeafSeriesFractionField 1 CC} (hl : lam ∈ E.O) :
    lam • c.co ψ ∈ c.CoordinateLattice r := by
  obtain ⟨j0, hj0⟩ := hN.d_res
  have hd : ∀ i, L.d i ∈ E.H := fun i => E.hl.1 (hN.d_hol i)
  have h0 : L.dK j0 ≠ 0 := E.formalModule_lemma1 hj0
  have hψ' : ψ ∈ L.KernelPreservingRows (E.H : Set (PS 1 CC)) := by rw [E.hH]; exact hψ
  refine ⟨lam • (ψ - (ψ j0 / L.dK j0) • L.dK),
    L.W1.smul_mem _ (L.W1.sub_mem hψ.1 (L.W1.smul_mem _ hN.d_W1)), fun i => ?_, ?_⟩
  · obtain ⟨b, hb, he⟩ := exists_ik_eq_sub_smul_dK_mul hd hψ' j0 i h0
    rw [Pi.smul_apply, smul_eq_mul, (eq_mul_inv_iff_mul_eq₀ h0).2 he]
    exact E.oc.2 (E.O.mul_mem hl (E.O.mul_mem (E.formalModule_lemma2 hb) (E.formalModule_lemma3 (hd j0) hj0)))
  · rw [map_smul, map_sub, map_smul, coord_dK_eq_zero hN c, smul_zero, sub_zero]

include hN in
theorem exists_representative_mem_localRing {ψ : Fin R → LeafSeriesFractionField 1 CC} (hψ : ψ ∈ L.KernelPreservingRows Set.univ) :
    ∃ ψ' ∈ L.W1, (∀ i, ψ' i ∈ E.T) ∧ c.co ψ' = c.co ψ := by
  obtain ⟨j0, hj0⟩ := hN.d_res
  have h0 : L.dK j0 ≠ 0 := E.formalModule_lemma1 hj0
  have hψ' : ψ ∈ L.KernelPreservingRows ((⊤ : Subring (PS 1 CC)) : Set (PS 1 CC)) := by
    rw [Subring.coe_top]; exact hψ
  refine ⟨ψ - (ψ j0 / L.dK j0) • L.dK, L.W1.sub_mem hψ.1 (L.W1.smul_mem _ hN.d_W1),
    fun i => ?_, ?_⟩
  · obtain ⟨b, -, he⟩ := exists_ik_eq_sub_smul_dK_mul (fun i => Subring.mem_top (L.d i)) hψ' j0 i h0
    rw [(eq_mul_inv_iff_mul_eq₀ h0).2 he]
    exact E.T.mul_mem (E.formalModule_lemma4 b) (E.formalModule_lemma5 (E.formalModule_lemma3 (E.hl.1 (hN.d_hol j0)) hj0))
  · rw [map_sub, map_smul, coord_dK_eq_zero hN c, smul_zero, sub_zero]

include hN in
theorem exists_rows_co_eq_sK_smul (H' : Subring (PS 1 CC)) (hH' : E.H ≤ H') {ψ : Fin R → LeafSeriesFractionField 1 CC}
    (hψ : ψ ∈ L.KernelPreservingRows (H' : Set (PS 1 CC))) :
    ∃ a : Fin R → PS 1 CC, (∀ i, a i ∈ H') ∧ (fun i => (ik (a i) : LeafSeriesFractionField 1 CC)) ∈ L.W1 ∧
      c.co (fun i => (ik (a i) : LeafSeriesFractionField 1 CC)) = sK 1 CC • c.co ψ := by
  obtain ⟨z0, hz, hs⟩ := hN.d_uni
  have key := fun i => exists_s_smul_sub_smul_dK_eq_ik (fun i => hH' (E.hl.1 (hN.d_hol i))) (fun k => hH' (E.hl.1 (hz k)))
    (hH' (E.hl.1 E.X0)) hs hψ i
  choose a ha he using key
  have hfun : (fun i => (ik (a i) : LeafSeriesFractionField 1 CC)) = sK 1 CC • ψ - (∑ k, ψ k * ik (z0 k)) • L.dK := by
    funext i; exact (he i).symm
  refine ⟨a, ha, ?_, ?_⟩
  · rw [hfun]; exact L.W1.sub_mem (L.W1.smul_mem _ hψ.1) (L.W1.smul_mem _ hN.d_W1)
  · rw [hfun, map_sub, map_smul, map_smul, coord_dK_eq_zero hN c, smul_zero, sub_zero]

include E hN in
theorem int_sK_smul_co {ψ : Fin R → LeafSeriesFractionField 1 CC} (hψ : ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)) : Int (sK 1 CC • c.co ψ) := by
  rw [← E.hH] at hψ
  obtain ⟨a, ha, hW, he⟩ := exists_rows_co_eq_sK_smul E hN c E.H le_rfl hψ
  rw [← he]
  have := mem_HH_of_entries_mem (H' := ⊤) hW (fun i => ⟨a i, Subring.mem_top _, rfl⟩)
  rw [Subring.coe_top] at this
  exact (c.int _ hW).1 this

variable {X : Type} [Fintype X] {W : X → Submodule (LeafSeriesFractionField 1 CC) (Fin R → LeafSeriesFractionField 1 CC)} {l : ℕ}

include hN in
theorem exists_decomposition_sK_pow_smul_co (hW : ∀ ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r), ∃ φ : X → Fin R → LeafSeriesFractionField 1 CC,
      (∀ x, φ x ∈ W x ∧ φ x ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)) ∧ sK 1 CC ^ l • ψ - ∑ x, φ x ∈ L.W0)
    {ψ : Fin R → LeafSeriesFractionField 1 CC} (hψ : ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)) :
    ∃ φ : X → Fin R → LeafSeriesFractionField 1 CC, (∀ x, φ x ∈ W x ∧ φ x ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)) ∧
      sK 1 CC ^ l • c.co ψ = ∑ x, c.co (φ x) := by
  obtain ⟨φ, hφ, h0⟩ := hW ψ hψ
  refine ⟨φ, hφ, ?_⟩
  have := co_eq_zero_of_mem_W0 hN c h0
  rw [map_sub, map_smul, map_sum, sub_eq_zero] at this
  exact this

include E hN in
theorem exists_lattice_decomposition_sK_pow_smul (hW : ∀ ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r), ∃ φ : X → Fin R → LeafSeriesFractionField 1 CC,
      (∀ x, φ x ∈ W x ∧ φ x ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)) ∧ sK 1 CC ^ l • ψ - ∑ x, φ x ∈ L.W0)
    {g : Fin n → LeafSeriesFractionField 1 CC} (hg : g ∈ c.CoordinateLattice r) :
    ∃ v : X → Fin n → LeafSeriesFractionField 1 CC, (∀ x, v x ∈ c.CoordinateLattice r ∧ v x ∈ (W x).map c.co) ∧
      sK 1 CC ^ l • g = ∑ x, v x := by
  obtain ⟨ψ, hψ, hO, rfl⟩ := hg
  obtain ⟨G, hG, hG0, ha⟩ := E.clear (fun i => E.oc.1 (hO i))
  choose a ha' hae using ha
  have hGψ : (ik G : LeafSeriesFractionField 1 CC) • ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r) := by
    rw [← E.hH]
    exact mem_HH_of_entries_mem (L.W1.smul_mem _ hψ) (fun i => ⟨a i, ha' i, by rw [Pi.smul_apply, smul_eq_mul, hae]⟩)
  obtain ⟨φ, hφ, he⟩ := exists_decomposition_sK_pow_smul_co hN c hW hGψ
  have h0 := E.formalModule_lemma1 hG0
  refine ⟨fun x => (ik G : LeafSeriesFractionField 1 CC)⁻¹ • c.co (φ x), fun x => ⟨smul_co_mem_lattice E hN c (hφ x).2 (E.formalModule_lemma3 hG hG0),
    ((W x).map c.co).smul_mem _ (Submodule.mem_map_of_mem (hφ x).1)⟩, ?_⟩
  rw [← Finset.smul_sum, ← he, map_smul, smul_smul, smul_smul]
  congr 1
  field_simp

end
end AbsoluteGrothendieck.HolonomyTower.Int
