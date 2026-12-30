import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.FormalModule.Env

namespace AbsoluteGrothendieck.HolonomyTower.Int
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n : ℕ}
  {io : ℂ_[p] →+* CC} {L : LeafModule₂ p CC 1 h R f} {r : Fin 2 → ℝ} {wt : Fin n → ℤ}

def dualFamilyRow (L : LeafModule₂ p CC 1 h R f) (t : PS 1 CC) (u : Fin f → Fin R → PS 1 CC) (j : Fin R) :
    Fin R → LeafSeriesFractionField 1 CC := fun i => ik (relationAnnihilatorRow L t u j i)

def isHolomorphicDualFamily (E : it_Env L r) (t : PS 1 CC) (u : Fin f → Fin R → PS 1 CC) : Prop :=
  (∀ k l, ∑ i, u k i * L.ρ l i = if l = k then t else 0) ∧ ∀ k i, u k i ∈ E.H

variable (E : it_Env L r) (hN : Nice io L r) (c : EigenbasisCoordinates L wt)

include hN in
theorem exists_isHolomorphicDualFamily (j0 : Fin R) : ∃ u, isHolomorphicDualFamily E (L.d j0) u := by
  choose U hU1 hU2 using hN.ρ_uni
  exact ⟨U j0, fun k l => hU2 j0 k l, fun k i => E.hl.1 (hU1 j0 k i)⟩

include hN in
theorem exists_rowFamily_X_zero : ∃ u, isHolomorphicDualFamily E (MvPowerSeries.X 0) u := by
  choose U hU1 hU2 using hN.ρ_uni
  obtain ⟨z0, hz, hs⟩ := hN.d_uni
  refine ⟨fun k i => ∑ j, z0 j * U j k i, fun k l => ?_,
    fun k i => E.H.sum_mem fun j _ => E.H.mul_mem (E.hl.1 (hz j)) (E.hl.1 (hU1 j k i))⟩
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hU2]
  by_cases hlk : l = k <;> simp [hlk, hs]

include hN in
theorem row_H {t : PS 1 CC} {u : Fin f → Fin R → PS 1 CC} (ht : t ∈ E.H) (hF : isHolomorphicDualFamily E t u)
    (j i : Fin R) : relationAnnihilatorRow L t u j i ∈ E.H := by
  unfold relationAnnihilatorRow
  exact E.H.sub_mem (by split_ifs; exacts [ht, E.H.zero_mem])
    (E.H.sum_mem fun k _ => E.H.mul_mem (E.hl.1 (hN.ρ_hol k j)) (hF.2 k i))

theorem row_W1 {t : PS 1 CC} {u : Fin f → Fin R → PS 1 CC} (hF : isHolomorphicDualFamily E t u) (j : Fin R) :
    dualFamilyRow L t u j ∈ L.W1 := ik_relationAnnihilatorRow_mem_W1 hF.1 j

theorem row_Int {t : PS 1 CC} {u : Fin f → Fin R → PS 1 CC} (hF : isHolomorphicDualFamily E t u) (j : Fin R) :
    Int (c.co (dualFamilyRow L t u j)) := by
  have := mem_HH_of_entries_mem (H' := ⊤) (row_W1 E hF j) (fun i => ⟨_, Subring.mem_top _, rfl⟩)
  rw [Subring.coe_top] at this
  exact (c.int _ (row_W1 E hF j)).1 this

include hN in
theorem coord_row_mem_lattice {t : PS 1 CC} {u : Fin f → Fin R → PS 1 CC} (ht : t ∈ E.H) (hF : isHolomorphicDualFamily E t u)
    (j : Fin R) : c.co (dualFamilyRow L t u j) ∈ c.CoordinateLattice r :=
  ⟨_, row_W1 E hF j, fun i => E.oc.2 (E.formalModule_lemma2 (row_H E hN ht hF j i)), rfl⟩

theorem sum_smul_co_dualFamilyRow {t : PS 1 CC} {u : Fin f → Fin R → PS 1 CC} (hF : isHolomorphicDualFamily E t u)
    {ψ : Fin R → LeafSeriesFractionField 1 CC} (hψ : ψ ∈ L.W1) :
    ∑ j, ψ j • c.co (dualFamilyRow L t u j) = (ik t : LeafSeriesFractionField 1 CC) • c.co ψ := by
  have := hF
  rw [← map_smul, ← sum_smul_relationAnnihilatorRow (t := t) (u := u) hψ, map_sum]
  simp only [map_smul]
  rfl

include hN in
theorem co_eq_zero_of_mem_W0 {ψ : Fin R → LeafSeriesFractionField 1 CC} (hψ : ψ ∈ L.W0) : c.co ψ = 0 := by
  have hle : L.W0 ≤ L.W1 := by
    unfold LeafModule₂.W0; exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hN.d_W1)
  exact (c.ker ψ (hle hψ)).2 hψ

include hN in
theorem coord_dK_eq_zero : c.co L.dK = 0 := co_eq_zero_of_mem_W0 hN c (Submodule.subset_span (Set.mem_singleton _))

include hN in
theorem lattice_entry_mem_localRing {g : Fin n → LeafSeriesFractionField 1 CC} (hg : g ∈ c.CoordinateLattice r) (k : Fin n) : g k ∈ E.T := by
  obtain ⟨ψ, hψ, hO, rfl⟩ := hg
  obtain ⟨j0, hj0⟩ := hN.d_res
  obtain ⟨u, hF⟩ := exists_isHolomorphicDualFamily E hN j0
  have ht : L.d j0 ∈ E.H := E.hl.1 (hN.d_hol j0)
  have hs := sum_smul_co_dualFamilyRow E c hF hψ
  have h0 := E.formalModule_lemma1 hj0
  have : c.co ψ = (ik (L.d j0) : LeafSeriesFractionField 1 CC)⁻¹ • ∑ j, ψ j • c.co (dualFamilyRow L (L.d j0) u j) := by
    rw [hs, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [this]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine E.T.mul_mem (E.formalModule_lemma5 (E.formalModule_lemma3 ht hj0))
    (E.T.sum_mem fun j _ => E.T.mul_mem (E.formalModule_lemma5 (E.oc.1 (hO j))) ?_)
  obtain ⟨a, ha⟩ := row_Int E c hF j k
  rw [ha]; exact E.formalModule_lemma4 a

include E hN in
theorem eq_top_of_smul_lattice_mem {lam : LeafSeriesFractionField 1 CC} (hl : lam ≠ 0) (U : Submodule (LeafSeriesFractionField 1 CC) (Fin n → LeafSeriesFractionField 1 CC))
    (hU : ∀ g ∈ c.CoordinateLattice r, lam • g ∈ U) : U = ⊤ := by
  obtain ⟨j0, hj0⟩ := hN.d_res
  obtain ⟨u, hF⟩ := exists_isHolomorphicDualFamily E hN j0
  have ht := E.hl.1 (hN.d_hol j0)
  rw [eq_top_iff]
  intro v _
  have hv : v ∈ L.W1.map c.co := by rw [c.sur]; trivial
  obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.1 hv
  have hs := sum_smul_co_dualFamilyRow E c hF hψ
  have hmem : (lam * ik (L.d j0)) • c.co ψ ∈ U := by
    rw [mul_smul, ← hs, Finset.smul_sum]
    exact U.sum_mem fun j _ => by
      rw [smul_comm]; exact U.smul_mem _ (hU _ (coord_row_mem_lattice E hN c ht hF j))
  have h0 : lam * ik (L.d j0) ≠ 0 := mul_ne_zero hl (E.formalModule_lemma1 hj0)
  have := U.smul_mem (lam * ik (L.d j0))⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at this

end
end AbsoluteGrothendieck.HolonomyTower.Int
