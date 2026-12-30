import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.FormalModule.Representatives

namespace AbsoluteGrothendieck.HolonomyTower.Int
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n : ℕ}
  {io : ℂ_[p] →+* CC} {L : LeafModule₂ p CC 1 h R f} {r : Fin 2 → ℝ} {wt : Fin n → ℤ}

theorem sK_one_ne_zero : sK 1 CC ≠ 0 := by
  intro h0
  have : (MvPowerSeries.X 0 : PS 1 CC) = 0 :=
    IsFractionRing.injective (PS 1 CC) (LeafSeriesFractionField 1 CC) (by rw [map_zero]; exact h0)
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) this
  simp [MvPowerSeries.coeff_index_single_self_X] at h1

theorem int_fintype_sum_vectors {ι : Type} [Fintype ι] {g : ι → Fin n → LeafSeriesFractionField 1 CC} (hg : ∀ i, Int (g i)) :
    Int (∑ i, g i) := by
  intro k
  choose a ha using fun i => hg i k
  exact ⟨∑ i, a i, by simp only [Finset.sum_apply, ha, map_sum]⟩

theorem int_ik_smul (a : PS 1 CC) {g : Fin n → LeafSeriesFractionField 1 CC} (hg : Int g) : Int ((ik a : LeafSeriesFractionField 1 CC) • g) := by
  intro k
  obtain ⟨b, hb⟩ := hg k
  exact ⟨a * b, by rw [Pi.smul_apply, smul_eq_mul, hb, map_mul]⟩

theorem spl_of_lattice_splitting (E : it_Env L r) (hN : Nice io L r) (c : EigenbasisCoordinates L wt) {X : Type} [Fintype X]
    {W : X → Submodule (LeafSeriesFractionField 1 CC) (Fin R → LeafSeriesFractionField 1 CC)} {l : ℕ}
    (hW : ∀ ψ ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r), ∃ φ : X → Fin R → LeafSeriesFractionField 1 CC,
      (∀ x, φ x ∈ W x ∧ φ x ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r)) ∧ sK 1 CC ^ l • ψ - ∑ x, φ x ∈ L.W0)
    {A B : Submodule (LeafSeriesFractionField 1 CC) (Fin n → LeafSeriesFractionField 1 CC)} (hd : Disjoint A B)
    (hx : ∀ x, (W x).map c.co ≤ A ∨ (W x).map c.co ≤ B)
    (hS : ∀ g ∈ c.CoordinateLattice r, ∃ a ∈ c.CoordinateLattice r, a ∈ A ∧ g - a ∈ B) : Spl A B := by
  have htop : A ⊔ B = ⊤ := eq_top_of_smul_lattice_mem E hN c one_ne_zero _ fun g hg => by
    obtain ⟨a, -, ha, hb⟩ := hS g hg
    rw [one_smul]
    exact Submodule.mem_sup.2 ⟨a, ha, g - a, hb, by abel⟩
  have hc : IsCompl A B := ⟨hd, codisjoint_iff.2 htop⟩
  obtain ⟨P, hP⟩ : ∃ P : (Fin n → LeafSeriesFractionField 1 CC) →ₗ[LeafSeriesFractionField 1 CC] (Fin n → LeafSeriesFractionField 1 CC),
      ∀ g a, a ∈ A → g - a ∈ B → P g = a := by
    refine ⟨LinearMap.ofIsCompl hc A.subtype 0, fun g a ha hb => ?_⟩
    have h1 := LinearMap.ofIsCompl_apply_left hc (φ := A.subtype) (ψ := 0) ⟨a, ha⟩
    have h2 := LinearMap.ofIsCompl_apply_right hc (φ := A.subtype) (ψ := 0) ⟨g - a, hb⟩
    simp only [Submodule.subtype_apply, LinearMap.zero_apply, map_sub] at h1 h2
    rw [← h1]; exact (sub_eq_zero.1 h2).trans (by rw [h1])
  have hrowT : ∀ {t u}, t ∈ E.H → isHolomorphicDualFamily E t u → ∀ j k, P (c.co (dualFamilyRow L t u j)) k ∈ E.T := by
    intro t u ht hF j k
    obtain ⟨a, haL, ha, hb⟩ := hS _ (coord_row_mem_lattice E hN c ht hF j)
    rw [hP _ a ha hb]; exact lattice_entry_mem_localRing E hN c haL k
  have hrowI : ∀ {t u}, t ∈ E.H → isHolomorphicDualFamily E t u → ∀ j,
      Int (sK 1 CC ^ (l + 1) • P (c.co (dualFamilyRow L t u j))) := by
    intro t u ht hF j
    have hH : dualFamilyRow L t u j ∈ L.KernelPreservingRows (HolomorphicFunctions L.β r) := by
      rw [← E.hH]; exact mem_HH_of_entries_mem (row_W1 E hF j) fun i => ⟨_, row_H E hN ht hF j i, rfl⟩
    obtain ⟨φ, hφ, he⟩ := exists_decomposition_sK_pow_smul_co hN c hW hH
    rw [pow_succ', mul_smul, ← map_smul P (sK 1 CC ^ l), he, map_sum, Finset.smul_sum]
    refine int_fintype_sum_vectors fun x => ?_
    have hm : c.co (φ x) ∈ (W x).map c.co := Submodule.mem_map_of_mem (hφ x).1
    rcases hx x with hA | hB
    · rw [hP _ _ (hA hm) (by rw [sub_self]; exact B.zero_mem)]
      exact int_sK_smul_co E hN c (hφ x).2
    · rw [hP _ 0 A.zero_mem (by rw [sub_zero]; exact hB hm), smul_zero]
      exact fun k => ⟨0, by simp⟩
  intro g hg
  have hgt : g ∈ A ⊔ B := by rw [htop]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hgt
  have hb' : g - a ∈ B := by rw [← hab, add_sub_cancel_left]; exact hb
  refine ⟨a, ha, ?_, hb'⟩
  rw [← hP g a ha hb']
  have hv : g ∈ L.W1.map c.co := by rw [c.sur]; trivial
  obtain ⟨ψ, hψ, rfl⟩ := Submodule.mem_map.1 hv
  have hψH : ψ ∈ L.KernelPreservingRows Set.univ := (c.int ψ hψ).2 hg
  have hT : ∀ k, P (c.co ψ) k ∈ E.T := by
    intro k
    obtain ⟨j0, hj0⟩ := hN.d_res
    obtain ⟨u, hF⟩ := exists_isHolomorphicDualFamily E hN j0
    have ht : L.d j0 ∈ E.H := E.hl.1 (hN.d_hol j0)
    obtain ⟨ψ', hψ', hT', he⟩ := exists_representative_mem_localRing E hN c hψH
    have hs := sum_smul_co_dualFamilyRow E c hF hψ'
    have : c.co ψ = (ik (L.d j0) : LeafSeriesFractionField 1 CC)⁻¹ • ∑ j, ψ' j • c.co (dualFamilyRow L (L.d j0) u j) := by
      rw [hs, smul_smul, inv_mul_cancel₀ (E.formalModule_lemma1 hj0), one_smul, he]
    rw [this]
    simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact E.T.mul_mem (E.formalModule_lemma5 (E.formalModule_lemma3 ht hj0))
      (E.T.sum_mem fun j _ => E.T.mul_mem (hT' j) (hrowT ht hF j k))
  have hI : Int (sK 1 CC ^ (l + 3) • P (c.co ψ)) := by
    obtain ⟨u, hF⟩ := exists_rowFamily_X_zero E hN
    obtain ⟨a', -, hW1, he⟩ := exists_rows_co_eq_sK_smul E hN c ⊤ le_top (ψ := ψ) (by rw [Subring.coe_top]; exact hψH)
    have hs := sum_smul_co_dualFamilyRow E c hF hW1
    rw [he] at hs
    have h3 : sK 1 CC ^ (l + 3) • P (c.co ψ) =
        sK 1 CC ^ (l + 1) • P ((ik (MvPowerSeries.X 0) : LeafSeriesFractionField 1 CC) • sK 1 CC • c.co ψ) := by
      have e : sK 1 CC ^ (l + 3) = sK 1 CC ^ (l + 1) * ik (MvPowerSeries.X 0) * sK 1 CC := by
        show _ = sK 1 CC ^ (l + 1) * sK 1 CC * sK 1 CC
        ring
      rw [map_smul, map_smul, smul_smul, smul_smul, e]
    rw [h3, ← hs, map_sum, Finset.smul_sum]
    refine int_fintype_sum_vectors fun j => ?_
    rw [map_smul, smul_comm]
    exact int_ik_smul _ (hrowI (E.hl.1 E.X0) hF j)
  intro k
  obtain ⟨a', ha'⟩ := hI k
  exact E.int _ (E.ot.2 (hT k)) (l + 3) a' ha'

end
end AbsoluteGrothendieck.HolonomyTower.Int
