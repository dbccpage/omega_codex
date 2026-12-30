import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.GaussFieldMultiplicity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Pigeonhole


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_algebraic_level_separating_atEveryPrime (h : InAtEveryPrime p) (hper : PerfectnessStatementAtEveryPrime p) (Y : CtxAtEveryPrime p) (A' : ArithAtEveryPrime Y) (h2 : 2 ≤ Y.n) :
    ∃ (M : ModAtEveryPrime Y) (z : PtAtEveryPrime M), M.IsFull ∧ z.Level ∧ z.Alg A' ∧ ∀ γ, γ ∉ M.V → ∃ (M0 : ModAtEveryPrime Y) (k : ℕ)
      (W : Subgroup Y.F), M0.IsFull ∧ 1 ≤ k ∧ M0.IsModPowerKernel k W ∧ M.V ≤ W ∧ γ ∈ M0.V ∧ γ ∉ W := by
  let Q : (M : ModAtEveryPrime Y) → PtAtEveryPrime M → Prop := fun M z => DeepAtEveryPrime p M ∧ z.Alg A' ∧ ∀ γ, γ ∉ M.V → ∃ (M0 : ModAtEveryPrime Y) (k : ℕ)
      (W : Subgroup Y.F), M0.IsFull ∧ 1 ≤ k ∧ M0.IsModPowerKernel k W ∧ M.V ≤ W ∧ γ ∈ M0.V ∧ γ ∉ W
  obtain ⟨M0, hM0, hf0⟩ := (h.ex.2.2.2 Y).1 ⊤ isOpen_univ
  obtain ⟨z0, hz0⟩ := ((h.ex.2.2.2 Y).2.2 M0).2.2.1 A' hf0
  obtain ⟨M1, z1, s1, hk1, hf1, hz1, -⟩ := h.stepEx Y A' M0 z0 hz0 1
  have hQ1 : Q M1 z1 := ⟨⟨hf1, hper Y A' M1 h2 hf1, M0, 1, hf0, le_rfl, hk1 ▸ s1.hV⟩, hz1, fun γ hγ =>
    ⟨M0, 1, M1.V, hf0, le_rfl, hk1 ▸ s1.hV, le_rfl, hM0 ▸ trivial, hγ⟩⟩
  obtain ⟨M, z, hQ, hl⟩ := h.nc Y Q (fun M z hQ => ⟨hQ.1, (eventually_ge_atTop 1).mono fun k hk => by
    obtain ⟨M', z', s, hk', hf', hz', hs⟩ := h.stepEx Y A' M z hQ.2.1 k
    refine ⟨M', z', s, hk', hf', hs hQ.1.1, Eventually.of_forall fun N => ⟨⟨hf', hper Y A' M' h2 hf', M, k, hQ.1.1, hk,
      hk' ▸ s.hV⟩, alg_scale_atEveryPrime z' _ N hz', fun γ hγ => ?_⟩⟩
    by_cases hγ' : γ ∈ M.V
    · exact ⟨M, k, M'.V, hQ.1.1, hk, hk' ▸ s.hV, le_rfl, hγ', hγ⟩
    · obtain ⟨M2, k2, W, a1, a2, a3, a4, a5, a6⟩ := hQ.2.2 γ hγ'
      exact ⟨M2, k2, W, a1, a2, a3, fun v hv => a4 ((s.hV v).mp hv).1, a5, a6⟩⟩) M1 z1 hQ1
  exact ⟨M, z, hQ.1.1, hl, hQ.2.1, hQ.2.2⟩

theorem multiplicity_gaussField_combination_eq_zero_atEveryPrime (h : InAtEveryPrime p) {Y : CtxAtEveryPrime p} {M : ModAtEveryPrime Y} (z : PtAtEveryPrime M) (hl : z.Level) (a : Fin (M.d + 1) → ℂ_[p]) :
    z.m (∑ j, z.G.θ j * z.G.io (a j)) = 0 := by
  by_contra hne
  refine hl _ (Nat.pos_of_ne_zero hne) ?_
  have hsub : ∀ c ∈ (z.G.C' : Set z.G.CC) ∪ Set.range z.G.θ, c ∈ z.G.FF := fun c hc => by
    change c ∈ (z.G.FF : Set z.G.CC)
    rw [z.G.FF_eq]
    exact subset_closure (Subfield.subset_closure hc)
  have hFF : ∑ j, z.G.θ j * z.G.io (a j) ∈ z.G.FF := sum_mem fun j _ =>
    mul_mem (hsub _ (Or.inr ⟨j, rfl⟩)) (hsub _ (Or.inl ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)))
  obtain ⟨e, he, h4⟩ := (h.cl Y M z).2.1
  have hb0 : z.β 0 = 0 := by simp [PtAtEveryPrime.β, form]
  have hP : z.P (∑ j, z.G.θ j * z.G.io (a j)) = fun _ => 0 := funext fun σ => by
    have h1 := Classical.epsilon_spec (p := fun b => z.β b = σ.1 (∑ j, z.G.θ j * z.G.io (a j)) -
      ∑ j, z.G.θ j * z.G.io (a j)) ⟨0, by rw [σ.2.2 _ hFF, sub_self, hb0]⟩
    have h5 := h4 (z.P (∑ j, z.G.θ j * z.G.io (a j)) σ)
    have h6 : z.β (z.P (∑ j, z.G.θ j * z.G.io (a j)) σ) = 0 := h1.trans (by rw [σ.2.2 _ hFF, sub_self])
    rw [h6, norm_zero] at h5
    by_contra h7
    exact absurd h5 (not_le.mpr (mul_pos he (norm_pos_iff.mpr h7)))
  have hev : ∀ Q : z.G.De → Prop, (∀ σ, Q σ) → z.G.HoldsOnOpenGaussSubgroup Q := fun Q hQ => ⟨∅, fun s hs => by simp at hs, fun σ _ => hQ σ⟩
  have h0 : z.G.IsEtaFormOf (fun _ => (0 : M.B)) 0 := ⟨0, hev _ fun σ => by simp⟩
  rw [PtAtEveryPrime.eta, hP]
  exact (h.hy _ _ z.G).1 _ _ _ (Classical.epsilon_spec ⟨_, h0⟩) h0

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
