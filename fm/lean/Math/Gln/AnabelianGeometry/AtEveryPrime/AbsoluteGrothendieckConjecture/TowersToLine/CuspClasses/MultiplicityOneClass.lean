import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.MultiplicityOneClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X}

theorem beta_add₂_atEveryPrime (z : PtAtEveryPrime M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [PtAtEveryPrime.β, form_apply_add, map_add, mul_add, Finset.sum_add_distrib]

theorem beta_neg₂_atEveryPrime (z : PtAtEveryPrime M) (a : M.B) : z.β (-a) = - z.β a := by
  simp only [PtAtEveryPrime.β, form_apply_neg, map_neg, mul_neg, Finset.sum_neg_distrib]

theorem continuous_beta₂_atEveryPrime (z : PtAtEveryPrime M) : Continuous z.β := by
  unfold PtAtEveryPrime.β
  exact continuous_finset_sum _ fun j _ => continuous_const.mul ((continuous_gaussField_io z.G).comp (continuous_form₂ _))

theorem eqv_beta_symm₂_atEveryPrime (z : PtAtEveryPrime M) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by rw [beta_neg₂_atEveryPrime]; ring⟩

theorem eqv_beta_trans₂_atEveryPrime (z : PtAtEveryPrime M) {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) : Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [beta_add₂_atEveryPrime]; ring⟩

theorem step_beta_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ : ℝ} (h0 : 0 ≤ μ)
    (hc : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) (a : M'.B) : ‖z'.β a - s.φ (z.β (s.π a))‖ ≤ μ := by
  classical
  have h1 : s.φ (z.β (s.π a)) = ∑ l ∈ Finset.univ.map s.ι, z'.G.θ l * z'.G.io (form (z'.c l) a) := by
    rw [Finset.sum_map, PtAtEveryPrime.β, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, s.φ_θ, s.mapCompEmbedding, s.hc]
  rw [h1, PtAtEveryPrime.β, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map s.ι)), add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l hl => ?_
  rw [norm_mul, norm_theta_eq_one₂, one_mul, z'.G.io_norm]
  refine norm_form_le₂ _ _ h0 (hc l ?_)
  rintro ⟨j, rfl⟩
  simp at hl

open Classical in
theorem eta_eq_of_over_multiplicity_one_class_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hk : s.k = 0) {μ C : ℝ}
    (hf : s.Fine μ C) (XX : Finset z'.G.CC) (hX : z'.Reps XX) (x1 : z.G.CC) (h1 : z.m x1 = 1) (x' : z'.G.CC)
    (hx' : z'.Cl x') (κ : z.G.CC) (hκ : Eqv z.β x1 κ) (hd : ‖x' - s.φ κ‖ ≤ μ) :
    z'.eta x' = z'.eta (Classical.epsilon fun x0 => x0 ∈ XX ∧ s.Clu x0 x1) := by
  obtain ⟨hμ, hsep, hc, hnear, hsum, -⟩ := hf
  have hm : ∀ x y, Eqv z.β x y → z.m y = z.m x := fun x y h => ((hcl X M z).2.2.2.2.2.2.1 x).2.2.2.1 y h |>.1
  obtain ⟨x0, hx0, a, ha⟩ := hX.2.2 x' hx'
  have limitVector_eventually : s.Clu x0 x1 := by
    obtain ⟨κ0, hn, hd0⟩ := hnear x0 (hX.1 x0 hx0)
    have hκ' : Eqv z.β x1 (κ + z.β (-s.π a)) := eqv_beta_trans₂_atEveryPrime z hκ ⟨_, rfl⟩
    have hcl' : z.Cl (κ + z.β (-s.π a)) := by
      unfold PtAtEveryPrime.Cl
      rw [hm _ _ hκ', h1]
      exact one_pos
    have e1 : ‖x0 - s.φ (κ + z.β (-s.π a))‖ ≤ μ := by
      have : x0 - s.φ (κ + z.β (-s.π a)) = (x' - s.φ κ) + -(z'.β a - s.φ (z.β (s.π a))) := by
        rw [ha, beta_neg₂_atEveryPrime, map_add, map_neg]; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd ?_)
      rw [norm_neg]
      exact step_beta_atEveryPrime s hμ.le hc a
    have e2 : ‖κ0 - (κ + z.β (-s.π a))‖ ≤ μ := by
      rw [← s.φ_norm]
      have : s.φ (κ0 - (κ + z.β (-s.π a))) = (x0 - s.φ (κ + z.β (-s.π a))) + -(x0 - s.φ κ0) := by
        rw [map_sub]; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 ?_)
      rw [norm_neg]
      exact hd0
    obtain ⟨b, hb⟩ := hsep κ0 _ hn.1 hcl' e2
    obtain ⟨b', hb'⟩ := eqv_beta_trans₂_atEveryPrime z ⟨_, hb⟩ (eqv_beta_symm₂_atEveryPrime z hκ')
    exact ⟨κ0, b', hn, by rw [hk, pow_zero, one_smul]; exact hb'⟩
  have hs := (hsum XX hX x1 (by unfold PtAtEveryPrime.Cl; rw [h1]; exact one_pos)).1
  rw [h1] at hs
  have he := Classical.epsilon_spec (p := fun x0 => x0 ∈ XX ∧ s.Clu x0 x1) ⟨x0, hx0, limitVector_eventually⟩
  have heq : x0 = Classical.epsilon fun x0 => x0 ∈ XX ∧ s.Clu x0 x1 := by
    by_contra hne
    have hsub : ({x0, Classical.epsilon fun x0 => x0 ∈ XX ∧ s.Clu x0 x1} : Finset z'.G.CC) ⊆
        XX.filter fun x' => s.Clu x' x1 := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_filter.mpr ⟨hx0, limitVector_eventually⟩
      · rw [Finset.mem_singleton.mp hw]; exact Finset.mem_filter.mpr he
    have h2 := Finset.sum_le_sum_of_subset (f := fun w => z'.m w) hsub
    rw [Finset.sum_pair hne, hs] at h2
    have h3 : 0 < z'.m x0 := hX.1 x0 hx0
    have h4 : 0 < z'.m (Classical.epsilon fun x0 => x0 ∈ XX ∧ s.Clu x0 x1) := hX.1 _ he.1
    omega
  rw [← heq]
  exact (((hcl X M' z').2.2.2.2.2.2.1 x0).2.2.2.1 x' ⟨a, ha⟩).2

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
