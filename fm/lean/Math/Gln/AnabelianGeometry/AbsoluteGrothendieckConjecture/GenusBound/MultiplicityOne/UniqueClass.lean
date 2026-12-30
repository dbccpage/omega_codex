import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.WeightOneCoordinates

namespace AbsoluteGrothendieck.W83.CuspMultiplicityOne
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M M' : Mod X}

theorem frm_step {z : Pt M} {z' : Pt M'} (s : Step z z') (j : Fin (M.d + 1)) (y : Fin M'.h → z'.G.CC) :
    z'.G.frm (z'.c (s.ι j)) y = z'.G.frm (z.c j) (s.πC y) := by
  classical
  have h1 : ∀ i', z'.c (s.ι j) i' = ∑ i, GaussFieldAbelConverse.zc p (s.π (Pi.single i' 1) i) * z.c j i := fun i' => by
    have h2 := s.hc j (Pi.single i' 1)
    rw [form, Finset.sum_eq_single i' (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)] at h2
    simpa [form] using h2
  simp only [GaussField₂.frm, Step.πC, h1, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by
    change z'.G.zp _ * _ * _ = _
    ring

theorem frm_le {n h : ℕ} (G : GaussField₂ p n) (c : Fin h → ℂ_[p]) (y : Fin h → G.CC) {μ : ℝ} (h0 : 0 ≤ μ)
    (hy : ∀ i, ‖y i‖ ≤ μ) : ‖G.frm c y‖ ≤ ‖c‖ * μ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (norm_nonneg _) h0) fun i _ => by
    rw [norm_mul, G.io_norm]
    exact mul_le_mul (norm_le_pi_norm c i) (hy i) (norm_nonneg _) (norm_nonneg _)

theorem norm_block_sub_parent_le {z : Pt M} {z' : Pt M'} (s : Step z z') {μ C : ℝ} (hf : s.Fine μ C) {x' : z'.G.CC}
    {x : z.G.CC} (hx' : z'.Cl x') (hp : s.Par x' x) (j k : Fin (M.d + 1)) :
    ‖z'.E x' (s.ι j) (s.ι k) - s.φ (z.E x j k)‖ ≤ ‖z.c j‖ * μ := by
  have h1 : s.φ (z.E x j k) = z'.G.frm (z.c j) fun i => s.φ (z.eta x i k) := by
    simp only [Pt.E, GaussField₂.frm, map_sum, map_mul, s.mapCompEmbedding]
  have h2 : z'.E x' (s.ι j) (s.ι k) - s.φ (z.E x j k) = z'.G.frm (z.c j) fun i =>
      s.πC (fun i' => z'.eta x' i' (s.ι k)) i - s.φ (z.eta x i k) := by
    rw [h1, Pt.E, frm_step]
    simp only [GaussField₂.frm, mul_sub, Finset.sum_sub_distrib]
  rw [h2]
  exact frm_le _ _ _ hf.1.le fun i => (hf.2.2.2.2.2 x' x hx' hp).1 i k

theorem exists_pos_forall_lt_imp_eq_zero {ι : Type} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ S, f i < δ → f i = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S _ ih =>
    obtain ⟨δ, h1, h2⟩ := ih
    rcases (hf a).eq_or_lt with h3 | h3
    · exact ⟨δ, h1, fun i hi h4 => (Finset.mem_insert.mp hi).elim (fun e => e ▸ h3.symm) fun e => h2 i e h4⟩
    · exact ⟨min δ (f a), lt_min h1 h3, fun i hi h4 => (Finset.mem_insert.mp hi).elim
        (fun e => absurd (e ▸ h4) (not_lt.mpr (min_le_right _ _))) fun e => h2 i e (h4.trans_le (min_le_left _ _))⟩

theorem exists_constant_parent_of_norm_lt (h : In p) (z : Pt M) : ∃ δ μ1 : ℝ, 0 < δ ∧ 0 < μ1 ∧ ∀ (z' : Pt M') (s : Step z z') (μ C : ℝ),
    μ ≤ μ1 → s.Fine μ C → ∀ x', z'.Cl x' → (∀ j k, ‖z'.E x' (s.ι j) (s.ι k)‖ < δ) →
      ∃ κ, z.Cl κ ∧ z.eta κ = 0 ∧ ‖x' - s.φ κ‖ ≤ μ := by
  classical
  obtain ⟨XX, hX⟩ := (h.w.cl X M z).2.2.2.1
  obtain ⟨δ, h1, h2⟩ := exists_pos_forall_lt_imp_eq_zero (XX ×ˢ (Finset.univ : Finset (Fin (M.d + 1) × Fin (M.d + 1))))
    (fun a => ‖z.E a.1 a.2.1 a.2.2‖) fun _ => norm_nonneg _
  have h3 : 0 < ‖z.c‖ + 1 := by positivity
  refine ⟨δ, δ / (‖z.c‖ + 1), h1, div_pos h1 h3, fun z' s μ C hμ hf x' hx' hE => ?_⟩
  obtain ⟨κ, a1, a2⟩ := hf.2.2.2.1 x' hx'
  obtain ⟨x0, b1, b2⟩ := hX.2.2 κ a1.1
  have b3 := (((h.w.cl X M z).2.2.2.2.2.2.1 x0).2.2.2.1 κ b2).2
  refine ⟨κ, a1.1, b3.trans (eta_eq_zero_of_coordinates_eq_zero h z (hX.1 x0 b1) fun j k => ?_), a2⟩
  refine norm_eq_zero.mp (h2 (x0, j, k) (Finset.mem_product.mpr ⟨b1, Finset.mem_univ _⟩) ?_)
  have c1 := norm_block_sub_parent_le s hf hx' ⟨κ, a1, eqv_beta_symm₂ z b2⟩ j k
  have c2 : ‖z.c j‖ * μ < δ := by
    have := norm_le_pi_norm z.c j
    rw [le_div_iff₀ h3] at hμ
    nlinarith [hf.1, norm_nonneg (z.c j)]
  change ‖z.E x0 j k‖ < δ
  rw [← s.φ_norm, show s.φ (z.E x0 j k) = z'.E x' (s.ι j) (s.ι k) + -(z'.E x' (s.ι j) (s.ι k) - s.φ (z.E x0 j k))
    by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hE j k) ?_)
  rw [norm_neg]
  exact c1.trans_lt c2

theorem exists_cluster_representative (hcl : ClassesOfPoint p) {z : Pt M} {z' : Pt M'} (s : Step z z') (hk : s.k = 0) {μ C : ℝ}
    (hf : s.Fine μ C) (XX : Finset z'.G.CC) (hX : z'.Reps XX) (x1 : z.G.CC) (h1 : z.m x1 = 1) (x' : z'.G.CC)
    (hx' : z'.Cl x') (κ : z.G.CC) (hκ : Eqv z.β x1 κ) (hd : ‖x' - s.φ κ‖ ≤ μ) :
    ∃ x0 ∈ XX, s.Clu x0 x1 ∧ Eqv z'.β x0 x' := by
  obtain ⟨hμ, hsep, hc, hnear, hsum, -⟩ := hf
  have hm : ∀ x y, Eqv z.β x y → z.m y = z.m x := fun x y h => ((hcl X M z).2.2.2.2.2.2.1 x).2.2.2.1 y h |>.1
  obtain ⟨x0, hx0, a, ha⟩ := hX.2.2 x' hx'
  have limitVector_eventually : s.Clu x0 x1 := by
    obtain ⟨κ0, hn, hd0⟩ := hnear x0 (hX.1 x0 hx0)
    have hκ' : Eqv z.β x1 (κ + z.β (-s.π a)) := eqv_beta_trans₂ z hκ ⟨_, rfl⟩
    have hcl' : z.Cl (κ + z.β (-s.π a)) := by
      unfold Pt.Cl
      rw [hm _ _ hκ', h1]
      exact one_pos
    have e1 : ‖x0 - s.φ (κ + z.β (-s.π a))‖ ≤ μ := by
      have : x0 - s.φ (κ + z.β (-s.π a)) = (x' - s.φ κ) + -(z'.β a - s.φ (z.β (s.π a))) := by
        rw [ha, beta_neg₂, map_add, map_neg]; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd ?_)
      rw [norm_neg]
      exact step_beta s hμ.le hc a
    have e2 : ‖κ0 - (κ + z.β (-s.π a))‖ ≤ μ := by
      rw [← s.φ_norm]
      have : s.φ (κ0 - (κ + z.β (-s.π a))) = (x0 - s.φ (κ + z.β (-s.π a))) + -(x0 - s.φ κ0) := by
        rw [map_sub]; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 ?_)
      rw [norm_neg]
      exact hd0
    obtain ⟨b, hb⟩ := hsep κ0 _ hn.1 hcl' e2
    obtain ⟨b', hb'⟩ := eqv_beta_trans₂ z ⟨_, hb⟩ (eqv_beta_symm₂ z hκ')
    exact ⟨κ0, b', hn, by rw [hk, pow_zero, one_smul]; exact hb'⟩
  exact ⟨x0, hx0, limitVector_eventually, a, ha⟩

theorem eqv_and_multiplicity_eq_one (hcl : ClassesOfPoint p) {z : Pt M} {z' : Pt M'} (s : Step z z') (hk : s.k = 0) {μ C : ℝ}
    (hf : s.Fine μ C) (x1 : z.G.CC) (h1 : z.m x1 = 1) (x' x'' : z'.G.CC) (hx' : z'.Cl x') (hx'' : z'.Cl x'')
    (κ κ' : z.G.CC) (hκ : Eqv z.β x1 κ) (hκ' : Eqv z.β x1 κ') (hd : ‖x' - s.φ κ‖ ≤ μ) (hd' : ‖x'' - s.φ κ'‖ ≤ μ) :
    Eqv z'.β x' x'' ∧ z'.m x' = 1 := by
  classical
  obtain ⟨XX, hX⟩ := (hcl X M' z').2.2.2.1
  obtain ⟨a, a1, a2, a3⟩ := exists_cluster_representative hcl s hk hf XX hX x1 h1 x' hx' κ hκ hd
  obtain ⟨b, b1, b2, b3⟩ := exists_cluster_representative hcl s hk hf XX hX x1 h1 x'' hx'' κ' hκ' hd'
  have hs := (hf.2.2.2.2.1 XX hX x1 (by unfold Pt.Cl; rw [h1]; exact one_pos)).1
  rw [h1] at hs
  have h3 : 0 < z'.m a := hX.1 a a1
  have h4 : 0 < z'.m b := hX.1 b b1
  have hab : a = b := by
    by_contra hne
    have h2 := Finset.sum_le_sum_of_subset (f := fun w => z'.m w) (show ({a, b} : Finset z'.G.CC) ⊆
        XX.filter fun x' => s.Clu x' x1 from fun w hw => by
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_filter.mpr ⟨a1, a2⟩
      · rw [Finset.mem_singleton.mp hw]; exact Finset.mem_filter.mpr ⟨b1, b2⟩)
    rw [Finset.sum_pair hne, hs] at h2
    omega
  have h5 := Finset.single_le_sum (f := fun w => z'.m w) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨a1, a2⟩ : a ∈ XX.filter fun x' => s.Clu x' x1)
  rw [hs] at h5
  refine ⟨eqv_beta_trans₂ z' (eqv_beta_symm₂ z' a3) (hab ▸ b3), ?_⟩
  rw [(((hcl X M' z').2.2.2.2.2.2.1 a).2.2.2.1 x' a3).1]
  omega

end
end AbsoluteGrothendieck.W83.CuspMultiplicityOne
