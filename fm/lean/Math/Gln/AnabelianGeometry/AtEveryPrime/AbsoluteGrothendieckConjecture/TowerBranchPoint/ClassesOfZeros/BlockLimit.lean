import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.BlockLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.MultiplicityOneClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs


namespace AbsoluteGrothendieck.W82.Cm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem cm_m_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {x y : z.G.CC} (h : Eqv z.β x y) : z.m y = z.m x ∧ z.eta y = z.eta x :=
  ((hcl X M z).2.2.2.2.2.2.1 x).2.2.2.1 y h

theorem cm_cl_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) {x y : z.G.CC} (h : Eqv z.β x y) (hx : z.Cl x) : z.Cl y := by
  unfold PtAtEveryPrime.Cl
  rw [(cm_m_atEveryPrime hcl z h).1]
  exact hx

theorem clu_of_norm_sub_le_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ C : ℝ} (hf : s.Fine μ C) {x' : z'.G.CC} (hx : z'.Cl x')
    {κ : z.G.CC} (hκ : z.Cl κ) (hd : ‖x' - s.φ κ‖ ≤ μ) : s.Clu x' κ := by
  obtain ⟨κ0, hn, hd0⟩ := hf.2.2.2.1 x' hx
  have e2 : ‖κ0 - κ‖ ≤ μ := by
    rw [← s.φ_norm, show s.φ (κ0 - κ) = (x' - s.φ κ) + -(x' - s.φ κ0) by rw [map_sub]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd ?_)
    rwa [norm_neg]
  obtain ⟨b, hb⟩ := hf.2.1 κ0 κ hn.1 hκ e2
  exact ⟨κ0, b, hn, hb⟩

theorem cm_par_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {x' : z'.G.CC} {κ : z.G.CC} (h : s.Clu x' κ) : s.Par x' κ := by
  obtain ⟨κ0, a, h1, h2⟩ := h
  exact ⟨κ0, h1, _, h2⟩

theorem clu_of_eqv_of_depth_zero_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hk : s.k = 0) {x' : z'.G.CC} {κ κ' : z.G.CC}
    (h : s.Clu x' κ) (e : Eqv z.β κ κ') : s.Clu x' κ' := by
  obtain ⟨κ0, h1, h2⟩ := cm_par_atEveryPrime s h
  obtain ⟨a, ha⟩ := eqv_beta_trans₂_atEveryPrime z h2 e
  exact ⟨κ0, a, h1, by rw [hk, pow_zero, one_smul]; exact ha⟩

open Classical in
theorem cm_child_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ C : ℝ} (hf : s.Fine μ C)
    {κ : z.G.CC} (hκ : z.Cl κ) : ∃ x', z'.Cl x' ∧ s.Clu x' κ := by
  obtain ⟨XX, hX⟩ := (hcl X M' z').2.2.2.1
  have h1 := (hf.2.2.2.2.1 XX hX κ hκ).1
  obtain ⟨x', h2, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne (Nat.ne_of_gt hκ))
  exact ⟨x', hX.1 _ (Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2⟩

theorem cm_fine_atEveryPrime (hs : StepPropertiesAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') : ∃ μ0 C : ℝ, 0 < μ0 ∧
    ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in atTop, (s.scale N).Fine μ C := by
  obtain ⟨⟨μ0, h0, hsep⟩, ⟨C, hC⟩, -⟩ := hs X M M' z z' s
  exact ⟨μ0, C, h0, fun μ a b => hC μ a fun κ κ' c1 c2 c3 => hsep κ κ' c1 c2 (c3.trans b)⟩

theorem exists_limit_class_eventually_clu_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ0 C : ℝ} (h0 : 0 < μ0)
    (𝒰 : Ultrafilter ℕ) (ν : ℕ → ℕ) (hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ n in (𝒰 : Filter ℕ), (s.scale (ν n)).Fine μ C)
    (x : ℕ → z'.G.CC) (hx : ∀ᶠ n in (𝒰 : Filter ℕ), (s.pt (ν n)).Cl (x n)) :
    ∃ κ0 : z.G.CC, z.Cl κ0 ∧ Tendsto x 𝒰 (𝓝 (s.φ κ0)) ∧ ∀ᶠ n in (𝒰 : Filter ℕ), (s.scale (ν n)).Clu (x n) κ0 := by
  have h1 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ κ, (s.scale (ν N)).Near (x N) κ := by
    filter_upwards [hx, hF μ0 h0 le_rfl] with N a b
    obtain ⟨κ, h, -⟩ := b.2.2.2.1 (x N) a
    exact ⟨κ, h⟩
  obtain ⟨κ, hκ⟩ := h1.choice
  have h2 : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (𝒰 : Filter ℕ), ‖x N - s.φ (κ N)‖ ≤ μ := fun μ a b => by
    filter_upwards [hx, hF μ a b, hκ] with N c d e
    obtain ⟨κ', h, h'⟩ := d.2.2.2.1 (x N) c
    exact (e.2 κ' h.1).trans h'
  obtain ⟨XX, hXX⟩ := (hcl X M z).2.2.2.1
  have h3 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ y ∈ (XX : Set z.G.CC), Eqv z.β y (κ N) :=
    hκ.mono fun N h => hXX.2.2 _ h.1
  obtain ⟨y, hyX, hy⟩ := (Ultrafilter.eventually_exists_mem_iff XX.finite_toSet).mp h3
  obtain ⟨a, ha⟩ := Eventually.choice (r := fun N a => κ N = y + z.β a) hy
  obtain ⟨a0, -, h4⟩ := isCompact_univ.ultrafilter_le_nhds' (𝒰.map a) Filter.univ_mem
  have h5 : Tendsto κ 𝒰 (𝓝 (y + z.β a0)) :=
    (tendsto_congr' ha).mpr (tendsto_const_nhds.add (((continuous_beta₂_atEveryPrime z).tendsto a0).comp h4))
  have hφ : Continuous s.φ := (AddMonoidHomClass.isometry_of_norm s.φ s.φ_norm).continuous
  have h6 : Tendsto (fun N => x N - s.φ (κ N)) 𝒰 (𝓝 0) := by
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [h2 (min (ε / 2) μ0) (lt_min (half_pos hε) h0) (min_le_right _ _)] with N h
    exact (h.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have h7 : Tendsto x 𝒰 (𝓝 (s.φ (y + z.β a0))) := by simpa using h6.add ((hφ.tendsto _).comp h5)
  have h8 : z.Cl (y + z.β a0) := cm_cl_atEveryPrime hcl z ⟨a0, rfl⟩ (hXX.1 y hyX)
  refine ⟨_, h8, h7, ?_⟩
  filter_upwards [hx, hF μ0 h0 le_rfl, (Metric.tendsto_nhds.mp h7) μ0 h0] with N b c d
  rw [dist_eq_norm] at d
  exact clu_of_norm_sub_le_atEveryPrime (s.scale (ν N)) c b h8 d.le

theorem cm_eta_lim_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ0 C : ℝ} (h0 : 0 < μ0) (F : Filter ℕ) (ν : ℕ → ℕ)
    (hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ n in F, (s.scale (ν n)).Fine μ C) (x : ℕ → z'.G.CC)
    (η : Fin M.h → Fin (M.d + 1) → z.G.CC)
    (hx : ∀ᶠ n in F, (s.pt (ν n)).Cl (x n) ∧ ∃ κ, (s.scale (ν n)).Par (x n) κ ∧ z.eta κ = η) (i : Fin M.h)
    (j : Fin (M.d + 1)) :
    Tendsto (fun n => s.πC (fun i' => (onAtEveryPrime z' (s.pt (ν n))).eta (x n) i' (s.ι j)) i) F (𝓝 (s.φ (η i j))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hx, hF (min (ε / 2) μ0) (lt_min (half_pos hε) h0) (min_le_right _ _)] with n a b
  obtain ⟨κ, a1, rfl⟩ := a.2
  rw [dist_eq_norm]
  exact (((b.2.2.2.2.2 _ κ a.1 a1).1 i j).trans (min_le_left _ _)).trans_lt (half_lt_self hε)

theorem cm_frm_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (j : Fin (M.d + 1)) (y : Fin M'.h → z'.G.CC) :
    z'.G.frm (z'.c (s.ι j)) y = ∑ i, z'.G.io (z.c j i) * s.πC y i := by
  have h1 : ∀ i', z'.c (s.ι j) i' = ∑ i, GaussFieldAbelConverse.zc p (s.π (Pi.single i' 1) i) * z.c j i := fun i' => by
    have := s.hc j (Pi.single i' 1)
    rw [form, Finset.sum_eq_single i' (fun b _ hb => by simp [hb]) (by simp)] at this
    simpa [form] using this
  simp only [GaussField₂.frm, StepAtEveryPrime.πC, h1, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by simp only [GaussField₂.zp, RingHom.comp_apply]; ring

theorem cm_E_lim_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ0 C : ℝ} (h0 : 0 < μ0) (F : Filter ℕ) (ν : ℕ → ℕ)
    (hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ n in F, (s.scale (ν n)).Fine μ C) (x : ℕ → z'.G.CC)
    (η : Fin M.h → Fin (M.d + 1) → z.G.CC)
    (hx : ∀ᶠ n in F, (s.pt (ν n)).Cl (x n) ∧ ∃ κ, (s.scale (ν n)).Par (x n) κ ∧ z.eta κ = η)
    (j k : Fin (M.d + 1)) : Tendsto (fun n => (onAtEveryPrime z' (s.pt (ν n))).E (x n) (s.ι j) (s.ι k)) F
      (𝓝 (s.φ (z.G.frm (z.c j) fun i => η i k))) := by
  have h1 := tendsto_finset_sum Finset.univ fun i _ =>
    (cm_eta_lim_atEveryPrime s h0 F ν hF x η hx i k).const_mul (z'.G.io (z.c j i))
  simp only [GaussField₂.frm, map_sum, map_mul, s.mapCompEmbedding]
  exact h1.congr fun n => (cm_frm_atEveryPrime (s.scale (ν n)) j _).symm

end

end AbsoluteGrothendieck.W82.Cm
