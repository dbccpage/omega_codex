import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.PairRange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.StepClusters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.PairsTwistedInvariants

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Ps
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')

include s in
theorem ps_le {v : X.F} (hv : v ∈ M'.V) : v ∈ M.V := ((s.hV v).mp hv).1

theorem ps_row (D : ps_D z' M.V) {v : X.F} (hv : v ∈ M.V) (j : Fin (M.d + 1)) (k : Fin (M'.d + 1)) :
    D.N v (s.ι j) k = (1 : Matrix (Fin (M'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]) (s.ι j) k := by
  refine ps_uniq z' (s.ι j) (fun w hw => ?_) k
  obtain ⟨h1, h2⟩ := ps_D_N D hv w hw
  rw [← h2, Matrix.one_mulVec]
  simp only [ps_f, s.hc]
  rw [← s.hπ _ h1, ← s.hπ _ hw, TowerLatticeConjugation.isHom_apply_conj₂ (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂ M).1 hv (ps_le s hw)]

theorem ps_eta (hT : TransportPreservesMultiplicity p) (D : ps_D z' M.V) (g : ps_G D) (x : z'.G.CC) (hx : z'.Cl x) (i : Fin M'.h)
    (j : Fin (M.d + 1)) : z'.eta (ps_mp D g x) i (s.ι j) =
      tw z' (D.y g.1.1).q.toLinearMap g.1.2 (fun i0 => z'.eta x i0 (s.ι j)) i := by
  have h := (hT X X M' M' z' z' (ps_tr D g) x).2 hx i (s.ι j)
  have hσ : (ps_tr D g).y.σ = 1 := (D.conj _ g.2.1).1
  rw [hσ, ps_chi_one, map_one, one_mul, ps_tr_map] at h
  rw [h]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  have hN : ∀ k, (ps_tr D g).N (s.ι j) k = (1 : Matrix (Fin (M'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]) (s.ι j) k :=
    ps_row s D g.2.1 j
  rw [Finset.sum_eq_single (s.ι j)]
  · rw [hN, Matrix.one_apply_eq, map_one, mul_one]
    rfl
  · intro k _ hk
    rw [hN, Matrix.one_apply_ne hk.symm, map_zero, mul_zero]
  · simp

theorem ps_count (hC : ClassesOfPoint p) {μ C : ℝ} (hF : s.Fine μ C) {κ : z.G.CC} (hκ : z.Cl κ) :
    ∃ T : Finset z'.G.CC, T.card ≤ M.R ∧ ∀ x, z'.Cl x → s.Clu x κ → ∃ x0 ∈ T, Eqv z'.β x0 x := by
  classical
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := hF
  obtain ⟨XX', hX'⟩ := (hC X M' z').2.2.2.1
  obtain ⟨-, -, -, ⟨XX, hX⟩, hs, -, hK, -⟩ := hC X M z
  have hr := Fox.range_beta_proj_iff_cong_zero M M' s.k s.π s.hV s.hπ z.β
  refine ⟨XX'.filter fun x => s.Clu x κ, ?_, fun x hx hc => ?_⟩
  · obtain ⟨κ0, hκ0, e⟩ := hX.2.2 κ hκ
    have h5 : z.m κ ≤ M.R := by
      rw [((hK κ0).2.2.2.1 κ e).1, ← hs XX hX]
      exact (Finset.single_le_sum (f := z.m) (fun _ _ => Nat.zero_le _) hκ0).trans (Nat.le_succ _)
    refine le_trans ?_ h5
    rw [← (h4 XX' hX' κ hκ).1, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun y hy => hX'.1 y (Finset.mem_filter.mp hy).1
  · obtain ⟨x0, hx0, e⟩ := hX'.2.2 x hx
    refine ⟨x0, Finset.mem_filter.mpr ⟨hx0, ?_⟩, e⟩
    exact (Step.cluster_iff_near₂ s hC h1 hr (h3 x0 (hX'.1 x0 hx0)) hκ).mpr
      (Step.st_nr s h0.le h2 ((Step.cluster_iff_near₂ s hC h1 hr (h3 x hx) hκ).mp hc) (Eta.et_symm z' e))

theorem ps_sys (hC : ClassesOfPoint p) (hT : TransportPreservesMultiplicity p) (hP : TransportsAndPairsExist p) {μ C : ℝ} (hF : s.Fine μ C)
    (hS : s.Stab M.V) (hL : ∀ (t : Tr z z) (t' : Tr z' z') (v : X.F), t'.y.Conj v → s.Compat s t t' →
      ∀ x' κ, z'.Cl x' → s.Clu x' κ → s.Clu (t'.map x') (t.map κ)) : ∃ Γ mp q, IsPairGroupAction s Γ mp q := by
  obtain ⟨D, hB⟩ := ps_D_ex hC hP (s.Blk s) hS
  refine ⟨ps_G D, ps_mp D, fun v => (D.y v).q.toLinearMap, fun v hv w hw => ?_, fun g =>
    ⟨g.2.1, g.2.2.1, g.2.2.2.1, ps_eta s hT D g, ps_mem_fix D g⟩, fun x' κ hx' hκ hc δ hδ => ?_⟩
  · show (D.y v).q (M'.ab w) = _
    rw [← (D.y v).hq w hw, (D.conj v hv).2 w hw]
  obtain ⟨v, hv, ev⟩ := (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂ M).2 (-z.P κ δ)
  obtain ⟨t, ht, -, htγ, htm⟩ := ((hP.2 X M).2.2 z).1 v hv δ
  obtain ⟨t', hy, hN, hco⟩ := (((hP.2 X M).2.2 z).2 M' M M' z' z z' s s).1 t (D.y v) (D.N v)
    ((D.conj v hv).1.trans ht.1.symm) (fun w hw => ((D.conj v hv).2 w hw).trans (ht.2 w (ps_le s hw)).symm)
    (D.lat v hv) (hB v hv)
  obtain ⟨g, hg, hgγ, hgm⟩ := ps_of_tr D t' hv hy hN
  have hk : t.map κ = κ := by
    rw [htm, ev, Eta.et_neg, Eta.et_P z (show δ ∈ Eta.et_St z κ from hδ)]
    ring
  have hn : ∀ n : ℕ, z'.Cl (ps_mp D (g ^ n) x') ∧ s.Clu (ps_mp D (g ^ n) x') κ := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, map_one]
      exact ⟨hx', hc⟩
    | succ n ih =>
      rw [pow_succ', map_mul, Equiv.Perm.mul_apply, hgm]
      refine ⟨?_, ?_⟩
      · unfold Pt.Cl
        rw [(hT X X M' M' z' z' t' _).1]
        exact ih.1
      · have h := hL t t' v (hy ▸ D.conj v hv) hco _ κ ih.1 ih.2
        rwa [hk] at h
  obtain ⟨T, hT1, hT2⟩ := ps_count s hC hF hκ
  choose f hf1 hf2 using fun n => hT2 _ (hn n).1 (hn n).2
  obtain ⟨b, hb⟩ := ps_orbit (ps_St D x') g T M.R hT1 f hf1 fun m n e => by
    have h1 := ps_mp_eqv D (g ^ m)⁻¹ (Eta.et_trans z' (Eta.et_symm z' (hf2 m)) (e ▸ hf2 n))
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at h1
    exact h1
  obtain ⟨v', hv', ev'⟩ := (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂ M').2 (-b)
  have hγ : ∀ (n : ℕ) (a : z.G.CC), (g ^ n).1.2 (s.φ a) = s.φ ((δ ^ n).1 a) := by
    intro n
    induction n with
    | zero => exact fun a => rfl
    | succ n ih =>
      intro a
      rw [pow_succ, pow_succ]
      show (g ^ n).1.2 (g.1.2 (s.φ a)) = s.φ ((δ ^ n).1 (δ.1 a))
      rw [hgγ, hco.2.2.2.1, htγ, ih]
  refine ⟨⟨(v', 1), ps_mem_one D (ps_le s hv') hv'⟩ * g ^ M.R.factorial, ?_, hγ _, fun i => ?_⟩
  · rw [map_mul, Equiv.Perm.mul_apply, (ps_mem_fix D _ hv').2, hb]
    show x' + z'.β b + z'.β (M'.ab v') = x'
    rw [ev', Eta.et_neg]
    ring
  · show _ ∣ M.ab (v' * g.1.1 ^ M.R.factorial) i - _
    rw [hg, TowerLatticeConjugation.isHom_apply_mul (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂ M).1 (ps_le s hv') (M.V.pow_mem hv _),
      Fox.isHom_map_pow_eq_nsmul (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂ M).1 hv, ev]
    simpa using ((s.hV v').mp hv').2 i

theorem ps_main (p : ℕ) [Fact p.Prime] : GaussPointPairsProperty p := by
  intro _ hC hT hP hSt X M M' z z' s _ hS
  obtain ⟨⟨μ, h0, h1⟩, ⟨C, h2⟩, -⟩ := hSt X M M' z z' s
  obtain ⟨-, h3, h4⟩ := ((hP.2 X M).2.2 z).2 M' M M' z' z z' s s
  filter_upwards [h2 μ h0 h1, h4] with N hF hL
  refine ps_sys (s.scale N) hC hT hP hF (fun v hv => ?_) hL
  obtain ⟨y, N', h5, h6, h7⟩ := hS v hv
  exact ⟨y, N', h5, h3 y N' N h6 h7, h7⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.Ps
end
