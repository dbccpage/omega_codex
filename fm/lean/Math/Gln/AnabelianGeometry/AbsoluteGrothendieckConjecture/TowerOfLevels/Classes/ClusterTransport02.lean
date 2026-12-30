import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.AutomorphismExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Clusters02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem cl_theta {g : ℕ} (G : GaussField₂ p g) (j : Fin g) : ‖G.θ j‖ = 1 := by
  have h := G.gauss (MvPolynomial.X j)
  rw [MvPolynomial.eval₂_X] at h
  rw [h, mvPolynomialGaussNorm, MvPolynomial.support_X]
  simp [MvPolynomial.coeff_X]

theorem cl_form_le {h : ℕ} (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) {μ : ℝ} (h0 : 0 ≤ μ) (hc : ∀ i, ‖c i‖ ≤ μ) :
    ‖form c a‖ ≤ μ := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i _ => ?_
  rw [norm_mul, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hc i)

variable {X : Ctx p} {M M' : L0.Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')

theorem cl_step_beta {μ : ℝ} (h0 : 0 ≤ μ)
    (hc : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) (a : M'.B) : ‖z'.β a - s.φ (z.β (s.π a))‖ ≤ μ := by
  have h1 : s.φ (z.β (s.π a)) = ∑ l ∈ Finset.univ.map s.ι, z'.G.θ l * z'.G.io (form (z'.c l) a) := by
    rw [Finset.sum_map, Pt.β, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, s.φ_θ, s.mapCompEmbedding, s.hc]
  rw [h1, Pt.β, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map s.ι)), add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l hl => ?_
  rw [norm_mul, cl_theta, one_mul, z'.G.io_norm]
  refine cl_form_le _ _ h0 (hc l ?_)
  rintro ⟨j, rfl⟩
  simp at hl

theorem cl_pi (a : M'.B) : ∃ d : M.B, s.π a = (p : ℤ_[p]) ^ s.k • d := by
  obtain ⟨w, hw, rfl⟩ := genusZero_exists_mem_ab_eq M' a
  choose d hd using ((s.hV w).1 hw).2
  exact ⟨d, (s.hπ w hw).symm.trans (funext hd)⟩

theorem cluster_of_eqv₄ (hI : ClassesOfPoint p) {μ C : ℝ} (hF : s.Fine μ C) {x w : z'.G.CC} {κ : z.G.CC} (hx : z'.Cl x)
    (hw : z'.Cl w) (he : Eqv z'.β x w) (h : s.Clu x κ) : s.Clu w κ := by
  obtain ⟨a, rfl⟩ := he
  obtain ⟨κ0, b, n0, rfl⟩ := h
  obtain ⟨κ1, n1, d1⟩ := hF.2.2.2.1 x hx
  obtain ⟨κ2, n2, d2⟩ := hF.2.2.2.1 _ hw
  have d0 : ‖x - s.φ κ0‖ ≤ μ := (n0.2 κ1 n1.1).trans d1
  have c0 : z.Cl (κ0 + z.β (s.π a)) := by
    unfold Pt.Cl
    rw [(((hI X M z).2.2.2.2.2.2.1 κ0).2.2.2.1 _ ⟨s.π a, rfl⟩).1]
    exact n0.1
  have d3 : ‖κ2 - (κ0 + z.β (s.π a))‖ ≤ μ := by
    rw [← s.φ_norm, map_sub, map_add]
    have : s.φ κ2 - (s.φ κ0 + s.φ (z.β (s.π a))) =
        -(x + z'.β a - s.φ κ2) + ((x - s.φ κ0) + (z'.β a - s.φ (z.β (s.π a)))) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) ?_)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le d0 (cl_step_beta s hF.1.le hF.2.2.1 a))
  obtain ⟨c, hc⟩ := hF.2.1 _ _ n2.1 c0 d3
  obtain ⟨d, hd⟩ := cl_pi s a
  refine ⟨κ2, c + b - d, n2, ?_⟩
  rw [smul_sub, smul_add, cl_beta_sub, cl_beta_add, ← hd]
  linear_combination hc

theorem cluster_transport_eq (hI : In p) {μ C : ℝ} (hF : s.Fine μ C) (T : Tr z z) (T' : Tr z' z') {x' w' : z'.G.CC}
    {x w : z.G.CC} {c c' : M.B} (hx : z'.Cl x') (hw : z'.Cl w') (he : Eqv z'.β w' (T'.map x'))
    (h1 : s.Clu (T'.map x') (T.map (x + z.β c))) (h2 : s.Clu w' (w + z.β c')) :
    ∃ a : M.B, w + z.β c' = T.map x + z.β (T.y.q c) + z.β ((p : ℤ_[p]) ^ s.k • a) := by
  have hc := (levelClassesAtPoint_transport_map_iff T' hI.tr x').2 hx
  have := cluster_eq_add_beta_prime_pow_smul s hF hc h1 (cluster_of_eqv₄ s hI.cl hF hw hc he h2)
  rwa [transport_map_add_beta₇] at this

theorem cl_q_conj {v : X.F} (hv : v ∈ M.V) (y : Sym M M) (hy : y.Conj v) (a : M.B) : y.q a = a := by
  obtain ⟨w, hw, rfl⟩ := genusZero_exists_mem_ab_eq M a
  rw [← y.hq w hw, hy.2 w hw, mod_ab_conj_of_mem M hv hw]

end
end AbsoluteGrothendieck.LevelTower.Cl
