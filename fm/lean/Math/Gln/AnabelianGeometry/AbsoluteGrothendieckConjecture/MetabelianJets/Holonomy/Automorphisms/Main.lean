import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Automorphisms.LineAndPlane
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets

namespace AbsoluteGrothendieck.TM.HolonomyTower.Iso
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.TM.HolonomyTower.Lat AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem is_tail {X : AbsoluteGrothendieck.TM.Ctx p} {T : Tow X} {i : ℕ} {M : AbsoluteGrothendieck.TM.Mod X} (Λ : Lat T i M) (G : GaussField₂ p Λ.g) (n : ℕ → ℕ)
    {B μ : ℝ} (k : ℕ) (v : X.F) (α : Fin Λ.g → ℂ_[p]) (h0 : 0 ≤ μ)
    (hμ : ∀ j, k < j → B * (p : ℝ) ^ (-(n j : ℤ)) ≤ μ) (hB : ∀ l, ‖α l‖ ≤ B)
    (hα : ∀ l, Λ.lv l ≤ k → α l = Λ.C l v) :
    ‖-∑ l, G.θ l * G.io ((p : ℂ_[p]) ^ n (Λ.lv l) * α l) + Λ.bk G n k v‖ ≤ μ := by
  unfold Lat.bk
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l _ => ?_
  split_ifs with h
  · rw [hα l h, sub_self, norm_zero]; exact h0
  · rw [zero_sub, norm_neg, norm_mul, AbsoluteGrothendieck.W71.GaussFieldEmbeddings.θ_norm1, one_mul, map_mul, norm_mul, map_pow, map_natCast,
      norm_pow, G.norm_p, G.io_norm]
    refine le_trans ?_ (hμ _ (not_le.1 h))
    rw [zpow_neg, zpow_natCast, inv_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB l) (by positivity)

theorem is_main : LinePlaneAutomorphisms p := by
  intro hT X T i M Λ G n B hA
  refine ⟨is_line Λ n, is_plane Λ n, fun k _ y hy => line_levelPoint_form_eq_levelForm Λ n G k hy, fun σ hσ => ?_, ?_⟩
  · obtain ⟨N, N', n1, n2, n3, n4, n5, n6, -⟩ := Λ.mat 1 T.V.one_mem σ hσ
    obtain ⟨φ, f1, f2, f3, f4⟩ := (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p _ _ G G ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) N N' n1 n2 n3).1
    obtain ⟨α, H, hH, -, -, hα⟩ := hA.2 1 T.V.one_mem
    obtain ⟨j, j0, a1, a2, a3, a4, -, a6⟩ := is_pair Λ n hT G T.V.one_mem hσ
      (RingEquiv.ofBijective φ ⟨φ.injective, f4 n4⟩) N (fun l j h => (n5 l j h).1) n6 f1 f2 f3 α H hH hα
    refine ⟨j, j0, a1, fun a => by rw [a2]; exact f2 a, a3, a4, ?_⟩
    rw [a6, lt_one (is_add T), map_zero, mul_zero]
  · intro k g0 G0 ι ψ μ hk hS h0 hμ v hv
    have anti : Antitone T.W := antitone_nat_of_succ_le T.anti
    have hv' := is_le T k hv
    obtain ⟨s1, s2, s3, s4⟩ := hS
    obtain ⟨N, N', n1, n2, n3, n4, n5, n6, n7⟩ := Λ.mat v hv' 1 T.H.one_mem
    obtain ⟨φ, f1, f2, f3, f4⟩ := (AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p _ _ G G (((1 : X.H0) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) N N' n1 n2 n3).2
      g0 G0 ι ψ ψ s2 s3 s4 s2 (fun a => (s3 a).trans (congrArg G.io (galoisAct_one_apply (X := X) a).symm)) (fun j => by
        have hj : Λ.lv (ι j) ≤ k := (s1 _).1 ⟨j, rfl⟩
        rw [s4, Finset.sum_eq_single (ι j) (fun l _ hl => ?_) (by simp)]
        · rw [n7 rfl _ _ (anti hj hv), if_pos rfl, map_one, mul_one]
        · by_cases h : Λ.lv l = Λ.lv (ι j)
          · rw [n7 rfl _ _ (anti (h.le.trans hj) hv), if_neg hl, map_zero, mul_zero]
          · rw [(n5 _ _ h).1, map_zero, mul_zero])
    obtain ⟨α, H, hH, hB, hC, hα⟩ := hA.2 v hv'
    obtain ⟨j, j0, a1, a2, a3, a4, a5, a6⟩ := is_pair Λ n hT G hv' T.H.one_mem
      (RingEquiv.ofBijective φ ⟨φ.injective, f4 n4⟩) N (fun l j h => (n5 l j h).1) n6 f1
      (fun a => by
        rw [galoisAct_one_apply]
        show φ (G.io a) = _
        rw [← s3, f2]) f3 α H hH hα
    have c1 : ch (1 : X.H0) = 1 := by simp [ch, chi]
    refine ⟨j, j0, a1, fun a => by rw [a2]; exact f2 a, by rw [a3, c1, map_one],
      by rw [a4, c1, one_zpow, map_one], a6, ?_⟩
    rw [a5]
    exact is_tail Λ G n k v α h0 hμ hB fun l hl => hC l (anti hl hv)

end
end AbsoluteGrothendieck.TM.HolonomyTower.Iso
