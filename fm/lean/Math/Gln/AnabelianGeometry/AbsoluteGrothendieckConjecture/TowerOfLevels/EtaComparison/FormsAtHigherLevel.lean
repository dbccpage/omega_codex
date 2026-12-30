import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.CompositeSteps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} {Φ : Fam A}

theorem form_pi_single_one₃ {h : ℕ} (c : Fin h → ℂ_[p]) (r : Fin h) : form c (Pi.single r 1) = c r := by
  unfold form
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'
    simp [Pi.single_apply, hr']
  · intro h'; exact absurd (Finset.mem_univ r) h'

theorem coeff_compositeStep_iota_eq_sum (i n : ℕ) (j : Φ.J i) (r : Fin (Φ.M (i + n)).h) :
    (Φ.z (i + n)).c (ppι Φ i n j) r = ∑ r', GaussFieldAbelConverse.zc p (ppπ Φ i n (Pi.single r 1) r') * (Φ.z i).c j r' := by
  rw [← form_pi_single_one₃ ((Φ.z (i + n)).c (ppι Φ i n j)) r, form_compositeStep_iota]
  rfl

theorem norm_coeff_compositeStep_iota_le (i n : ℕ) (j : Φ.J i) (r : Fin (Φ.M (i + n)).h) :
    ‖(Φ.z (i + n)).c (ppι Φ i n j) r‖ ≤ ∑ r', ‖(Φ.z i).c j r'‖ := by
  rw [coeff_compositeStep_iota_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r' _ => ?_)
  rw [norm_mul, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)

theorem norm_frm_le_mul {g h : ℕ} (G : GaussField₂ p g) (c : Fin h → ℂ_[p]) (w : Fin h → G.CC) (C ε : ℝ) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hc : ∀ r, ‖c r‖ ≤ C) (hw : ∀ r, ‖w r‖ ≤ ε) : ‖G.frm c w‖ ≤ C * ε := by
  unfold GaussField₂.frm
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC hε) fun r _ => ?_
  rw [norm_mul, G.io_norm]
  exact mul_le_mul (hc r) (hw r) (norm_nonneg _) hC

theorem frm_hy_higherLevel_eq_phi0 (hI : In p) (hqw : TowerStabiliserGroup p) (hG : G0 X) (a : Φ.J 0) (T : Pre0 A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) (hT : Φ.GeneratedWithMatrixAction T f)
    (hP : Φ.SendsGeneratorsToChain a T f τ) (hQ : Φ.IsLiftingSection T τ q) (i k : ℕ) (j : Φ.J i) (b : Φ.J 0) :
    (Φ.z (i + k)).G.frm ((Φ.z (i + k)).c (ppι Φ i k j))
      (fun r => Φ.φ0 (i + k) ((Φ.z 0).G.hy (fun δ => (Φ.M (i + k)).ab (q δ)) r b)) =
    Φ.φ0 (i + k) ((Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b)) := by
  have hg := gHom_ab_comp_of_isQ₃ hqw hG Φ a T f τ q hT hP hQ (i + k)
  have hlin := ((hI.hy _ _ (Φ.z 0).G).2.1 _ hg).2.2.2.1 _ (ppπ Φ i k)
  obtain ⟨-, -, hW, -⟩ := hqw X A hG Φ a T f τ hT hP
  obtain ⟨W, hW1, ⟨S, hS, hS'⟩, -⟩ := hW q hQ (i + k)
  have hgerm := ((hI.hy _ _ (Φ.z 0).G).2.1 _ hlin.1).2.1 (fun δ => (Φ.M i).ab (q δ))
    ⟨S, hS, fun σ hσ => ab_eq_compositeStep_projection i k _ ((hW1 σ).1 (hS' σ hσ)).2⟩
  rw [hgerm.2]
  simp only [GaussField₂.frm, map_sum, map_mul, phi0_apply_io₂, hlin.2, Finset.mul_sum, GaussField₂.zp, RingHom.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_compositeStep_iota_eq_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [map_mul]
  ring

end
end AbsoluteGrothendieck.LevelTower.Pp
