import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.FormsAtHigherLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Lemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.CompositeSteps

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {Φ : FamAtEveryPrime A}

theorem coeff_compositeStep_iota_eq_sum_atEveryPrime (i n : ℕ) (j : Φ.J i) (r : Fin (Φ.M (i + n)).h) :
    (Φ.z (i + n)).c (ppιAtEveryPrime Φ i n j) r = ∑ r', GaussFieldAbelConverse.zc p (ppπAtEveryPrime Φ i n (Pi.single r 1) r') * (Φ.z i).c j r' := by
  rw [← form_pi_single_one₃ ((Φ.z (i + n)).c (ppιAtEveryPrime Φ i n j)) r, form_compositeStep_iota_atEveryPrime]
  rfl

theorem norm_coeff_compositeStep_iota_le_atEveryPrime (i n : ℕ) (j : Φ.J i) (r : Fin (Φ.M (i + n)).h) :
    ‖(Φ.z (i + n)).c (ppιAtEveryPrime Φ i n j) r‖ ≤ ∑ r', ‖(Φ.z i).c j r'‖ := by
  rw [coeff_compositeStep_iota_eq_sum_atEveryPrime]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r' _ => ?_)
  rw [norm_mul, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)

theorem frm_hy_higherLevel_eq_phi0_atEveryPrime (hI : InAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) (hG : G0AtEveryPrime X) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) (hT : Φ.GeneratedWithMatrixAction T f)
    (hP : Φ.SendsGeneratorsToChain a T f τ) (hQ : Φ.IsLiftingSection T τ q) (i k : ℕ) (j : Φ.J i) (b : Φ.J 0) :
    (Φ.z (i + k)).G.frm ((Φ.z (i + k)).c (ppιAtEveryPrime Φ i k j))
      (fun r => Φ.φ0 (i + k) ((Φ.z 0).G.hy (fun δ => (Φ.M (i + k)).ab (q δ)) r b)) =
    Φ.φ0 (i + k) ((Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b)) := by
  have hg := gHom_ab_comp_of_isQ₃_atEveryPrime hqw hG Φ a T f τ q hT hP hQ (i + k)
  have hlin := ((hI.hy _ _ (Φ.z 0).G).2.1 _ hg).2.2.2.1 _ (ppπAtEveryPrime Φ i k)
  obtain ⟨-, -, hW, -⟩ := hqw X A hG Φ a T f τ hT hP
  obtain ⟨W, hW1, ⟨S, hS, hS'⟩, -⟩ := hW q hQ (i + k)
  have hgerm := ((hI.hy _ _ (Φ.z 0).G).2.1 _ hlin.1).2.1 (fun δ => (Φ.M i).ab (q δ))
    ⟨S, hS, fun σ hσ => ab_eq_compositeStep_projection_atEveryPrime i k _ ((hW1 σ).1 (hS' σ hσ)).2⟩
  rw [hgerm.2]
  simp only [GaussField₂.frm, map_sum, map_mul, phi0_apply_io₂_atEveryPrime, hlin.2, Finset.mul_sum, GaussField₂.zp, RingHom.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_compositeStep_iota_eq_sum_atEveryPrime, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [map_mul]
  ring

end

end AbsoluteGrothendieck.LevelTower.Pp
