import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Assembly
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Lemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.Statement

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem levelTowerEtaComparison_of_etaFormsFromLevelLimit_atEveryPrime (hI : InAtEveryPrime p) (hdec : WeightZeroOneDecompositionAtEveryPrime p) (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (hqw : TowerStabiliserGroupAtEveryPrime p) (hx1 : WeightZeroFormsKillEta₇AtEveryPrime p)
    (hc : EtaFormsFromLevelLimitAtEveryPrime p) : LevelTowerEtaComparisonAtEveryPrime p := by
  intro X A hG
  refine ⟨ppKAtEveryPrime p, fun Φ hB a T f τ q hT hP hQ => ?_⟩
  obtain ⟨m1, hm1⟩ := hc X A hG Φ hB a T f τ q hT hP hQ
  have hch := hP.2.2
  obtain ⟨hA, -, -, -, hreps, -, -⟩ := hb0 X A Φ
  have hw : ∀ (i : ℕ) (c : Fin (Φ.M i).h → ℂ_[p]), (Φ.M i).FormHasWeight 0 c → ∀ b,
      (Φ.z 0).G.frm c (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) = 0 := by
    intro i c hc b
    have hg := gHom_ab_comp_of_isQ₃_atEveryPrime hqw hG Φ a T f τ q hT hP hQ i
    have h := hx1 X A hG Φ a T f τ q hT hP hQ i c (fun r v => (Φ.M i).ab v r) (fun r => isHom_mod_ab_apply₂_atEveryPrime _ r)
      (Submodule.subset_span (by
        have hc' : (fun v : (Φ.M i).V => form c ((Φ.M i).ab v)) ∈ HomsOfWeight₂ p X.ρ (Φ.M i).V 0 := hc
        convert hc' using 2 with v
        simp only [form]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _)) b
    rw [← h]
    simp only [GaussField₂.frm]
    exact Finset.sum_congr rfl fun r _ =>
      congrArg ((Φ.z 0).G.io (c r) * ·) (hy_coordinate_projection_atEveryPrime hI (Φ.z 0).G (fun σ => (Φ.M i).ab (q σ)) hg r b).symm
  refine ⟨⟨m1, fun m hm x hx => ?_⟩, ?_⟩
  · have hy1 : τ (f m (Φ.ι0 m a)) = 1 := (hch m).1.1
    have e0 : (fun j => τ (f m (Φ.ι0 m j))) = fun j => τ (f 0 j) :=
      funext (chain_apply_iota0₃_atEveryPrime Φ a (fun l j => τ (f l j)) hch m)
    have hat0 : Φ.PointTendsToClass 0 (Φ.ancestorZero m x) (fun j => τ (f 0 j)) :=
      (congrArg (Φ.PointTendsToClass 0 (Φ.ancestorZero m x)) e0).mp ((hA m x).2.2.1 a _ hx hy1).2.2.2
    have hE := baseEtaMatrix_eq_mul_of_at_atEveryPrime hb0 Φ a (Φ.ancestorZero m x) _ hat0 (hch 0).1.1
    funext i b
    obtain ⟨L, hL⟩ := (hdec.1 X (Φ.M 0) (Φ.z 0) (Φ.full 0)).2.2
    have hcl : (Φ.z 0).Cl (Φ.x0 (Φ.ancestorZero m x)) :=
      hreps.1 _ (Finset.mem_image_of_mem Φ.x0 (Finset.mem_univ _))
    obtain ⟨-, -, -, -, -, -, -, -, hx2⟩ := hI.cl X (Φ.M 0) (Φ.z 0)
    have h1 := hL _ (Φ.z 0).G (fun i => (Φ.z 0).eta (Φ.x0 (Φ.ancestorZero m x)) i b)
      (fun c hc => (hx2 _ hcl).2.2.1 c hc b) i
    have hneg : ∀ (c : Fin (Φ.M 0).h → ℂ_[p]), (Φ.z 0).G.frm c
        (fun i => - (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b) =
        - (Φ.z 0).G.frm c (fun i => (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b) := fun c => by
      simp only [GaussField₂.frm, mul_neg, Finset.sum_neg_distrib]
    have h2 := hL _ (Φ.z 0).G (fun i => - (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b)
      (fun c hc => by rw [hneg, hw 0 c hc b, neg_zero]) i
    show _ = - (Φ.z 0).G.hy (fun δ => (Φ.M 0).ab (q δ)) i b
    rw [h1, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hneg, hm1 m hm x hx 0 j b, neg_mul, neg_neg, ← hE j b]
    rfl
  · obtain ⟨h1, x', -, hx'⟩ := (hch m1).1
    have hE := ((hA m1 x').2.2.1 a _ hx' h1).1
    refine ⟨Φ.ancestorZero m1 x', hE, fun i => ⟨fun j b => hm1 m1 le_rfl x' hx' i j b, ?_⟩⟩
    intro 𝒴 hEv l φ hl hφ b
    obtain ⟨la, hla⟩ := (hdec.1 X (Φ.M i) (Φ.z i) (Φ.full i)).1 (φ : Φ.V i → ℂ_[p]) φ.2
    let φj : Fin ((Φ.M i).d + 1) → ContinuousPadicComplexHoms p (Φ.V i) := fun j =>
      ⟨fun v => form ((Φ.z i).c j) ((Φ.M i).ab v), by
        obtain ⟨H, -, -, he⟩ := (Φ.z i).c_wt j
        exact he.1⟩
    have hY : 𝒴 φ = ∑ j, la j • τ (f i j) := by
      have hk := eq_zero_on_span_weightZero_atEveryPrime 𝒴 hEv.1 (φ - ∑ j, la j • φj j) (by
        convert hla using 1
        funext v
        simp [φj])
      rw [map_sub, map_sum, sub_eq_zero] at hk
      rw [hk]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hEv.2 j (φj j) fun v => rfl]
    have hg := gHom_ab_comp_of_isQ₃_atEveryPrime hqw hG Φ a T f τ q hT hP hQ i
    have hx := hx1 X A hG Φ a T f τ q hT hP hQ i (ι := Option (Fin ((Φ.M i).d + 1) × Fin (Φ.M i).h))
      (fun o => o.elim 1 fun jr => -(la jr.1 * (Φ.z i).c jr.1 jr.2))
      (fun o => o.elim l fun jr v => (Φ.M i).ab v jr.2)
      (fun o => by
        cases o with
        | none => exact hl
        | some jr => exact isHom_mod_ab_apply₂_atEveryPrime _ jr.2)
      (by
        convert hla using 1
        funext v
        simp only [Fintype.sum_option, Option.elim, Fintype.sum_prod_type, one_mul, form, hφ,
          Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
        congr 1
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring) b
    simp only [Fintype.sum_option, Option.elim, Fintype.sum_prod_type, map_one, one_mul] at hx
    have e1 : (Φ.z 0).G.hy (fun δ => ![l (q δ)]) 0 b = ∑ j, (Φ.z 0).G.io (la j) *
        (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) := by
      rw [eq_neg_of_add_eq_zero_left hx]
      simp only [GaussField₂.frm, map_neg, map_mul, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hy_coordinate_projection_atEveryPrime hI (Φ.z 0).G (fun σ => (Φ.M i).ab (q σ)) hg r b]
      ring
    rw [e1, hY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hm1 m1 le_rfl x' hx' i j b, Algebra.smul_def]
    show _ = _ * ((Φ.z 0).G.io (la j) * _)
    ring

end

end AbsoluteGrothendieck.LevelTower.Pp
