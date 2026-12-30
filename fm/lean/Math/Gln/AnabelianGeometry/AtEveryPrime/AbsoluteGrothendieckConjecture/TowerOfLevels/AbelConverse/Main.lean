import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.AbelConverse.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Reductions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.AbelConverse.LevelData

namespace AbsoluteGrothendieck.LevelTower.AbelConverse
open AbsoluteGrothendieck.PointsSpecialisationsForms AbsoluteGrothendieck.PointsSpecialisationsForms.Lr AbsoluteGrothendieck.PointsSpecialisationsForms.Tp
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PointsSpecialisationsForms.Lv Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def visiblePointsFiniteAtEveryPrime {X : CtxAtEveryPrime p} (M : L0.ModAtEveryPrime X) (z : PtAtEveryPrime M) : Prop :=
  ∃ (δ : ℕ) (Y : Fin δ → Fin (M.d + 1) → z.G.CC), δ < M.R ∧ IsGenericHyperplaneSection p z.G.θ Y ∧
      (∀ y, z.IsVisible₂ y ↔ y ≠ 0 ∧ ∃ (i : Fin δ) (la : z.G.CC), y = la • Y i) ∧
      ∀ y, z.IsVisible₂ y → ∀ XX, z.Reps XX → ∃ (g : Fin (M.d + 1) → L0.Rat p y) (v : L0.Rat p y),
        ∀ (φ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), z.IsVisible₂ y' →
        (∀ (j k : Fin (M.d + 1)) (r : L0.Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (g j) * D k (φ v)

theorem visiblePointsFinite_of_level₂_atEveryPrime (hC : InCAtEveryPrime p) {X : CtxAtEveryPrime p} (M : L0.ModAtEveryPrime X) (z : PtAtEveryPrime M) (hL : z.Level)
    (XX : Finset z.G.CC) (hXX : z.Reps XX) (hP : lr_Pack_atEveryPrime z XX) : visiblePointsFiniteAtEveryPrime M z := by
  obtain ⟨δ, U, MU, A, B, w, hAB, hBA, hU0, hinj, hMU, hθY, hw, h1, h2, hco, htr, hform⟩ := hP
  have hcrv := crv_linear_image_of_trdeg_le_one z.G.θ (gaussField_theta_algebraicIndependent z.G) A B hAB hBA U hU0 hinj hθY hco htr
  have hne : ∀ a, lr_mv z.G.io B (U a) ≠ 0 := fun a => (hcrv.2.1 a).1
  have hw' : ∀ x ∈ XX, z.E x ≠ 0 → w x ≠ 0 := fun x hx h => ((hw x hx).resolve_left h).1
  have hvis : ∀ y, z.IsVisible₂ y ↔ y ≠ 0 ∧ ∃ (a : Fin δ) (la : z.G.CC), y = la • lr_mv z.G.io B (U a) := fun y => by
    rw [vis_iff_ne_zero_and_sum_ne_zero_atEveryPrime hC z hL XX hXX w hw]
    exact and_congr_right fun hy => proportionalSum_ne_zero_iff_exists_smul XX _ z.E w _ MU hMU hne h1 h2 y hy
  have hfrm : ∀ XX', z.Reps XX' → ∀ y j k, z.G.frm (z.c j) (fun i => z.etaAt XX' y i k) =
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w y j k := fun XX' hXX' y j k =>
    lr_frm_S_atEveryPrime hC z hL XX hXX w hw XX' hXX' y j k
  refine ⟨δ, fun a => lr_mv z.G.io B (U a), ?_, hcrv, hvis,
    lr_last_atEveryPrime z XX w U MU A B hAB hBA hU0 hvis hfrm h1 hform⟩
  · have h3 := lr_abs_card XX _ z.E w hw' _ MU hMU hne h1 hcrv.2.2.1
    have h4 := (hC.cl1 X M z).2.2.2.2.1 XX hXX
    have h5 : XX.card ≤ ∑ x ∈ XX, z.m x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x hx => hXX.1 x hx
    omega

theorem ab_lev_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) {X : CtxAtEveryPrime p} (M : L0.ModAtEveryPrime X) (z : PtAtEveryPrime M) (hF : M.IsFull)
    (hL : z.Level) (hA : ab_P_atEveryPrime z) : visiblePointsFiniteAtEveryPrime M z := by
  obtain ⟨XX, hXX⟩ := (hC.cl1 X M z).2.2.2.1
  exact visiblePointsFinite_of_level₂_atEveryPrime hC M z hL XX hXX (abelConverse_conclusion_of_abelConverseData_atEveryPrime z XX hXX (ab_asm_atEveryPrime hC hG hR (derivationAgreementNormBound_holds p) z hF hL hA XX hXX))

theorem abelRelationAnyGenus_of_levelEtaRankOne₂_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) : L1.AbelRelationAnyGenusAtEveryPrime p := by
  intro X hNS M z hF h3
  have hA := abel_relation_of_three_cusps_atEveryPrime hC hG (formalPart_of_gaussFieldCocycle_atEveryPrime p hC hG) (determinant_reduction_of_gaussFieldCocycle_atEveryPrime p hC hG) X hNS M z hF h3
  refine ⟨fun XX hXX => ?_, fun hLv => ?_⟩
  · obtain ⟨N, hh, μ, -, -, -, -, -, h⟩ := hA
    exact ⟨N, fun _ => GaussFieldAbelConverse.zc p hh, μ, h XX hXX⟩
  obtain ⟨δ, Y, -, hCrv, hV, hform⟩ := ab_lev_atEveryPrime hC hG hR M z hF hLv hA
  have h1 := (chowFormExistence_holds p _ _ δ z.G.θ Y z.IsVisible₂ hCrv hV).1
  refine fun y hy => ⟨(h1 y hy).1, (h1 y hy).2, fun XX hXX u hu => ?_⟩
  obtain ⟨g, v, hg⟩ := hform y hy XX hXX
  obtain ⟨q, hq⟩ := implicitDifferentialTrdegOne₂ p _ _ (h1 y hy).1 u v fun a ha => hu ((z.G.memIffMemRangeEmbedding _).2 ⟨a, ha⟩)
  refine ⟨fun j => g j * q, fun φ y' hy' hφ hθ L x0 F hL D hD hr j k => ?_⟩
  rw [hg φ y' ((h1 y hy).2 y' hy' (spec_of_algHom_ratio hy.1 φ hφ) hθ).1 hφ L x0 F hL D hD hr j k,
    hq φ L (D k) hr (hD k).2.1 (hD k).2.2.1 fun a => (hD k).2.2.2.1 _ ((z.G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩), map_mul,
    mul_assoc]

theorem chowFormAnyGenus_of_levelEtaRankOne₂_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) : L1.ChowFormAnyGenusAtEveryPrime p := by
  intro X hNS M z hF h3 hLv
  obtain ⟨δ, Y, hδ, hCrv, hV, -⟩ := ab_lev_atEveryPrime hC hG hR M z hF hLv
    (abel_relation_of_three_cusps_atEveryPrime hC hG (formalPart_of_gaussFieldCocycle_atEveryPrime p hC hG) (determinant_reduction_of_gaussFieldCocycle_atEveryPrime p hC hG) X hNS M z hF h3)
  obtain ⟨Ch, h⟩ := (chowFormExistence_holds p _ _ δ z.G.θ Y z.IsVisible₂ hCrv hV).2
  exact ⟨δ, Ch, hδ, h⟩

end

end AbsoluteGrothendieck.LevelTower.AbelConverse
