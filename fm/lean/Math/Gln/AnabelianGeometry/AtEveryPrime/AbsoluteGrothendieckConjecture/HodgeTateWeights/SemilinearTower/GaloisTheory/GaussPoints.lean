import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.GaussPoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.GaussChainRule

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem exists_isOpen_forall_mem_fixedField₃_atEveryPrime {m : ℕ} (g : Fin m → T.KK) : ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ ∀ i, g i ∈ T.M V := by
  obtain ⟨N, hN, h⟩ := ga_fixOpenSubgroup_atEveryPrime T g
  exact ⟨N, hN, fun i d hd => h d hd i⟩

theorem gauss_coeff_eq_zero_of_linearIndependent_atEveryPrime (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (hx : io T.x ∉ G.C')
    (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK) (hg : LinearIndependent (Qb p) g)
    (h : ∑ i, G.io (a i) * io (g i) = 0) : a = 0 := by
  obtain ⟨V, hV, hgV⟩ := exists_isOpen_forall_mem_fixedField₃_atEveryPrime T g
  have := finiteDimensional_fixedField_of_isOpen₆_atEveryPrime T hV
  obtain ⟨j, hj, hjX⟩ := exists_ratFunc_hom_of_not_mem_constants G hx
  refine constants_eq_zero_of_linearIndependent (k := Qb p) (F := T.M V) (io.comp (algebraMap (T.M V) T.KK)) j ?_ a (fun i => ⟨g i, hgV i⟩) ?_ ?_
  · refine AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂.ratFunc_ringHom_ext₂ _ _ (fun c => ?_) ?_
    · rw [RingHom.comp_apply, ext_constExt_C, hj, ← hio, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
      rfl
    · rw [RingHom.comp_apply, constExt_padicComplex_X₂, hjX]
      rfl
  · exact LinearIndependent.of_comp (IsScalarTower.toAlgHom (Qb p) (T.M V) T.KK).toLinearMap hg
  · simp only [hj]
    exact h

theorem exists_tower_embedding_gaussField_atEveryPrime : ∀ G : GaussField₂ p 1, ∃ io : T.KK →+* G.CC,
    (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) ∧ io T.x = G.θ 0 := by
  intro G
  obtain ⟨j, hj, hjX⟩ := exists_ratFunc_hom_of_not_mem_constants G (theta_not_mem_constants₂ G 0)
  obtain ⟨io, hio⟩ := GaussFieldAbelConverse.Mx.exists_ringHom_extension_of_algebraic₂ (algebraMap (RatFunc (Qb p)) T.KK)
    (fun z => by
      obtain ⟨q, hq, hz⟩ := pn_towerIntegral_atEveryPrime T z
      exact ⟨q, hq.ne_zero, hz⟩) (j.comp (constExt (Qb p) ℂ_[p]))
  refine ⟨io, fun s => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK, hio, RingHom.comp_apply, ext_constExt_C, hj]
  · rw [Pre0AtEveryPrime.x, hio, RingHom.comp_apply, constExt_padicComplex_X₂, hjX]
variable (p)

theorem gauss_points_of_nonempty_gaussField_atEveryPrime (hG : Nonempty (GaussField₂ p 1)) : Pnt_Cut_atEveryPrime p := by
  classical
  intro X A T
  refine ⟨fun V hV => ?_, fun n G io hio hx => ⟨gauss_coeff_eq_zero_of_linearIndependent_atEveryPrime G T io hio hx, fun L x0 F hL D hxL hD =>
    ⟨?_, fun B => ?_, fun L' x1 F' hL' D' hD' => logDerivations_unique G hL hL' hD hD', logDerivation_embedding_chain_rule_atEveryPrime G T io hio hL hxL hD⟩⟩⟩
  · obtain ⟨G⟩ := hG
    obtain ⟨io, hio, hx⟩ := exists_tower_embedding_gaussField_atEveryPrime T G
    have hF : io T.x ∈ G.FF := hx ▸ theta_mem_gaussField₆ G 0
    obtain ⟨q, hq⟩ := exists_eventually_decomposition_acts_via_inf_atEveryPrime T V hV G io hio (isAlgebraicOverSubfield_of_mem hF)
    obtain ⟨D, hD⟩ := GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext (genOver_gaussField_self₂ G))
    exact ⟨1, G, io, q, _, _, _, genOver_gaussField_self₂ G, D, hio, hx ▸ theta_not_mem_constants₂ G 0, hF, hD, hq⟩
  · by_contra h
    exact hx (GaussFieldAbelConverse.Ch.derivation_kernel_constants p G.CC (G.ext hL) D hD _ hxL fun k => by_contra fun hk => h ⟨k, hk⟩)
  · obtain ⟨L', x1, F', hL', hS⟩ := exists_genOver_forall_mem₂ G (insert x0 (B.image io)) (fun s hs => by
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact isAlgebraicOverSubfield_iff_isIntegral.mpr (GaussFieldAbelConverse.KummerKrasner.isIntegral_of_genOver hL)
      · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hs
        exact isAlgebraicOverSubfield_embedding_of_isAlgebraic₃_atEveryPrime T G io hio (isAlgebraicOverSubfield_of_genOver₄ G hL hxL) (pn_towerIntegral_atEveryPrime T z).isAlgebraic)
    have hle : L ≤ L' := by
      rw [hL.2.2.2.2, Subfield.closure_le]
      rintro a (ha | rfl)
      · exact gaussField_le_of_genOver₃ G hL' ha
      · exact hS _ (Finset.mem_insert_self _ _)
    obtain ⟨D', hD'⟩ := GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext hL')
    exact ⟨L', x1, F', hL', D', hle, fun z hz => hS _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz)),
      hD', fun k s hs => logDerivations_unique G hL hL' hD hD' k s hs (hle hs)⟩

theorem gauss_points_of_existence_atEveryPrime (hE : GenusZeroDataExistAtEveryPrime p) : Pnt_Cut_atEveryPrime p := gauss_points_of_nonempty_gaussField_atEveryPrime p (hE.2.1 1)

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
