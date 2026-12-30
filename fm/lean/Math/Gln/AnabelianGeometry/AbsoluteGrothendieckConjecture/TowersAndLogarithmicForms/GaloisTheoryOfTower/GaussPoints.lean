import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaussFieldExtensions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.LinearDisjointness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.ConstantExtensionDegree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.ExtensionDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.IsometricExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.DerivationKernel

namespace AbsoluteGrothendieck.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n) {X : Ctx p} {A : Arith X} (T : Pre0 A)

theorem constExt_padicComplex_X : constExt (Qb p) ℂ_[p] RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, disj_constExt_alg, Polynomial.map_X, RatFunc.algebraMap_X]

theorem exists_open_forall_mem_fixedField₃ {m : ℕ} (g : Fin m → T.KK) : ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ ∀ i, g i ∈ T.M V := by
  obtain ⟨N, hN, h⟩ := ga_fixOpenSubgroup T g
  exact ⟨N, hN, fun i d hd => h d hd i⟩

theorem coeff_eq_zero_of_sum_io_mul_eq_zero (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (hx : io T.x ∉ G.C')
    (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK) (hg : LinearIndependent (Qb p) g)
    (h : ∑ i, G.io (a i) * io (g i) = 0) : a = 0 := by
  obtain ⟨V, hV, hgV⟩ := exists_open_forall_mem_fixedField₃ T g
  have := finiteDimensional_ratFunc_fixedField₃ T hV
  obtain ⟨j, hj, hjX⟩ := exists_ratFunc_ringHom_X_eq_of_not_mem_constants G hx
  refine coeff_eq_zero_of_linearIndependent_constExt₂ (k := Qb p) (F := T.M V) (io.comp (algebraMap (T.M V) T.KK)) j ?_ a (fun i => ⟨g i, hgV i⟩) ?_ ?_
  · refine AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂.ratFunc_ringHom_ext₂ _ _ (fun c => ?_) ?_
    · rw [RingHom.comp_apply, ext_constExt_C, hj, ← hio, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
      rfl
    · rw [RingHom.comp_apply, constExt_padicComplex_X, hjX]
      rfl
  · exact LinearIndependent.of_comp (IsScalarTower.toAlgHom (Qb p) (T.M V) T.KK).toLinearMap hg
  · simp only [hj]
    exact h

theorem exists_ringHom_gaussField_x_eq_theta : ∀ G : GaussField₂ p 1, ∃ io : T.KK →+* G.CC,
    (∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) ∧ io T.x = G.θ 0 := by
  intro G
  obtain ⟨j, hj, hjX⟩ := exists_ratFunc_ringHom_X_eq_of_not_mem_constants G (theta_not_mem_constants G 0)
  obtain ⟨io, hio⟩ := GaussFieldAbelConverse.Mx.exists_ringHom_extension_of_algebraic₂ (algebraMap (RatFunc (Qb p)) T.KK)
    (fun z => by
      obtain ⟨q, hq, hz⟩ := pn_towerIntegral T z
      exact ⟨q, hq.ne_zero, hz⟩) (j.comp (constExt (Qb p) ℂ_[p]))
  refine ⟨io, fun s => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK, hio, RingHom.comp_apply, ext_constExt_C, hj]
  · rw [Pre0.x, hio, RingHom.comp_apply, constExt_padicComplex_X, hjX]

variable (p)

theorem gauss_points_statement_of_nonempty_gaussField (hG : Nonempty (GaussField₂ p 1)) : Pnt_Cut p := by
  classical
  intro X A T
  refine ⟨fun V hV => ?_, fun n G io hio hx => ⟨coeff_eq_zero_of_sum_io_mul_eq_zero G T io hio hx, fun L x0 F hL D hxL hD =>
    ⟨?_, fun B => ?_, fun L' x1 F' hL' D' hD' => isLogDerivations_apply_eq_of_mem G hL hL' hD hD', logDerivation_map_eq_map_deriv_mul G T io hio hL hxL hD⟩⟩⟩
  · obtain ⟨G⟩ := hG
    obtain ⟨io, hio, hx⟩ := exists_ringHom_gaussField_x_eq_theta T G
    have hF : io T.x ∈ G.FF := hx ▸ theta_mem_gaussField₄ G 0
    obtain ⟨q, hq⟩ := exists_decompositionGroup_map_eventually_towerAction T V hV G io hio (isAlgebraicOverSubfield_of_mem hF)
    obtain ⟨D, hD⟩ := GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext (genOver_gaussField_self G))
    exact ⟨1, G, io, q, _, _, _, genOver_gaussField_self G, D, hio, hx ▸ theta_not_mem_constants G 0, hF, hD, hq⟩
  · by_contra h
    exact hx (GaussFieldAbelConverse.Ch.derivation_kernel_constants p G.CC (G.ext hL) D hD _ hxL fun k => by_contra fun hk => h ⟨k, hk⟩)
  · obtain ⟨L', x1, F', hL', hS⟩ := exists_genOver_forall_mem_of_isAlgebraic G (insert x0 (B.image io)) (fun s hs => by
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact isAlgebraicOverSubfield_iff_isIntegral.mpr (GaussFieldAbelConverse.KummerKrasner.isIntegral_of_genOver hL)
      · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hs
        exact isAlgebraicOverSubfield_map_of_isAlgebraic₂ T G io hio (isAlgebraicOverSubfield_of_genOver₃ G hL hxL) (pn_towerIntegral T z).isAlgebraic)
    have hle : L ≤ L' := by
      rw [hL.2.2.2.2, Subfield.closure_le]
      rintro a (ha | rfl)
      · exact gaussField_le_of_genOver₂ G hL' ha
      · exact hS _ (Finset.mem_insert_self _ _)
    obtain ⟨D', hD'⟩ := GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext hL')
    exact ⟨L', x1, F', hL', D', hle, fun z hz => hS _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz)),
      hD', fun k s hs => isLogDerivations_apply_eq_of_mem G hL hL' hD hD' k s hs (hle hs)⟩

theorem gauss_points_statement_of_existence (hE : GenusZeroDataExist p) : Pnt_Cut p := gauss_points_statement_of_nonempty_gaussField p (hE.2.1 1)

end
end AbsoluteGrothendieck.CrossedProductTowers.GA
