import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TowerClasses.HyperplanePointClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TowerClasses.AlgebraicPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalTheoremCompleteCurves

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.K
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers (closedSurfaceTowers_Gal)
open AbsoluteGrothendieck.L0 (Qb form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt)
variable {p : ℕ} [Fact p.Prime]

theorem n_pts (hO : DifferentialOfCharacter p) : ProPGrothendieck.C.ClosedSurfaceGroupGalois.WithoutMarkedPairing.ExistenceOfClasses p → AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClassesOfPoint p → AlgebraicFormsSpan p → HyperplanePointGivesBlock p →
    ∀ (X : Base p) (A : Arith X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → Pts1 A := by
  classical
  intro hEx hCl hSp hC3 B A hH V hV _
  obtain ⟨X, rfl, -⟩ := hEx.2.2.1 B hH
  obtain ⟨M, rfl, hM⟩ := (hEx.2.2.2 X).1 V hV
  obtain ⟨-, -, e3, -, e5⟩ := (hEx.2.2.2 X).2.2 M
  obtain ⟨z, hz⟩ := e3 A hM
  obtain ⟨-, act, c, up, U1, hP, -, -, -, hU⟩ := e5 z
  obtain ⟨-, -, -, ⟨XX, hX⟩, c5, -, c7, -⟩ := hCl X M z
  have hs := hSp X A M z hz hM
  letI := AbsoluteGrothendieck.TowerFormsPoints.KY.gaussFieldAlgebraOverPadicAlgCl z.G
  let y : z.G.CC → Fin (M.d + 1) → z.G.CC := fun x j =>
    z.E x j (Classical.epsilon fun k => ∃ i, z.E x i k ≠ 0)
  refine ⟨_, _, z.G.CC, inferInstance, inferInstance, inferInstance, inferInstance, z.G.θ, XX.image y, hs,
    AbsoluteGrothendieck.TowerFormsPoints.KY.algebraicIndependent_theta_over_algClosure z.G, ?_, fun T g io hg hg0 h0 => ?_⟩
  · have h1 := c5 XX hX
    have h2 : XX.card ≤ ∑ x ∈ XX, z.m x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x hx => hX.1 x hx
    have h3 := Finset.card_image_le (s := XX) (f := y)
    have h4 : 2 * X.g - 2 = 2 * (X.g - 1) := by omega
    rw [Mod.R, h4, mul_left_comm] at h1
    show _ ≤ 2 * (M.V.index * (X.g - 1) + 1)
    omega
  · obtain ⟨Bs, U0, -, g1, g2, g3, g4⟩ := closedSurfaceTowers_Gens p X.toBase A T.toPre0 M.V ∅ hV (by simp)
    obtain ⟨x, q, x1, x2, x3⟩ := hC3 X A T M z g Bs (U0 ⊓ act.G) (io : T.KK →+* z.G.CC) hz hg hg0
      ⟨g1.inter hU.1, g2, g3, fun u hu => g4 u hu.1⟩
      ⟨g1.inter hU.1, inf_le_right.trans hU.2.1, fun σ hσ => hU.2.2.1 σ hσ.2, fun u hu => hU.2.2.2 u hu.2⟩
      (fun s => io.commutes s) h0
    obtain ⟨L, x0, F, hL, D, h1, hD, -, h2⟩ := AbsoluteGrothendieck.TowerFormsPoints.finiteSetInFiniteExtension_holds p (AbsoluteGrothendieck.W83.genusBound_hypotheses p).w _ z.G {io T.x} fun s hs => by
      rw [Finset.mem_singleton.mp hs]; exact x2.2.2.1
    have hx := h1 (io T.x) (by simp)
    have := (closedSurfaceTowers_Gal p X.toBase A T.toPre0 M.V hV).1
    have key : ∀ j k, z.E x j k = - D k (io T.x) / z.G.θ k * io (g j) := fun j k => by
      have k1 := ((((hO X.toBase A T M.V hV).1 _ (hs.1 j)).2 _ (hg j)).1 _ (z.c j) M.ab hP.2.2.1
        (fun _ _ => rfl) _ z.G (io : T.KK →+* z.G.CC) q L x0 F hL D x2.1 x2.2.1 hx hD x2.2.2.2).2 k
      have k2 : z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (q δ)) i k) * z.G.θ k =
          io (g j) * D k (io T.x) := by simpa using k1
      have k3 := AbsoluteGrothendieck.W83.CuspMultiplicityOne.gaussField_theta_ne_zero₄ z.G k
      have k4 : z.E x j k = - z.G.frm (z.c j) fun i => z.G.hy (fun δ => M.ab (q δ)) i k := by
        simp [Pt.E, x3, GaussField₂.frm]
      rw [k4]
      field_simp
      linear_combination -k2
    obtain ⟨k, hk⟩ := h2 _ hx x2.2.1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hg0
    obtain ⟨x1', hx1, he⟩ := hX.2.2 x x1
    have hE : z.E x1' = z.E x := by
      funext j k
      simp only [Pt.E, ((c7 x1').2.2.2.1 x he).2]
    have hex : ∃ k, ∃ i, z.E x1' i k ≠ 0 := ⟨k, j, by
      rw [hE, key]
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hk) (AbsoluteGrothendieck.W83.CuspMultiplicityOne.gaussField_theta_ne_zero₄ _ k)) ((map_ne_zero io).mpr hj)⟩
    obtain ⟨i, hi⟩ := Classical.epsilon_spec hex
    have hy : ∀ j, y x1' j = _ * io (g j) := fun j => (congrFun (congrFun hE j) _).trans (key j _)
    have hne := left_ne_zero_of_mul ((hy i).symm.trans_ne hi)
    exact ⟨y x1', Finset.mem_image_of_mem _ hx1, _, fun j => by rw [hy j, inv_mul_cancel_left₀ hne]⟩

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N

theorem ProPGrothendieck.C.key_of (p : ℕ) [Fact p.Prime] (hO : AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.DifferentialOfCharacter p) : ProPGrothendieck.KeyPointsOfMetabelianJets p :=
  have := Fact.mk hO
  AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.n_pts hO ProPGrothendieck.C.ClosedSurfaceGroupGalois.WeightOneForms₄.algebraic_point_existence_holds (AbsoluteGrothendieck.LocalTheoremCompleteCurves₂.completeCurve_InN p).cl (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.K.algebraicFormsSpan_of p ProPGrothendieck.C.ClosedSurfaceGroupGalois.WeightOneForms₄.algebraic_point_existence_holds) (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.K.hyperplanePointGivesClass_of (AbsoluteGrothendieck.LocalTheoremCompleteCurves₂.completeCurve_InN p).pt)
