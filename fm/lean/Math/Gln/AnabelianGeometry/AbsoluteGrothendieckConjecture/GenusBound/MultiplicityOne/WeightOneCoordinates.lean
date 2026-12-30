import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGeneratorsUnit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Reduction.Lemmas

namespace AbsoluteGrothendieck.W83.CuspMultiplicityOne
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gaussField_theta_ne_zero₄ {n : ℕ} (G : GaussField₂ p n) (k : Fin n) : G.θ k ≠ 0 := fun h0 => by
  simpa [h0] using norm_theta_eq_one₂ G k

theorem eta_ext (h : In p) {X : Ctx p} {M : Mod X} (z : Pt M) {x x' : z.G.CC} (hx : z.Cl x) (hx' : z.Cl x')
    (he : ∀ j k, z.E x' j k = z.E x j k) : z.eta x' = z.eta x := by
  funext i k
  have h1 := (h.clo X M z).1 (fun i => z.eta x' i k - z.eta x i k) (fun j => by
    have := sub_eq_zero.mpr (he j k)
    simpa only [Pt.E, GaussField₂.frm, mul_sub, Finset.sum_sub_distrib] using this) fun c hc => by
    have a1 := ((h.w.cl X M z).2.2.2.2.2.2.2.2 x hx).2.2.1 c hc k
    have a2 := ((h.w.cl X M z).2.2.2.2.2.2.2.2 x' hx').2.2.1 c hc k
    simp only [GaussField₂.frm] at a1 a2 ⊢
    simp only [mul_sub, Finset.sum_sub_distrib, a1, a2, sub_zero]
  exact sub_eq_zero.mp (congrFun h1 i)

theorem eta_eq_zero_of_coordinates_eq_zero (h : In p) {X : Ctx p} {M : Mod X} (z : Pt M) {x : z.G.CC} (hx : z.Cl x)
    (he : ∀ j k, z.E x j k = 0) : z.eta x = 0 := by
  funext i k
  exact congrFun ((h.clo X M z).1 (fun i => z.eta x i k) (fun j => he j k) fun c hc =>
    ((h.w.cl X M z).2.2.2.2.2.2.2.2 x hx).2.2.1 c hc k) i

theorem weight_one_coordinates_of_hypotheses (h : In p) : At_Cut p := by
  classical
  intro X A T M z g B U io x q hz hg hg0 ⟨c1, c2, c3, _⟩
  have hsp := algebraicFormsSpan_holds₉ p h.w
  have key : ∀ (io' : T.KK →+* z.G.CC) (x' : z.G.CC) (q' : z.G.De → X.F), IsPt T.toPre0 M.V z.G io' q' →
      z.eta x' = - z.G.hy (fun δ => M.ab (q' δ)) → ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
      (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
      io' T.x ∈ L → ∀ j k, z.E x' j k = - D k (io' T.x) / z.G.θ k * io' (g j) := by
    intro io' x' q' a1 a2 L x0 F hL D hD hx j k
    have h1 := pullback_form_mul_theta_eq h.w hsp T z hz hg z.G a1 hL hD hx j k
    have h2 := gaussField_theta_ne_zero₄ z.G k
    have h3 : z.E x' j k = - z.G.frm (z.c j) fun i => z.G.hy (fun δ => M.ab (q' δ)) i k := by
      simp [Pt.E, a2, GaussField₂.frm]
    rw [h3]
    field_simp
    linear_combination -h1
  obtain ⟨L, x0, F, hL, D, h1, hD, -, h2⟩ := finiteSetInFiniteExtension_holds p h.w _ z.G {io T.x} fun s hs => by
    rw [Finset.mem_singleton.mp hs]; exact c2.2.2.1
  have hx := h1 (io T.x) (by simp)
  obtain ⟨k, hk⟩ := h2 _ hx c2.2.1
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hg0
  have h3 := key io x q c2 c3 L x0 F hL D hD hx
  have h4 : z.E x j k ≠ 0 := by
    rw [h3]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hk) (gaussField_theta_ne_zero₄ _ k)) ((map_ne_zero io).mpr hj)
  refine ⟨⟨fun h0 => h4 (by simp [Pt.E, h0, GaussField₂.frm]), fun k => ⟨_, fun j => h3 j k⟩⟩, ⟨j, k, h4⟩,
    fun io' x' q' ⟨d1, d2, d3, _⟩ e1 e2 => eta_ext h z c1 d1 fun j k => ?_⟩
  rw [h3, key io' x' q' d2 d3 L x0 F hL D hD (e2 ▸ hx), e1, e2]

theorem weightOneCoordinates_holds (h : In p) : CommonCuspExponent p := by
  intro X A T hn hF
  obtain ⟨la, hla⟩ := CoordinateOnTheLine.exists_unit_pw_canonicalCuspGenerator h.w.gal h.w.lam h.w.cuspCondition₂ T hF hn
  exact ⟨CoordinateOnTheLine.cuspGroupPlace T.toPre0 hF, CoordinateOnTheLine.canonicalCuspGenerator h.w.gal T.toPre0 hF, la, fun c =>
    ⟨CoordinateOnTheLine.cuspGroupPlace_spec T.toPre0 hF c, CoordinateOnTheLine.canonicalCuspGenerator_gen h.w.gal T.toPre0 hF c, hla c⟩⟩

theorem localTheoremReduction_holds : LocalTheoremReduction p := by
  intro hEx hL G1 H0 F _ _ _ _ _ _ ρ1 ρ g n α β x c0 hyp hW hE hT hat hn hN
  let X : Ctx p := ⟨H0, F, ρ, g, n, α, β, x, hyp, hW, hEx.2.2.1 H0 F ρ g n α β x hyp hW c0 hat⟩
  let A : Arith X := ⟨G1, hE.1, ρ1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2, hT⟩
  exact hL X A c0 hat hn (TowerReduction₂.noStableNoncuspidalClass_of_ext hyp hE hN)

theorem genusBound_implication_of_towerGenusLe_of_curve (h4 : In p → TowerGenusLe p) (hE : In p → CurveOfGenusBound p) : W83.GenusBoundMainStatement p := by
  intro h hB h83 X A c0 hat hn hNS
  obtain ⟨a, b, c⟩ := towersAtCuspProperties_holds p h.w X A c0 hn hat
  obtain ⟨T, hT⟩ := h83 X A (hB X A c0 hat hn hNS) a b c
  have := (h.w.gal X A T.toPre0 ⊤ isOpen_univ).1
  exact hE h X A T hn hT (h4 h X A c0 T hat hn hNS hT)

end
end AbsoluteGrothendieck.W83.CuspMultiplicityOne
