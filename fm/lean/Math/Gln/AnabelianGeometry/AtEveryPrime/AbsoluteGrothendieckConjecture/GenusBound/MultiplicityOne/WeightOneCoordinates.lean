import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.WeightOneCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement


namespace AbsoluteGrothendieck.W83.CuspMultiplicityOne
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eta_ext_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {x x' : z.G.CC} (hx : z.Cl x) (hx' : z.Cl x')
    (he : ∀ j k, z.E x' j k = z.E x j k) : z.eta x' = z.eta x := by
  funext i k
  have h1 := (h.clo X M z).1 (fun i => z.eta x' i k - z.eta x i k) (fun j => by
    have := sub_eq_zero.mpr (he j k)
    simpa only [PtAtEveryPrime.E, GaussField₂.frm, mul_sub, Finset.sum_sub_distrib] using this) fun c hc => by
    have a1 := ((h.w.cl X M z).2.2.2.2.2.2.2.2 x hx).2.2.1 c hc k
    have a2 := ((h.w.cl X M z).2.2.2.2.2.2.2.2 x' hx').2.2.1 c hc k
    simp only [GaussField₂.frm] at a1 a2 ⊢
    simp only [mul_sub, Finset.sum_sub_distrib, a1, a2, sub_zero]
  exact sub_eq_zero.mp (congrFun h1 i)

theorem eta_eq_zero_of_coordinates_eq_zero_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {x : z.G.CC} (hx : z.Cl x)
    (he : ∀ j k, z.E x j k = 0) : z.eta x = 0 := by
  funext i k
  exact congrFun ((h.clo X M z).1 (fun i => z.eta x i k) (fun j => he j k) fun c hc =>
    ((h.w.cl X M z).2.2.2.2.2.2.2.2 x hx).2.2.1 c hc k) i

theorem weight_one_coordinates_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) : At_Cut_atEveryPrime p := by
  classical
  intro X A T M z g B U io x q hz hg hg0 ⟨c1, c2, c3, _⟩
  have hsp := algebraicFormsSpan_holds₉_atEveryPrime p h.w
  have key : ∀ (io' : T.KK →+* z.G.CC) (x' : z.G.CC) (q' : z.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io' q' →
      z.eta x' = - z.G.hy (fun δ => M.ab (q' δ)) → ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
      (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
      io' T.x ∈ L → ∀ j k, z.E x' j k = - D k (io' T.x) / z.G.θ k * io' (g j) := by
    intro io' x' q' a1 a2 L x0 F hL D hD hx j k
    have h1 := pullback_form_mul_theta_eq_atEveryPrime h.w hsp T z hz hg z.G a1 hL hD hx j k
    have h2 := gaussField_theta_ne_zero₄ z.G k
    have h3 : z.E x' j k = - z.G.frm (z.c j) fun i => z.G.hy (fun δ => M.ab (q' δ)) i k := by
      simp [PtAtEveryPrime.E, a2, GaussField₂.frm]
    rw [h3]
    field_simp
    linear_combination -h1
  obtain ⟨L, x0, F, hL, D, h1, hD, -, h2⟩ := finiteSetInFiniteExtension_holds_atEveryPrime p h.w _ z.G {io T.x} fun s hs => by
    rw [Finset.mem_singleton.mp hs]; exact c2.2.2.1
  have hx := h1 (io T.x) (by simp)
  obtain ⟨k, hk⟩ := h2 _ hx c2.2.1
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hg0
  have h3 := key io x q c2 c3 L x0 F hL D hD hx
  have h4 : z.E x j k ≠ 0 := by
    rw [h3]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hk) (gaussField_theta_ne_zero₄ _ k)) ((map_ne_zero io).mpr hj)
  refine ⟨⟨fun h0 => h4 (by simp [PtAtEveryPrime.E, h0, GaussField₂.frm]), fun k => ⟨_, fun j => h3 j k⟩⟩, ⟨j, k, h4⟩,
    fun io' x' q' ⟨d1, d2, d3, _⟩ e1 e2 => eta_ext_atEveryPrime h z c1 d1 fun j k => ?_⟩
  rw [h3, key io' x' q' d2 d3 L x0 F hL D hD (e2 ▸ hx), e1, e2]

theorem genusBound_implication_of_towerGenusLe_of_curve_atEveryPrime (h4 : InAtEveryPrime p → TowerGenusLeAtEveryPrime p) (hE : InAtEveryPrime p → CurveOfGenusBoundAtEveryPrime p) : W83.GenusBoundMainStatementAtEveryPrime p := by
  intro h hB h83 X A c0 hat hn hNS
  obtain ⟨a, b, c⟩ := towersAtCuspProperties_holds_atEveryPrime p h.w X A c0 hn hat
  obtain ⟨T, hT⟩ := h83 X A (hB X A c0 hat hn hNS) a b c
  have := (h.w.gal X A T.toPre0AtEveryPrime ⊤ isOpen_univ).1
  exact hE h X A T hn hT (h4 h X A c0 T hat hn hNS hT)

end

end AbsoluteGrothendieck.W83.CuspMultiplicityOne
