import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.DerivationLeibnizRule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs


namespace AbsoluteGrothendieck.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem form_mul_theta_eq_mul_logDerivation_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {M : ModAtEveryPrime X} {c : Fin M.h → ℂ_[p]} {g : T.KK}
    (hw : (fun v => form c (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V) (hg : T.IsFormOfHomomorphism M.V (fun v => form c (M.ab v)) g)
    {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC} {q : G.De → X.F} (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q)
    {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    {D : Fin n → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (hx : io T.x ∈ L) (k : Fin n) :
    G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) * G.θ k = io g * D k (io T.x) := by
  have := (h.h.gal X A T.toPre0AtEveryPrime M.V M.ex.1).1
  obtain ⟨-, -, act, c', up, U, hP, -⟩ := M.ex
  have h1 := ((((h.h.om X A T M.V M.ex.1).1 _ hw).2 _ hg).1 _ c M.ab hP.2.2.1
    (fun _ _ => rfl) n G io q L x0 F hL D hq.1 hq.2.1 hx hD hq.2.2.2).2 k
  simpa using h1

theorem exists_form_coordinate_eq_mul_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC}
    {q : G.De → X.F} (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) :
    ∃ d : Fin n → G.CC, d ≠ 0 ∧ ∀ (c : Fin M.h → ℂ_[p]) (g : T.KK),
      (fun v => form c (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V → T.IsFormOfHomomorphism M.V (fun v => form c (M.ab v)) g → ∀ k,
        G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) = io g * d k := by
  classical
  obtain ⟨L, x0, F, hL, D, h1, hD, -, h2⟩ := h.finL n G {io T.x} fun s hs => by
    rw [Finset.mem_singleton.mp hs]; exact hq.2.2.1
  have hx := h1 (io T.x) (by simp)
  obtain ⟨k0, hk0⟩ := h2 _ hx hq.2.1
  refine ⟨fun k => D k (io T.x) / G.θ k, fun h0 => hk0 ?_, fun c g hw hg k => ?_⟩
  · have h3 := congrFun h0 k0
    simp only [Pi.zero_apply, div_eq_zero_iff] at h3
    exact h3.resolve_right (gaussField_theta_ne_zero G k0)
  · rw [mul_div_assoc', eq_div_iff (gaussField_theta_ne_zero G k)]
    exact form_mul_theta_eq_mul_logDerivation_atEveryPrime h T hw hg G hq hL hD hx k

end

end AbsoluteGrothendieck.W82.Ff
