import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.MultiplicityOneClass

namespace AbsoluteGrothendieck.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {A : Arith X}

theorem gaussField_theta_ne_zero {n : ℕ} (G : GaussField₂ p n) (k : Fin n) : G.θ k ≠ 0 := fun h0 => by
  have h1 := norm_theta_eq_one₂ G k
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

theorem gaussField_theta_mem_FF {n : ℕ} (G : GaussField₂ p n) (j : Fin n) : G.θ j ∈ G.FF := by
  change G.θ j ∈ (G.FF : Set G.CC)
  rw [G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))

theorem form_mul_theta_eq_mul_logDerivation (h : In p) (T : Pre A) {M : Mod X} {c : Fin M.h → ℂ_[p]} {g : T.KK}
    (hw : (fun v => form c (M.ab v)) ∈ WeightOneHomomorphisms A M.V) (hg : T.IsFormOfHomomorphism M.V (fun v => form c (M.ab v)) g)
    {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC} {q : G.De → X.F} (hq : IsPt T.toPre0 M.V G io q)
    {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    {D : Fin n → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (hx : io T.x ∈ L) (k : Fin n) :
    G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) * G.θ k = io g * D k (io T.x) := by
  have := (h.h.gal X A T.toPre0 M.V M.ex.1).1
  obtain ⟨-, -, act, c', up, U, hP, -⟩ := M.ex
  have h1 := ((((h.h.om X A T M.V M.ex.1).1 _ hw).2 _ hg).1 _ c M.ab hP.2.2.1
    (fun _ _ => rfl) n G io q L x0 F hL D hq.1 hq.2.1 hx hD hq.2.2.2).2 k
  simpa using h1

theorem exists_form_coordinate_eq_mul (h : In p) (T : Pre A) (M : Mod X) {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC}
    {q : G.De → X.F} (hq : IsPt T.toPre0 M.V G io q) :
    ∃ d : Fin n → G.CC, d ≠ 0 ∧ ∀ (c : Fin M.h → ℂ_[p]) (g : T.KK),
      (fun v => form c (M.ab v)) ∈ WeightOneHomomorphisms A M.V → T.IsFormOfHomomorphism M.V (fun v => form c (M.ab v)) g → ∀ k,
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
    exact form_mul_theta_eq_mul_logDerivation h T hw hg G hq hL hD hx k

theorem logDerivation_map_zero {n : ℕ} (G : GaussField₂ p n) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin n → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (k : Fin n) :
    D k 0 = 0 := by
  have h1 := (hD k).2.1 0 (zero_mem L) 0 (zero_mem L)
  rw [add_zero] at h1
  linear_combination -h1

theorem logDerivation_sum_mul {n : ℕ} (G : GaussField₂ p n) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin n → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (k : Fin n)
    {ι : Type} (s : Finset ι) (a b : ι → G.CC) (ha : ∀ i, a i ∈ L) (hb : ∀ i, b i ∈ L) :
    D k (∑ i ∈ s, a i * b i) = ∑ i ∈ s, (a i * D k (b i) + b i * D k (a i)) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact logDerivation_map_zero G hL hD k
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (hD k).2.1 _ (mul_mem (ha i) (hb i)) _ (sum_mem fun j _ => mul_mem (ha j) (hb j)),
      (hD k).2.2.1 _ (ha i) _ (hb i), ih]

end
end AbsoluteGrothendieck.W82.Ff
