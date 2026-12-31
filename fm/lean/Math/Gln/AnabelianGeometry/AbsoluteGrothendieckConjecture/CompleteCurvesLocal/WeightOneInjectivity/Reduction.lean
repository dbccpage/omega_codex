import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.InjectivityStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Reduction.Lemmas

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.WeightOneInjectivity
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb chi form)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem semidirectProduct_conj_inl {N G : Type} [Group N] [Group G] {φ : G →* MulAut N} (e : N ⋊[φ] G) (v : N) :
    e * SemidirectProduct.inl v * e⁻¹ = SemidirectProduct.inl (e.left * φ e.right v * e.left⁻¹) := by
  ext
  · simp
  · simp

theorem additiveOn_conj {F : Type} [Group F] {V : Subgroup F} {w : F → ℂ_[p]}
    (h : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') {l v : F} (hl : l ∈ V) (hv : v ∈ V) :
    w (l * v * l⁻¹) = w v := by
  have h1 := h (l * v * l⁻¹) (V.mul_mem (V.mul_mem hl hv) (V.inv_mem hl)) l hl
  have h2 := h l hl v hv
  rw [inv_mul_cancel_right] at h1
  linear_combination h2 - h1

theorem logFormPullbackAt_comp_pr {K K' Γ Γ' : Type} [Field K] [Field K'] [Algebra (Qb p) K] [Algebra (Qb p) K'] (j : K →+* K')
    (hj : ∀ s : Qb p, j (algebraMap (Qb p) K s) = algebraMap (Qb p) K' s) {x : K} {a : Γ → K → K}
    {a' : Γ' → K' → K'} {Q : Set Γ} {Q' : Set Γ'} (pr : Γ' → Γ) (hQ : ∀ d, pr d ∈ Q)
    (ha : ∀ d z, j (a (pr d) z) = a' d (j z)) {h : ℕ} {c : Fin h → ℂ_[p]} {P : Γ → Fin h → ℤ_[p]}
    (H : LogFormPullbackAt p x a Q c P ![1] ![0]) : LogFormPullbackAt p (j x) a' Q' c (fun d => P (pr d)) ![1] ![0] := by
  intro n G io q L x0 F hL D h1 h2 h3 h4 h5
  obtain ⟨T, hT, h5⟩ := h5
  obtain ⟨g1, g2⟩ := H n G (io.comp j) (fun σ => pr (q σ)) L x0 F hL D
    (fun s => by rw [RingHom.comp_apply, hj, h1]) h2 h3 h4
    ⟨T, hT, fun σ hσ => ⟨hQ _, fun z => by
      rw [RingHom.comp_apply, RingHom.comp_apply, ha, (h5 σ hσ).2]⟩⟩
  refine ⟨g1, fun k => ?_⟩
  rw [g2 k]
  simp

theorem differentialInjective_of_closure (hG : GaloisTheoryStatement p) (hN : SmoothCurveNoNode.SmoothCurveGroupNoNode p) (hI : W83.DifferentialInjective p) (hP : PuncturedCurveFullTower p) :
    DifferentialInjective p := by
  intro X A T V hV w hw hO v hv
  have := (hG X A T.toPre0 V hV).1
  obtain ⟨Y, B, T', pr, j, c0, hF, hc, hn, -, hC, hpc, hr, -, ha, -, he⟩ := hP X A T V 3 hV
  have hm : ∀ d, pr d ∈ T.D ⊓ V := fun d => hr ▸ ⟨d, rfl⟩
  have hns : NoStableNoncuspidalClass p Y.ρ Y.x := AbsoluteGrothendieck.CrossedProductTowers.TowerReduction₂.noStableNoncuspidalClass_of_ext Y.hyp ⟨B.G1_open, B.cont, B.mem, B.res, B.marked⟩
    (hN X.hyp.1.1 B.G1 Y.F B.ρ1 Y.g Y.n Y.x B.G1_open (by omega) (by omega) hC)
  obtain ⟨hw1, hw2, U, hU, hw3⟩ := hw
  have hw' : (fun d => w (pr d)) ∈ AbsoluteGrothendieck.CrossedProductTowers.WeightOneHomomorphisms B ⊤ := by
    refine ⟨hw1.comp hpc.continuousOn fun d _ => (hm d).2, fun d _ d' _ => ?_, U, hU, fun u hu d _ =>
      ⟨Subgroup.mem_top _, ?_⟩⟩
    · show w (pr (d * d')) = w (pr d) + w (pr d')
      rw [map_mul, hw2 _ (hm d).2 _ (hm d').2]
    · obtain ⟨e, e1, e2, -, e3⟩ := he ⟨SemidirectProduct.inr u, by rw [hF.1]; exact Subgroup.mem_top _⟩
      have e4 := e3 d
      rw [semidirectProduct_conj_inl] at e4
      have e5 := SemidirectProduct.inl_injective e4
      simp only [SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, inv_one, mul_one] at e5 e2
      obtain ⟨k1, k2⟩ := hw3 (e : ArithSemidirectProduct A).right (e2 ▸ hu) (pr d) (hm d).2
      show w (pr (B.ρ1 u d)) = chi p u * (u : padicAbsGaloisGroup p) • w (pr d)
      rw [e5, additiveOn_conj hw2 e1 k1, k2, e2]
  have hO' : T'.IsFormOfHomomorphism ⊤ (fun d => w (pr d)) 0 := by
    obtain ⟨h, c, P, o1, o2, o3⟩ := hO
    refine ⟨h, c, fun d => P (pr d), fun i => ⟨(o1 i).1.comp hpc.continuousOn fun d _ => (hm d).2,
      fun d _ d' _ => ?_⟩, fun d _ => o2 _ (hm d).2, ?_⟩
    · show P (pr (d * d')) i = P (pr d) i + P (pr d') i
      rw [map_mul]
      exact (o1 i).2 _ (hm d).2 _ (hm d').2
    · have hx : (j : T.KK →+* T'.KK) T.x = T'.x := j.commutes _
      rw [← hx]
      refine logFormPullbackAt_comp_pr (j : T.KK →+* T'.KK) (fun s => ?_) pr hm ha o3
      rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK,
        IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T'.KK]
      exact j.commutes _
  rw [← hr] at hv
  obtain ⟨d, rfl⟩ := hv
  exact hI Y B c0 T' hc (by omega) hns hF _ hw' hO' d

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.WeightOneInjectivity
