import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.CommonFixingAutomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.OrbitLiftsPairingKernel

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_cocycle_pair_ab_sub_eq_zero_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) (hF : T.Full) {M' : ModAtEveryPrime X} (z : PtAtEveryPrime M') {B : Finset T.KK}
    {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) {io io' : T.KK →+* z.G.CC} {x x' : z.G.CC}
    {q q' : z.G.De → X.F} (hx : IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q) (hx' : IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io' x' q')
    {m : X.F} (hio : ∀ a, io' a = io (T.a m a)) {v0 : X.F} (hv0 : v0 ∈ M'.V)
    (hxx : x' = x + z.β (M'.ab v0)) (τ : RingAut z.G.CC) (w : padicInertiaSubgroup p) (hw : w ∈ U)
    (hov : z.G.IsIsometricAutomorphismOver τ (w : padicAbsGaloisGroup p)) (hfix : ∀ b ∈ B, τ (io b) = io b ∧ τ (io' b) = io' b) :
    ∃ c0 ∈ M'.V, ∃ c1 ∈ M'.V, c1 * m = X.ρ ⟨w, hU.2.1 hw⟩ m * c0 ∧
      M'.ab c1 + M'.ab (X.ρ ⟨w, hU.2.1 hw⟩ v0) - (M'.ab c0 + M'.ab v0) = 0 := by
  obtain ⟨e, e1, e2, e3, e4⟩ := hx.2.2.2 τ w hw hov fun b hb => (hfix b hb).1
  obtain ⟨e', e1', -, e3', e4'⟩ := hx'.2.2.2 τ w hw hov fun b hb => (hfix b hb).2
  have hrel : ∀ a, T.act e (T.a m a) = T.a m (T.act e' a) := fun a => io.injective (by
    rw [← e3, ← hio, e3', hio])
  have hl := left_eq_inv_mul_left_mul_atEveryPrime T hF m e e' hrel
  have hρ : A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right = X.ρ ⟨w, hU.2.1 hw⟩ := A.res ⟨w, hU.2.1 hw⟩ _ e2
  rw [hρ] at hl
  refine ⟨((e' : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹, M'.V.inv_mem e1', ((e : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹, M'.V.inv_mem e1, ?_, ?_⟩
  · rw [hl]; group
  · apply eq_zero_of_beta_eq_zero_atEveryPrime h z
    have t1 := chi_mul_map_beta_ab_atEveryPrime z hU τ w hw hov hv0
    have t2 : τ x' = τ x + τ (z.β (M'.ab v0)) := by rw [hxx, map_add]
    rw [ab_inv₂_atEveryPrime M' e1, ab_inv₂_atEveryPrime M' e1', sub_eq_add_neg]
    simp only [beta_add₂_atEveryPrime, beta_neg₂_atEveryPrime]
    linear_combination -e4 + e4' - t1 - z.G.io (chi p (w : padicAbsGaloisGroup p)) * t2 + hxx

end

end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
