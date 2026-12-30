import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.OrbitLiftsPairingKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.AdditiveFunctionForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.TwistedDifferences
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.RatioStabiliserSubgroup

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem eq_zero_of_beta_eq_zero_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {a : M.B} (ha : z.β a = 0) : a = 0 := by
  obtain ⟨c, hc, h4⟩ := (h.cl X M z).2.1
  have h5 := h4 a
  rw [ha, norm_zero] at h5
  by_contra h7
  exact absurd h5 (not_le.mpr (mul_pos hc (norm_pos_iff.mpr h7)))

theorem eta_eq_of_eqv_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {x x' : z.G.CC} (hE : Eqv z.β x x') :
    z.eta x' = z.eta x :=
  (((h.cl X M z).2.2.2.2.2.2.1 x).2.2.2.1 x' hE).2

theorem chi_mul_map_beta_ab_atEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) (σ : RingAut z.G.CC)
    (w : padicInertiaSubgroup p) (hw : w ∈ U) (hσ : z.G.IsIsometricAutomorphismOver σ (w : padicAbsGaloisGroup p)) {v : X.F} (hv : v ∈ M.V) :
    z.G.io (chi p (w : padicAbsGaloisGroup p)) * σ (z.β (M.ab v)) = z.β (M.ab (X.ρ ⟨w, hU.2.1 hw⟩ v)) := by
  simp only [PtAtEveryPrime.β, map_sum, Finset.mul_sum, map_mul, hσ.2.2, hσ.2.1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hU.2.2.2 ⟨w, hU.2.1 hw⟩ hw v hv j, map_mul]
  ring

theorem left_eq_inv_mul_left_mul_atEveryPrime (T : PreAtEveryPrime A) (hF : T.Full) (m : X.F) (e e' : T.E)
    (h : ∀ a, T.act e (T.a m a) = T.a m (T.act e' a)) :
    (e' : ArithSemidirectProduct₂AtEveryPrime A).left = m⁻¹ * (e : ArithSemidirectProduct₂AtEveryPrime A).left * A.ρ1 (e : ArithSemidirectProduct₂AtEveryPrime A).right m := by
  have hm := mem_D_of_full₂_atEveryPrime T hF m
  have hE : e * (⟨SemidirectProduct.inl m, hm⟩ : T.E) = ⟨SemidirectProduct.inl m, hm⟩ * e' := by
    apply T.faith
    refine RingEquiv.ext fun a => ?_
    rw [map_mul, map_mul]
    show T.act e (T.act ⟨_, hm⟩ a) = T.act ⟨_, hm⟩ (T.act e' a)
    rw [← geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime hm, ← geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime hm]
    exact h a
  have h2 : (e' : ArithSemidirectProduct₂AtEveryPrime A) = (SemidirectProduct.inl m)⁻¹ * ((e : ArithSemidirectProduct₂AtEveryPrime A) * SemidirectProduct.inl m) := by
    have h3 := congrArg Subtype.val hE
    simp only [Subgroup.coe_mul] at h3
    rw [h3, inv_mul_cancel_left]
  rw [h2]
  simp [SemidirectProduct.mul_left, mul_assoc]

theorem conj_mem_modPowerKernel_atEveryPrime {M : ModAtEveryPrime X} {k : ℕ} {W : Subgroup X.F} (hW : M.IsModPowerKernel k W) {m d : X.F} (hm : m ∈ M.V)
    (hd : d ∈ W) : m⁻¹ * d * m ∈ W := by
  obtain ⟨hd1, hd2⟩ := (hW d).1 hd
  have hmi := M.V.inv_mem hm
  refine (hW _).2 ⟨M.V.mul_mem (M.V.mul_mem hmi hd1) hm, fun i => ?_⟩
  rw [CU.ab_mul₃_atEveryPrime M (M.V.mul_mem hmi hd1) hm, CU.ab_mul₃_atEveryPrime M hmi hd1, ab_inv₂_atEveryPrime M hm,
    show -M.ab m + M.ab d + M.ab m = M.ab d by abel]
  exact hd2 i

theorem action_mem_fixedField_modPowerKernel_atEveryPrime (T : PreAtEveryPrime A) (hF : T.Full) {M : ModAtEveryPrime X} {k : ℕ} {W : Subgroup X.F} (hW : M.IsModPowerKernel k W)
    {m : X.F} (hm : m ∈ M.V) {b : T.KK} (hb : b ∈ T.M W) : T.a m b ∈ T.M W := by
  intro d hd
  have h1 := hb (m⁻¹ * d * m) ⟨mem_D_of_full₂_atEveryPrime T hF _, conj_mem_modPowerKernel_atEveryPrime hW hm hd.2⟩
  rw [action_mul_of_full_atEveryPrime T hF, action_mul_of_full_atEveryPrime T hF] at h1
  have h2 := congrArg (T.a m) h1
  rw [← action_mul_of_full_atEveryPrime T hF m m⁻¹, mul_inv_cancel, action_one_of_full_atEveryPrime T hF] at h2
  exact h2

end

end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
