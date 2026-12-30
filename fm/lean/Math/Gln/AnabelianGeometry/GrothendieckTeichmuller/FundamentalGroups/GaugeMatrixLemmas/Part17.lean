import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrixLemmas.Part15
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.UpperBound
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Hexagon

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem t3_aff (g h : M2) (t r : Fin 2 → ProfiniteIntegerRing₂) : aff g t * aff h r = aff (g * h) (t ᵥ* h + r) := by
  simp only [aff, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.one_mul]
  rfl

theorem gaugeMatrix_sixth_lemma (l : BaseFacts) (hRD : UniformizationMainFact) (hD1 : D1) (hD2 : D2) (hT1 : T1) (hK4 : K4) : T3 := by
  intro m B f K _ z T hz hn hT
  obtain ⟨iT, eD⟩ := (hRD f.toEl K z hz hn).2 T hT
  obtain ⟨TD, oT, -⟩ := (hD2 f.toEl K z hz fun i => norm_zz_lt_one_of_norm_le_half (hn i)).2 T hT
  have dn : ∀ y ∈ f.AuxiliaryModuliSubset z, y ∈ ProfiniteFundamentalGroup (f.Wm K z) ∧ ∀ c, tr B c c T = lp T m →
      tr B (y * c) (y * c) T = lp T m := fun y hy => by
    rw [eD] at hy
    exact ⟨hy.1, fun c h => by rw [tr_mul, h, (ProfiniteBraidAction.comm_lp hy.2 m).mul_inv_cancel]⟩
  obtain ⟨_, _, p, -, -, -, st, -⟩ := closure_nonempty_iff.1 ⟨T, TD⟩
  obtain ⟨-, d2, d3, -⟩ := hD1 f.toEl K z (by have := st 0; rwa [p.source] at this)
  obtain ⟨d, hd, e⟩ := f.sys.tw _ _ _ T iT
  obtain ⟨c0, h0, o0⟩ := ((l.pu m B f.sys _ _ .inl _ _ (f.Wm K z) (f.Wm K z)).1 d⁻¹
    (mem_Pi.1 (inv_mem hd))).exists
  obtain ⟨y, hy, ey⟩ := (Set.ext_iff.1 d3 _).2
    (mul_mem (f.h4 K z hz ▸ f.hc) (inv_mem (mem_Pi.2 h0)))
  have h1 := mul_mem (dn y hy).1 (inv_mem hd)
  have e1 := (dn y hy).2 d⁻¹ (by rw [tr, e]; group)
  have o1 : GaugeLiesOver B .inl (f.Wm K z) (y * d⁻¹) f.c4 := fun g hg => by
    rw [tr_mul, map_mul, map_mul, map_inv, o0 g hg, ey, ← tr_mul, inv_mul_cancel_right]
  generalize y * d⁻¹ = c at h1 e1 o1
  choose s t h using fun i => hT1 m B f K z i hz c h1 o1
  obtain ⟨w, hw, w1, w2⟩ := d2 1 s fun i j => by simp
  have wp := (dn w hw).1
  refine ⟨w * c, ⟨hz, mul_mem wp h1, fun g hg => ?_, fun i g hg => ?_⟩, (dn w hw).2 c e1⟩
  · rw [tr_mul, map_mul, map_mul, map_inv, o1 g hg, w1 rfl]; group
  · have mu := (f.omega_compatibility K z i).2
    have Tp := (dn T TD).1
    have a1 : aff 1 0 = 1 := fromBlocks_one
    have := h i T Tp
    rw [e1, (hK4 f.toEl K z i T Tp).2.2.2 (by rw [mu _ Tp _ Tp, oT, ← a1]; simp [oo, t3_aff]),
      oT] at this
    have t0 : t i = 0 := funext fun k => funext fun q => by
      simp only [oo, t3_aff] at this
      have := congrFun (congrFun (congrFun this (.inr ())) (.inl k)) q
      simp [aff, Matrix.vecMul_neg, neg_eq_iff_add_eq_zero] at this
      simpa using this
    have w3 : f.om z i w = oo (s i) (t i) := by rw [w2, t0]; simp [oo]
    have o1 : f.om z i 1 = 1 := by simpa [cls_refl, El.w] using om_w_cls_loop_eq_one f.toEl z i (.refl _)
    have m1 := tr_mem f.sys h1 hg
    rw [tr_mul, mu _ (mul_mem wp m1) _ (inv_mem wp), mu _ wp _ m1, ← mul_assoc, ← mul_assoc, w3,
      h i g hg, ← w3, mul_assoc, mul_assoc, ← mu _ wp _ (inv_mem wp), mul_inv_cancel, o1, mul_one]

end PadicSections.GrothendieckTeichmullerTheory.R
