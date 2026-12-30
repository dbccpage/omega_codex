import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.SmallValues
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.LegendreChord
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ReductionOfConstants
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem red_coe (M : GaussModel b F) (i : Fin M.n) (z : M.V i) : M.red i z = M.R i z := by
  unfold GaussModel.red; rw [dif_pos z.2]
theorem const_mem (M : GaussModel b F) (i : Fin M.n) (c : b.O) : algebraMap Ω F c ∈ M.V i :=
  (((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 c).2 c.2
theorem red_const (M : GaussModel b F) (i : Fin M.n) (c : b.O) :
    M.R i ⟨algebraMap Ω F c, const_mem M i c⟩ = algebraMap κ (M.Fb i) (b.r c) := (M.rd i).2.2.2 c _
theorem val_pow {K L : Type} [Field K] [Field L] [Algebra K L] {Q : HPlace K L} {f : L} {c : K} (h : ArtinSchreierPicard.Val Q f c) (n : ℕ) :
    ArtinSchreierPicard.Val Q (f ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using APEv.val_const Q (1 : K)
  | succ n ih => rw [pow_succ, pow_succ]; exact APEv.val_mul ih h
theorem val_one {K L : Type} [Field K] [Field L] [Algebra K L] (Q : HPlace K L) : ArtinSchreierPicard.Val Q (1 : L) 1 := by
  simpa using APEv.val_const Q (1 : K)
theorem j_ne (c : b.O) (h : IsLegendreParameter (b.r c)) : b.j c ≠ 0 ∧ b.j c ≠ 1 := by
  refine ⟨fun e => h.2.1 ?_, fun e => h.2.2 ?_⟩
  · have : c = 0 := Subtype.ext (b.j.injective (by rw [e]; simp))
    rw [this, map_zero]
  · have : c = 1 := Subtype.ext (b.j.injective (by rw [e]; simp))
    rw [this, map_one]
theorem j_le (c : b.O) : ‖b.j c‖ ≤ 1 := (b.ok.2.2.1 c.1).1 c.2
end ReductionOfConstants
theorem approxAdditionReduction_of_discValues (hev : DiscValuesOffFinite) (hsm : ReductionZeroUniformlySmall) : APh := by
  intro l _ Ω κ F _ _ _ _ b M c i u x y hOk hL
  obtain ⟨hx, hy, hco⟩ := hL
  let X : M.V i := ⟨x, hx⟩
  let Y : M.V i := ⟨y, hy⟩
  let A : M.V i := ⟨algebraMap Ω F c, ReductionOfConstants.const_mem M i c⟩
  let g : M.V i := Y ^ 2 - (X ^ 3 - (1 + A) * X ^ 2 + A * X)
  have hg : M.red i g = 0 := by
    rw [ReductionOfConstants.red_coe]
    simp only [g, map_sub, map_add, map_pow, map_mul, map_one]
    rw [show M.R i A = _ from ReductionOfConstants.red_const M i c, ← ReductionOfConstants.red_coe M i X, ← ReductionOfConstants.red_coe M i Y]
    obtain ⟨hn, -⟩ := hco
    linear_combination (APCl.eq_iff _ _ _).1 hn.1
  obtain ⟨δg, hδg, hsmg⟩ := hsm l Ω κ F b M i g g.2 hg
  refine ⟨Real.sqrt (max δg 0), (Real.sqrt_lt' one_pos).2 (by simpa using max_lt hδg one_pos), fun δ hδ => ?_⟩
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans hδ
  filter_upwards [hev l Ω κ F b M i x hx, hev l Ω κ F b M i y hy, hsmg] with W h1 h2 h3 Q hQ
  obtain ⟨cx, vx, -⟩ := h1 Q hQ
  obtain ⟨cy, vy, -⟩ := h2 Q hQ
  obtain ⟨cg, vg, ng⟩ := h3 Q hQ
  have vg' : ArtinSchreierPicard.Val Q (g : F) ((cy : Ω) ^ 2 - ((cx : Ω) ^ 3 - (1 + (c : Ω)) * (cx : Ω) ^ 2 + (c : Ω) * cx)) := by
    have vc := APEv.val_const Q (c : Ω)
    exact APEv.val_sub (ReductionOfConstants.val_pow vy 2) (APEv.val_add (APEv.val_sub (ReductionOfConstants.val_pow vx 3)
      (APEv.val_mul (APEv.val_add (ReductionOfConstants.val_one Q) vc) (ReductionOfConstants.val_pow vx 2))) (APEv.val_mul vc vx))
  have hcg := APEv.val_unique vg vg'
  obtain ⟨ha0, ha1⟩ := ReductionOfConstants.j_ne c hOk
  have hb : ‖(b.j cy) ^ 2 - APCl.f (b.j c) (b.j cx)‖ ≤ δ ^ 2 := by
    have e : (b.j cy) ^ 2 - APCl.f (b.j c) (b.j cx) = b.j cg := by
      rw [hcg]; simp only [APCl.f, map_sub, map_add, map_pow, map_mul, map_one]
    rw [e]
    refine ng.trans ((le_max_left δg 0).trans ?_)
    rw [← Real.sq_sqrt (le_max_right δg 0)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hδ 2
  obtain ⟨P, y', hco', hn'⟩ := APCl.hensel_pt (K := ℂ_[l]) two_ne_zero ha0 ha1 (b.j cx) (b.j cy) hδ0 hb
  exact ⟨P, cx, cy, _, y', vx, vy, hco', by rw [sub_self, norm_zero]; exact hδ0, hn'⟩
end PadicSections.G.LocalCurveModels
