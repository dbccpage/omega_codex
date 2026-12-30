import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.InvolutionStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ConstantFixed

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem c_fix {p h : ℕ} {C : Cv k Ω} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hπ : Mor k C T π) (hI : I1 k C T π) {N : ℕ} (hN : N ≠ 0) {c : ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hc : ∀ V, ∃ V', N • (π V + π V') = c) (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ a ∈ k0 k k Ω, σ a = a)
    (y : T.M) (hy : ZarhinThetaJacobians.cl T y = c) : ZarhinThetaJacobians.cl T (σ • y) = c := by
  obtain ⟨-, hI2⟩ := hI (N : ℤ) (by exact_mod_cast hN)
  have key : ∀ Y : C.CurvePlace₂, ∃ X : C.CurvePlace₂, (N : ℤ) • π X = (N : ℤ) • π Y + (ZarhinThetaJacobians.cl T (σ • y) - c) := by
    intro Y
    obtain ⟨W, hW⟩ := hc Y
    set V := B.HPlace.push (C.lift σ).inv W with hVdef
    have hVW : C.gp σ V = W := B.HPlace.push_inv (C.lift σ) W
    obtain ⟨V', hV'⟩ := hc V
    obtain ⟨yV, hyV⟩ := QuotientAddGroup.mk_surjective (π V)
    obtain ⟨yV', hyV'⟩ := QuotientAddGroup.mk_surjective (π V')
    have m1 := (hπ V yV hyV.symm).2.1 σ hσ
    have m2 := (hπ V' yV' hyV'.symm).2.1 σ hσ
    rw [hVW] at m1
    have hsum : ZarhinThetaJacobians.cl T (N • (yV + yV')) = ZarhinThetaJacobians.cl T y := by
      rw [hy, ← hV']
      change QuotientAddGroup.mk (N • (yV + yV')) = _
      rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_add]
      change N • (QuotientAddGroup.mk yV + QuotientAddGroup.mk yV') = _
      rw [hyV, hyV']
    have hsum' : ZarhinThetaJacobians.cl T (σ • (N • (yV + yV'))) = ZarhinThetaJacobians.cl T (σ • y) := by
      have hd := (QuotientAddGroup.eq_iff_sub_mem).1 hsum
      apply (QuotientAddGroup.eq_iff_sub_mem).2
      rw [← smul_sub]
      exact (hT.o4 σ).1 _ hd
    have hsm : σ • (N • (yV + yV')) = N • (σ • yV + σ • yV') := by
      rw [← smul_add]
      exact map_nsmul (DistribSMul.toAddMonoidHom T.M σ) N (yV + yV')
    rw [hsm] at hsum'
    refine ⟨C.gp σ V', ?_⟩
    rw [natCast_zsmul, natCast_zsmul, m2]
    have e1 : N • (ZarhinThetaJacobians.cl T (σ • yV) + ZarhinThetaJacobians.cl T (σ • yV')) = ZarhinThetaJacobians.cl T (σ • y) := by
      rw [← hsum']
      change _ = QuotientAddGroup.mk (N • (σ • yV + σ • yV'))
      rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_add]
    rw [m1] at hW
    have e2 : N • π Y = c - N • ZarhinThetaJacobians.cl T (σ • yV) := by
      rw [← hW, smul_add]; abel
    rw [e2, ← e1, smul_add]
    abel
  have ht := hI2 _ key
  exact sub_eq_zero.1 ht

end ConstantFixed

end PadicSections.G.Mv
