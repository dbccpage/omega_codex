import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.FrameDefs
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.GenericInjectivity

noncomputable section

open Classical

namespace PadicSections.G.GenericPointUnderFrobenius

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.ValuationLtOneComap

theorem gp_of_gp_und (hMp0 : FunctionFieldMapProperties) (hTwP : TwP) (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (C C₁ : Cv k Ω) (hC : C.IsCurveModel) (hC₁ : C₁.IsCurveModel) (i : ℕ)
    (j : C.F →ₐ[Ω] C₁.F) (hj : IsFrobeniusTwistMap k p i C C₁ j) (P₁ : C₁.CurvePlace₂) (h : C.IsGenericPointOver (k0 k k Ω) (und j P₁)) :
    C₁.IsGenericPointOver (k0 k k Ω) P₁ := by
  obtain ⟨-, hund, -⟩ := hMp0 p k k Ω hp hU C C₁ hC hC₁ j hj.1
  obtain ⟨-, -, -, hFLq⟩ := hTwP p k Ω hp hU C C₁ hC hC₁ i j hj
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hU.1
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have : CharP C₁.F p := charP_of_injective_algebraMap (algebraMap k C₁.F).injective p
  intro f hf hfc ⟨hfP, a, ha, hv⟩
  obtain ⟨h', hh', hjh⟩ := (hFLq (f ^ p ^ i)).1 ⟨f, hf, rfl⟩
  refine h h' hh' ?_ ⟨?_, a ^ p ^ i, pow_mem ha _, ?_⟩
  · rintro ⟨b, hb, hbh⟩
    apply hfc
    obtain ⟨c, rfl⟩ := (AlgHom.mem_fieldRange).1 hb
    set c' := (iterateFrobeniusEquiv k p i).symm c
    refine ⟨algebraMap k Ω c', (AlgHom.mem_fieldRange).2 ⟨c', rfl⟩, ?_⟩
    have h0 : (f - algebraMap Ω C₁.F (algebraMap k Ω c')) ^ p ^ i = 0 := by
      rw [sub_pow_char_pow, hjh, ← hbh, AlgHom.commutes, ← map_pow, ← map_pow]
      have hc : c' ^ p ^ i = c := by
        rw [← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]
      rw [hc]
      exact sub_eq_zero.2 rfl
    exact (sub_eq_zero.1 ((pow_eq_zero_iff (pow_ne_zero i hp.ne_zero)).1 h0)).symm
  · have h3 : j h' ∈ P₁.1 := by rw [← hjh]; exact pow_mem hfP _
    show h' ∈ (und j P₁).1
    rw [hund P₁]; exact h3
  · rw [hund P₁, valuation_comap_lt_one_iff₁₁]
    simp only [AlgHom.coe_toRingHom, map_sub, AlgHom.commutes, map_pow]
    rw [← hjh, ← sub_pow_char_pow, map_pow]
    exact pow_lt_one₀ zero_le hv (pow_ne_zero _ hp.ne_zero)

theorem i1Q2_of_twP_mp0 (hTwP : TwP) (hMp0 : FunctionFieldMapProperties) : PadicSections.G.FrobeniusExponentFrame.PowerFrameMapProperty := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ i j hj T π π₂ e hI hrel
  obtain ⟨-, hbij, -⟩ := hTwP p k Ω hp hU C C₁ hC hC₁ i j hj
  intro n hn
  have hn' : n * ((p ^ e : ℕ) : ℤ) ≠ 0 := mul_ne_zero hn (by exact_mod_cast pow_ne_zero _ hp.ne_zero)
  obtain ⟨h1, h2⟩ := hI (n * ((p ^ e : ℕ) : ℤ)) hn'
  have hs : ∀ W, (n * ((p ^ e : ℕ) : ℤ)) • π W = n • π₂ (und j W) := fun W => by
    rw [hrel, mul_smul, natCast_zsmul]
  refine ⟨fun P V hP hPV => ?_, fun t ht => ?_⟩
  · obtain ⟨P₁, rfl⟩ := hbij.2 P
    obtain ⟨V₁, rfl⟩ := hbij.2 V
    have := h1 P₁ V₁ (gp_of_gp_und hMp0 hTwP p k Ω hp hU C C₁ hC hC₁ i j hj P₁ hP)
      (by rw [hs, hs]; exact hPV)
    rw [this]
  · apply h2 t
    intro W
    obtain ⟨V', hV'⟩ := ht (und j W)
    obtain ⟨W', rfl⟩ := hbij.2 V'
    exact ⟨W', by rw [hs, hs]; exact hV'⟩

end PadicSections.G.GenericPointUnderFrobenius
