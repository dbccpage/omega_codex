import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.AutomorphyFactorRational
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.EigenlineProjector

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.ThetaTransformationLaws PadicSections.G.ThetaTranslationOperators PadicSections.G.WeilPairingOrthogonality PadicSections.G.ThetaMultiplierRationality PadicSections.G.ThetaTranslationProjector

theorem s3_of (hDs : ThetaFunctionThirdStatement) (hS2 : S2) (hS0c : S0c) (hS0d : S0d) (hDv : Dv) : S3 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L hL m A hm hpm hA b hb hbk
  have : IsAlgClosed L := hL.1
  have hE : E2 T m := hS2 p K k Ω hp hU h T hT m hpm
  obtain ⟨hdiv, hfin, -⟩ := hDv p K k Ω hp hU h T hT m hpm
  let _ : Fintype (T.TorsionQuotient m) := Fintype.ofFinite _
  have hm2 : 2 ≤ m ^ 2 := by nlinarith
  have hmA : T.IsFixedOverSubfield L (m • A) := isRationalPoint_nsmul hA m
  have hfx0 : T.IsFixedOverSubfield L (0 : T.M) := fun σ _ => smul_zero σ
  obtain ⟨hz, hadd, hsmul⟩ := hS0d p K k Ω hp hU h T hT L hL (m ^ 2) (m • A) hm2 hmA
  obtain ⟨hc1, hcm⟩ := hS0c p K k Ω hp hU h T hT L hL
  have hbL : ∀ x, T.IsFixedOverSubfield L (b x) := fun x => isRationalPoint_mono (k0_le hU L hL) (hbk x)
  have hbm : ∀ x, m • b x ∈ T.Λ := fun x => lift_mem hb x
  have hN : (Fintype.card (T.TorsionQuotient m) : Ω) ≠ 0 := by
    have : CharP K p := hU.1
    have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
    have : Fact p.Prime := ⟨hp⟩
    rw [Ne, CharP.cast_eq_zero_iff Ω p]
    intro hdvd
    obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card p hdvd
    have hmz : m • z = 0 := by
      induction z using QuotientAddGroup.induction_on with
      | H B =>
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf]
        exact B.2
    exact hpm (hz ▸ addOrderOf_dvd_of_nsmul_eq_zero hmz)
  have hgS : ∀ c : T.M, T.IsFixedOverSubfield L c → m • c ∈ T.Λ → g m A c ∈ T.Sec L (m ^ 2) (m • A) := by
    intro c hcL hc
    have q := hcm m (A + c) hm hpm (isRationalPoint_add hA hcL)
    have q2 := (hc1 (m ^ 2) (m • (A + c)) 0 _ hm2 (isRationalPoint_nsmul (isRationalPoint_add hA hcL) m) hfx0 q).2.1
      (-(m • c)) (T.Λ.neg_mem hc) (isRationalPoint_neg (isRationalPoint_nsmul hcL m))
    have e : m • (A + c) + -(m • c) = m • A := by rw [smul_add]; abel
    rw [e] at q2
    convert q2 using 1
    funext X
    simp only [g, chi_neg_left T hc, add_assoc]
    rw [div_eq_inv_mul]
  have hg0 : ∀ c : T.M, m • c ∈ T.Λ → ∃ X, g m A c X ≠ 0 := by
    intro c hc
    obtain ⟨X0, hX0⟩ := hT.o6c L hL
    have ht := (hT.o6d L hL X0 hX0).1
    obtain ⟨Y, hY⟩ := hdiv (X0 - (A + c))
    refine ⟨Y, ?_⟩
    have e : m • Y + A + c = X0 + (m • Y - (X0 - (A + c))) := by abel
    simp only [g, e, theta_add hT hY]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (c_ne_zero T _) (chi_ne_zero T _ _)) ht)
      (chi_ne_zero T _ _)
  have hWl : ∀ f ∈ T.Sec L (m ^ 2) (m • A), ∀ y ∈ T.Λ, W T m A y f = f := by
    intro f hf y hy
    have q := (hc1 (m ^ 2) (m • A) 0 f hm2 hmA hfx0 hf).2.2.2
    rw [W_lat m A hy f (fun X => q X y hy)]
    have hg := hgS 0 hfx0 (by simp)
    have q0 := (hc1 (m ^ 2) (m • A) 0 _ hm2 hmA hfx0 hg).2.2.2
    have h1 := W_lat m A hy (g m A 0) (fun X => q0 X y hy)
    rw [W_g hT m A (mem_torsion_of_mem_lattice₂ hy) (by simp), (hE.2.1 y 0 (mem_torsion_of_mem_lattice₂ hy) T.Λ.zero_mem).1, one_smul] at h1
    obtain ⟨X, hX⟩ := hg0 0 (by simp)
    have h2 := congrFun h1 X
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : T.cx y ^ (m ^ 2) * T.χx y (m • A) / lam T m A y = 1 := by
      have := mul_right_cancel₀ hX (h2.symm.trans (one_mul _).symm)
      exact this
    rw [h3, one_smul]
  have hWS : ∀ f ∈ T.Sec L (m ^ 2) (m • A), ∀ B : T.M, m • B ∈ T.Λ → T.IsFixedOverSubfield L B →
      W T m A B f ∈ T.Sec L (m ^ 2) (m • A) := by
    intro f hf B hB hBL
    have hB2 : (m ^ 2) • B ∈ T.Λ := by rw [sq_smul]; exact T.Λ.nsmul_mem hB m
    have q1 := (hc1 (m ^ 2) (m • A) B f hm2 hmA hBL hf).1
    have q2 := (hc1 (m ^ 2) (m • A + (m ^ 2) • B) 0 _ hm2 (isRationalPoint_add hmA (isRationalPoint_nsmul hBL _)) hfx0 q1).2.1
      (-((m ^ 2) • B)) (T.Λ.neg_mem hB2) (isRationalPoint_neg (isRationalPoint_nsmul hBL _))
    have e : m • A + (m ^ 2) • B + -((m ^ 2) • B) = m • A := by abel
    rw [e] at q2
    have hl : lam T m A B ∈ L := lam_mem hp hU hT L hL hB (isRationalPoint_nsmul hBL m) hA
    have q3 := hsmul _ (L.inv_mem hl) _ q2
    convert q3 using 1
    funext X
    simp only [W, Pi.smul_apply, smul_eq_mul, chi_neg_left T hB2]
    have := chi_ne_zero T ((m ^ 2) • B) X
    have := lam_ne_zero T m A B
    field_simp
  have hPS : ∀ f ∈ T.Sec L (m ^ 2) (m • A), ∀ x, P T m A b x f ∈ T.Sec L (m ^ 2) (m • A) := by
    intro f hf x
    unfold P
    refine Finset.sum_induction _ (· ∈ T.Sec L (m ^ 2) (m • A)) (fun f f' h1 h2 => hadd f f' h1 h2)
      hz (fun z _ => hsmul _ ?_ _ (hWS f hf _ (hbm z) (hbL z)))
    refine L.inv_mem (L.mul_mem (natCast_mem L _) ?_)
    apply mem_of_pow L (n := m) (by omega)
    rw [hE.2.2.1 _ _ (lift_mem hb z) (lift_mem hb x)]
    exact L.one_mem
  have hPg : ∀ f ∈ T.Sec L (m ^ 2) (m • A), ∀ x, ∃ a ∈ L, P T m A b x f = a • g m A (b x) := by
    intro f hf x
    set Pf := P T m A b x f with hPf
    have hyp252 := hPS f hf x
    have q := (hc1 (m ^ 2) (m • A) 0 Pf hm2 hmA hfx0 hyp252).2.1 (m • b x) (hbm x)
      (isRationalPoint_nsmul (hbL x) m)
    rw [← smul_add] at q
    obtain ⟨a, haL, hfa⟩ := hDs p K k Ω hp hU h T hT L hL m (A + b x) _ hm hpm
      (isRationalPoint_add hA (hbL x)) q (by
        intro B hB hBL
        have hB' : m • B ∈ T.Λ := hB
        funext X
        have h1 := congrFun (P_eig hT hE hb f (hWl f hf) x hB) X
        simp only [W, Pi.smul_apply, smul_eq_mul] at h1
        rw [div_eq_iff (mul_ne_zero (chi_ne_zero T _ _) (lam_ne_zero T m A B))] at h1
        simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul]
        rw [← hPf] at h1
        rw [h1, chi_add_right T (hbm x), chi_add_right T hB']
        simp only [ThetaVarietyData.ee, lam]
        have := chi_ne_zero T ((m ^ 2) • B) X
        have := chi_ne_zero T (m • b x) B
        field_simp)
    refine ⟨a, haL, ?_⟩
    funext X
    have h2 := hfa X
    simp only [Pi.smul_apply, smul_eq_mul, g]
    rw [add_assoc]
    have := chi_ne_zero T (m • b x) X
    rw [mul_div_assoc', eq_div_iff this, ← h2]; ring
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc x0
    have hc' : ∑ i, ((c i : L) : Ω) • g m A (b i) = 0 := hc
    have h1 := congrArg (P T m A b x0) hc'
    rw [P_lin] at h1
    simp only [P_g hT hE hb hN, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h1
    have h0 : P T m A b x0 (0 : T.M → Ω) = 0 := by
      simp [P, W_zero]
    rw [h0] at h1
    obtain ⟨X, hX⟩ := hg0 (b x0) (hbm x0)
    have h2 := congrFun h1 X
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    have h3 : ((c x0 : L) : Ω) = 0 := (mul_eq_zero.1 h2).resolve_right hX
    exact_mod_cast h3
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span (hgS (b x) (hbL x) (hbm x))
    · rw [Submodule.span_le]
      intro f hf
      rw [← P_sum hT hE hb hN f (hWl f hf)]
      refine Submodule.sum_mem _ (fun x _ => ?_)
      obtain ⟨a, haL, ha⟩ := hPg f hf x
      rw [ha]
      have e : a • g m A (b x) = (⟨a, haL⟩ : L) • g m A (b x) := rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end PadicSections.G.ThetaVarieties
