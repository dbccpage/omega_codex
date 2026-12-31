import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.NoTwistedInvariants
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.TateBoundGaussField

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Tf
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.SenSplittingMarkedGroup Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M}

theorem cyclotomic_trivial_on_delta_atEveryPrime (s : SrcAtEveryPrime z) (σ : s.Γ) (hσ : σ ∈ s.S.De) : s.ck σ = 1 := by
  unfold SrcAtEveryPrime.ck
  rw [s.S.chi_eq_one_of_fixes σ hσ]
  simp

theorem base_cyclotomic_conj_delta_atEveryPrime (s : SrcAtEveryPrime z) (σ τ : s.Γ) (hτ : τ ∈ s.S.De) : s.ck (τ⁻¹ * σ * τ) = s.ck σ := by
  unfold SrcAtEveryPrime.ck
  rw [map_mul, map_mul, s.S.chi_eq_one_of_fixes τ hτ, map_inv, s.S.chi_eq_one_of_fixes τ hτ, inv_one, one_mul, mul_one]

theorem eq_zero_of_twisted_invariant₂_atEveryPrime (hp3 : 2 ≤ p) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ) (hH : IsOpen (H : Set s.Γ))
    (y : s.G.CC) (hy : ∀ σ ∈ H, s.ck σ * σ • y = y) : y = 0 := by
  classical
  have := s.S.G_compact
  have : Finite (s.Γ ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set H0 := H.normalCore with hyp171
  have hH0open : IsOpen (H0 : Set s.Γ) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (H.normalCore_isClosed (Subgroup.isClosed_of_isOpen H hH))
  have hH0le : H0 ≤ H := H.normalCore_le
  have hH0n : H0.Normal := H.normalCore_normal
  have hyfix : y ∈ s.S.fix H := by
    intro σ hσ
    have h := hy σ hσ.1
    rwa [cyclotomic_trivial_on_delta_atEveryPrime s σ hσ.2, one_mul] at h
  obtain ⟨O, hO1, hO2, -⟩ := exists_finite_orbit_card_le_index s.S H hH y hyfix
  have hyO : y ∈ O := by simpa using hO1 1 s.S.De.one_mem
  obtain ⟨k, hk⟩ : ∃ k, O.card = k + 1 := ⟨O.card - 1, by
    have := Finset.card_pos.mpr ⟨y, hyO⟩; omega⟩
  set N := ∏ w ∈ O, w with hN
  have hNF : N ∈ s.G.FF := by
    rw [← s.hF]
    apply axSenTateForBase_thm s.S
    intro τ hτ
    have hinj : Set.InjOn (fun w : s.G.CC => τ • w) O := fun a _ b _ h => smul_left_cancel τ h
    have himg : O.image (fun w : s.G.CC => τ • w) = O := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨σ, hσ, rfl⟩ := hO2 u hu
        rw [← mul_smul]
        exact hO1 _ (s.S.De.mul_mem hτ hσ)
      · rw [Finset.card_image_of_injOn hinj]
    rw [hN, Finset.smul_prod']
    conv_rhs => rw [← himg]
    rw [Finset.prod_image hinj]
  have hfixN : ∀ σ ∈ H0, s.ck σ ^ (k + 1) * σ • N = N := by
    intro σ hσ
    have hz : ∀ w ∈ O, s.ck σ * σ • w = w := by
      intro w hw
      obtain ⟨τ, hτ, rfl⟩ := hO2 w hw
      have hσ' : τ⁻¹ * σ * τ ∈ H := hH0le (by
        have := hH0n.conj_mem σ hσ τ⁻¹; rwa [inv_inv] at this)
      have h1 := hy _ hσ'
      rw [base_cyclotomic_conj_delta_atEveryPrime s σ τ hτ] at h1
      have hτck : τ • s.ck σ = s.ck σ :=
        hτ _ (s.S.C_le_F' ((mem_base_constants_iff_atEveryPrime s _).2 (base_cyclotomic_mem_constants_atEveryPrime s σ)))
      have e1 : τ • ((τ⁻¹ * σ * τ) • y) = σ • (τ • y) := by
        rw [← mul_smul, ← mul_smul]; congr 1; group
      calc s.ck σ * σ • (τ • y) = τ • (s.ck σ * (τ⁻¹ * σ * τ) • y) := by
            rw [smul_mul', hτck, e1]
        _ = τ • y := by rw [h1]
    have hfac : ∏ w ∈ O, s.ck σ * σ • w = s.ck σ ^ (k + 1) * σ • N := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hN, Finset.smul_prod', hk]
    rw [← hfac]
    exact Finset.prod_congr rfl hz
  obtain ⟨cT, hcT⟩ := tate_bound_gaussField_atEveryPrime hp3 s H0 hH0open (k + 1) (by omega)
  have hN0 := hcT 0 N hNF 0 fun σ _ _ => by rw [hfixN σ σ.2, sub_self, norm_zero]
  rw [mul_zero] at hN0
  have hNz : N = 0 := norm_le_zero_iff.mp hN0
  obtain ⟨w, hw, hw0⟩ := Finset.prod_eq_zero_iff.mp hNz
  obtain ⟨τ, -, rfl⟩ := hO2 w hw
  rw [← norm_eq_zero, s.S.isom, norm_eq_zero] at hw0
  exact hw0

end

theorem tateBoundNoTwistedInvariants_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : TateBoundNoTwistedInvariants₂AtEveryPrime p := by
  intro X M z s H hH
  have hp3 : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have h3 : 2 ≤ p := X.hyp.1.1
    omega
  exact ⟨tate_bound_gaussField_atEveryPrime hp3 s H hH, fun y hy => eq_zero_of_twisted_invariant₂_atEveryPrime hp3 s H hH y hy⟩

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Tf

end
