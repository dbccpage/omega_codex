import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.SumOfResidues
import Gln.AnabelianGeometry.Foundations.Curves.ResidueReduction.CoefficientReduction

noncomputable section

open Classical

namespace PadicSections.G.SpecializationRingOperations

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FunctionReductionAdditive PadicSections.G.ReductionLinearCombination PadicSections.G.PlaceValuationUnits PadicSections.G.SumOfResidues

theorem to_add {Ω : Type} [Field Ω] {s : Sp Ω} {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') :
    s.SpecializesTo₂ (a + a') (b + b') := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨ha', rfl⟩ := h'
  exact ⟨s.w.add_mem _ _ ha ha', by rw [← map_add]; rfl⟩

theorem to_mul {Ω : Type} [Field Ω] {s : Sp Ω} {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') :
    s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨ha', rfl⟩ := h'
  exact ⟨s.w.mul_mem _ _ ha ha', by rw [← map_mul]; rfl⟩

theorem to_ite {Ω : Type} [Field Ω] (s : Sp Ω) (P : Prop) [Decidable P] :
    s.SpecializesTo₂ (if P then 1 else 0) (if P then 1 else 0) := by
  split_ifs
  · exact ⟨s.w.one_mem, map_one _⟩
  · exact ⟨s.w.zero_mem, map_zero _⟩

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
  (p : ℕ) (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
  (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) {rp : C.CurvePlace₂ → C.CurvePlace₂} {y : C.CurvePlace₂} {t : C.F}
  (hF : ∀ x, rp x = y → t ∈ x.1 ∧ B.IsUnif x (t - algebraMap Ω C.F (C.vl x t)) ∧
    ∀ x', rp x' = y → C.vl x' t = C.vl x t → x' = x)
  {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F}
  (hloc : IsLocalHom rd)
  (hc : ∀ (a : Ω) (h : a ∈ s.w), ∃ h' : algebraMap Ω C.F a ∈ u,
      rd ⟨_, h'⟩ = algebraMap Ω C.F (s.ρ ⟨a, h⟩))
  (hV : ∀ (f : u) (y : C.CurvePlace₂), (∀ x, rp x = y → (f : C.F) ∈ x.1) →
      rd f ∈ y.1 ∧ ∀ x, rp x = y → s.SpecializesTo₂ (C.vl x f) (C.vl y (rd f)))
  (hw : ∀ x, rp x = y → ∃ h : C.vl x t ∈ s.w, s.ρ ⟨_, h⟩ = C.vl y t)
  (hty : B.IsUnif y (t - algebraMap Ω C.F (C.vl y t)))
  (htr : Red rd t t)

include hp hU hC hF hloc hc hV hw hty htr

theorem core_ind (A : Multiset Ω) : (∀ b ∈ A, ∃ x, rp x = y ∧ C.vl x t = b) →
    ∀ H : u, (∀ x, rp x = y → (H : C.F) ∈ x.1) →
    s.SpecializesTo₂ (∑ᶠ x, ResiduesOverPlace rp y t ((H : C.F) * (LinearFactorProduct₄ t A)⁻¹) x)
      (C.cf y (t - algebraMap Ω C.F (C.vl y t)) 1
        (rd H * ((t - algebraMap Ω C.F (C.vl y t)) ^ Multiset.card A)⁻¹)) := by
  have : IsLocalHom rd := hloc
  set τ := t - algebraMap Ω C.F (C.vl y t) with hτ
  have hτ0 : τ ≠ 0 := by
    intro h0
    have := B.Voc_unif_ne_zero y hty
    rw [h0, map_zero] at this
    exact this rfl
  induction A using Multiset.induction_on with
  | empty =>
    intro _ H hH
    have e1 : (LinearFactorProduct₄ t (0 : Multiset Ω))⁻¹ = 1 := by simp [LinearFactorProduct₄]
    rw [e1, mul_one, fiberResidueSum_eq_zero_of_regular p k hp hU hC hF _ hH, Multiset.card_zero, pow_zero, inv_one, mul_one,
      laurentCoeff_eq_zero_of_regular p K k Ω hp hU C hC hty (hV H y hH).1 one_pos]
    simp only [Pi.zero_apply, finsum_zero]
    exact ⟨s.w.zero_mem, map_zero _⟩
  | cons b A ih =>
    intro hA H hH
    obtain ⟨x₁, hx₁, hvb⟩ := hA b (Multiset.mem_cons_self b A)
    have hA' : ∀ c ∈ A, ∃ x, rp x = y ∧ C.vl x t = c := fun c hc => hA c (Multiset.mem_cons_of_mem hc)
    obtain ⟨hbw, hρb⟩ := hw x₁ hx₁
    rw [hvb] at hbw
    have hρb' : s.ρ ⟨b, hbw⟩ = C.vl y t := by subst hvb; exact hρb
    obtain ⟨-, hTo⟩ := hV H y hH
    obtain ⟨hh₁w, hρh₁⟩ := hTo x₁ hx₁
    set h₁ := C.vl x₁ (H : C.F) with hh₁
    have hTred : Red rd (t - algebraMap Ω C.F b) τ := by
      have := red_sub htr (red_const hc b hbw)
      rw [hρb'] at this
      exact this
    have hTinv := red_inv hTred hτ0
    have hHomologyReduction : Red rd (H : C.F) (rd H) := ⟨H.2, rfl⟩
    have hH'red := red_mul (red_sub hHomologyReduction (red_const hc h₁ hh₁w)) hTinv
    obtain ⟨hH'u, hH'v⟩ := hH'red
    set H' : u := ⟨_, hH'u⟩ with hH'def
    have hTb_unif : B.IsUnif x₁ (t - algebraMap Ω C.F b) := hvb ▸ (hF x₁ hx₁).2.1
    have hH'reg : ∀ x, rp x = y → (H' : C.F) ∈ x.1 := by
      intro x hx
      show (↑H - algebraMap Ω C.F h₁) * (t - algebraMap Ω C.F b)⁻¹ ∈ x.1
      rw [← x.1.valuation_le_one_iff, map_mul, map_inv₀]
      by_cases hxx : x = x₁
      · subst hxx
        have hlt := PadicSections.G.PlaceValueFibre.valuation_sub_value_lt_one₃ p K k Ω hp hU C hC x (H : C.F) (hH x hx)
        have hle := hTb_unif.2 _ hlt
        have hne0 : x.1.valuation (t - algebraMap Ω C.F b) ≠ 0 := B.Voc_unif_ne_zero x hTb_unif
        calc x.1.valuation (↑H - algebraMap Ω C.F h₁) * (x.1.valuation (t - algebraMap Ω C.F b))⁻¹
            ≤ x.1.valuation (t - algebraMap Ω C.F b) * (x.1.valuation (t - algebraMap Ω C.F b))⁻¹ :=
              mul_le_mul_left hle _
          _ = 1 := mul_inv_cancel₀ hne0
      · have hne : C.vl x t ≠ b := fun h => hxx ((hF x₁ hx₁).2.2 x hx (h.trans hvb.symm))
        rw [val_unit p K k Ω hp hU C hC x (hF x hx).1 hne, inv_one, mul_one, x.1.valuation_le_one_iff]
        exact x.1.sub_mem (hH x hx) (x.2.1 h₁)
    have hPc : LinearFactorProduct₄ t (b ::ₘ A) = (t - algebraMap Ω C.F b) * LinearFactorProduct₄ t A := by
      simp [LinearFactorProduct₄, Multiset.map_cons, Multiset.prod_cons]
    have hPne := linearFactorProduct_ne_zero p k hp hU hC hF A hA'
    have hTne : t - algebraMap Ω C.F b ≠ 0 := by
      intro h0; have := B.Voc_unif_ne_zero x₁ hTb_unif; rw [h0, map_zero] at this; exact this rfl
    have hid : (H : C.F) * (LinearFactorProduct₄ t (b ::ₘ A))⁻¹ =
        h₁ • (LinearFactorProduct₄ t (b ::ₘ A))⁻¹ + (H' : C.F) * (LinearFactorProduct₄ t A)⁻¹ := by
      show _ = _ + (↑H - algebraMap Ω C.F h₁) * (t - algebraMap Ω C.F b)⁻¹ * (LinearFactorProduct₄ t A)⁻¹
      rw [hPc, Algebra.smul_def]
      field_simp
      ring
    have hs1 := supp_fin p k hp hU hC hF 1 (fun x _ => x.1.one_mem) (b ::ₘ A)
    rw [one_mul] at hs1
    have hs2 := supp_fin p k hp hU hC hF (H' : C.F) hH'reg A
    rw [hid, fiberResidueSum_add p k hp hU hC hF, fiberResidueSum_smul p k hp hU hC hF]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [finsum_add_distrib (hs1.subset fun x hx => by
        simp only [Function.mem_support] at hx ⊢
        intro h0; apply hx; rw [h0, mul_zero]) hs2, ← mul_finsum _ _,
      res p k hp hU hC hF _ (b ::ₘ A) rfl hA]
    have hrdH : rd H * (τ ^ Multiset.card (b ::ₘ A))⁻¹ =
        s.ρ ⟨h₁, hh₁w⟩ • (τ ^ (Multiset.card A + 1))⁻¹ + rd H' * (τ ^ Multiset.card A)⁻¹ := by
      rw [Multiset.card_cons]
      have : rd H' = (rd H - algebraMap Ω C.F (s.ρ ⟨h₁, hh₁w⟩)) * τ⁻¹ := hH'v
      rw [this, Algebra.smul_def, pow_succ]
      field_simp
      ring
    rw [hrdH, laurentCoeff_add₄ p K k Ω hp hU C hC hty, laurentCoeff_smul₃ p K k Ω hp hU C hC hty,
      laurentCoeff_one_inv_pow p K k Ω hp hU C hC hty, Multiset.card_cons]
    exact to_add (to_mul ⟨hh₁w, rfl⟩ (to_ite s _)) (ih hA' H' hH'reg)

end PadicSections.G.SpecializationRingOperations
