import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Main
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.TransferStatement
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ChartGluingRegularity
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem ch_eq_t_or_inv (w : M.SpecialFibrePlace) : M.ch w = M.t ∨ M.ch w = M.t⁻¹ := by
  unfold GaussModel.ch; split_ifs <;> simp
theorem red_chart_regular (w : M.SpecialFibrePlace) : M.red w.1 (M.ch w) ∈ w.2.1 := by
  by_cases h : M.red w.1 M.t ∈ w.2.1
  · rw [ch_eq_t_of_red_mem M h]; exact h
  · rw [chart_eq_inv_of_red_not_mem M h, red_t_inv M w.1]
    exact (w.2.1.mem_or_inv_mem _).resolve_left h
theorem red_notin {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {P : HPlace Ω F} (hP : u ∉ P.1) {w : M.SpecialFibrePlace}
    (hOv : M.PlaceReducesTo₂ P w) : M.red w.1 u ∉ w.2.1 := by
  intro huw
  by_cases hw : M.red w.1 M.t ∈ w.2.1
  · have hch := ch_eq_t_of_red_mem M hw
    rcases hu with rfl | rfl
    · obtain ⟨c, hc, -⟩ := hOv M.t (hch ▸ IntegralClosureSubalgebra.mem_u _)
      exact hP (mem_of_val' hc)
    · obtain ⟨c, hc, hcw⟩ := hOv M.t (hch ▸ IntegralClosureSubalgebra.mem_u _)
      have hv1 : w.2.1.valuation (M.red w.1 M.t) = 1 := vunit (red_tt M w.1) hw huw
      have hc0 : (c : Ω) ≠ 0 := by
        intro h0
        have : b.r c = 0 := by
          have : c = 0 := Subtype.ext h0
          rw [this, map_zero]
        rw [this] at hcw
        unfold Val PadicSections.V.IsValueAtPlace at hcw; rw [map_zero, sub_zero, hv1] at hcw; exact lt_irrefl _ hcw
      have hvP : P.1.valuation M.t = 1 := by
        unfold Val PadicSections.V.IsValueAtPlace at hc
        have h1 : P.1.valuation (algebraMap Ω F c) = 1 := valuation_const_eq_one hc0
        have e : M.t = (M.t - algebraMap Ω F c) + algebraMap Ω F c := by ring
        rw [e, Valuation.map_add_eq_of_lt_right _ (h1 ▸ hc), h1]
      apply hP
      apply (P.1.valuation_le_one_iff _).1
      rw [map_inv₀, hvP, inv_one]
  · rcases hu with rfl | rfl
    · exact hw huw
    · have hch := chart_eq_inv_of_red_not_mem M hw
      obtain ⟨c, hc, -⟩ := hOv M.t⁻¹ (hch ▸ IntegralClosureSubalgebra.mem_u _)
      exact hP (mem_of_val' hc)
abbrev ChangeChart (t' : F) (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U) :
    GaussModel b F := {M with t := t', ff := h}
theorem red_prod {i : Fin M.n} (S : Finset (HPlace Ω F)) (f : HPlace Ω F → F) (hf : ∀ P ∈ S, f P ∈ M.V i) :
    M.red i (∏ P ∈ S, f P) = ∏ P ∈ S, M.red i (f P) := by
  induction S using Finset.induction_on with
  | empty => simp [IntegralClosureSubalgebra.red_one]
  | insert P S hP ih =>
    rw [Finset.prod_insert hP, Finset.prod_insert hP,
      IntegralClosureSubalgebra.red_mul (hf P (Finset.mem_insert_self _ _)) (prod_mem fun Q hQ => hf Q (Finset.mem_insert_of_mem hQ)),
      ih fun Q hQ => hf Q (Finset.mem_insert_of_mem hQ)]
theorem lr (hM1 : M1) (hM2 : M2) (hV : ChartChangeTransfer) {t' : F}
    (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U) {w : M.SpecialFibrePlace}
    (hwt : M.red w.1 t' ∈ w.2.1) {a : F} (ha : a ∈ IntegralOverChart b (M.ch w)) :
    ∃ a' ∈ IntegralOverChart b t', ∃ s' ∈ IntegralOverChart b t', w.2.1.valuation (M.red w.1 s') = 1 ∧ ∀ i, M.red i a' = M.red i s' * M.red i a := by
  have hu := ch_eq_t_or_inv M w
  have huw := red_chart_regular M w
  have hΩ := LtL_algClosed b
  have hFF : IsFunField Ω F := M.ff.1
  have := residueField_isAlgClosed_of_constants b
  have hu0 : M.ch w ≠ 0 := by
    rcases hu with h' | h' <;> rw [h']
    · exact IntegralClosureSubalgebra.t_ne M
    · exact inv_ne_zero (IntegralClosureSubalgebra.t_ne M)
  have hIt' : ∀ {x : F}, x ∈ IntegralOverChart b t' → ∀ P : HPlace Ω F, t' ∈ P.1 → x ∈ P.1 := fun {x} hx P hP =>
    (((hM1 l Ω κ F b (ChangeChart M t' h) t' (Or.inl rfl)).1 x).1 hx).2 P hP
  have hVt : ∀ {x : F}, x ∈ IntegralOverChart b t' → ∀ i, x ∈ M.V i := fun hx i => itV (ChangeChart M t' h) hM1 (Or.inl rfl) hx i
  have hσ : ∀ P : HPlace Ω F, M.ch w ∉ P.1 → t' ∈ P.1 →
      ∃ σ ∈ IntegralOverChart b t', P.1.valuation σ < 1 ∧ w.2.1.valuation (M.red w.1 σ) = 1 := by
    intro P huP htP
    obtain ⟨wP, hOv⟩ := (hM2 l Ω κ F b (ChangeChart M t' h)).2.1 P
    have hOvM : M.PlaceReducesTo₂ P wP := ((hV l Ω κ F b M t' h wP).1 P).1 hOv
    have hnot := red_notin M hu huP hOvM
    have hnS : ¬ M.SameChartValues w wP := fun hS => by
      obtain ⟨c, -, hc⟩ := hS (M.ch w) (IntegralClosureSubalgebra.mem_u _)
      exact hnot (mem_of_val' hc)
    have hnS' : ¬ (ChangeChart M t' h).SameChartValues w wP := fun hS => hnS (((hV l Ω κ F b M t' h w).2.1 wP).1 hS)
    by_cases hwPt : M.red wP.1 t' ∈ wP.2.1
    · have hchw : (ChangeChart M t' h).ch w = t' := ch_eq_t_of_red_mem (ChangeChart M t' h) hwt
      have hchP : (ChangeChart M t' h).ch wP = t' := ch_eq_t_of_red_mem (ChangeChart M t' h) hwPt
      unfold GaussModel.SameChartValues at hnS'
      rw [hchw] at hnS'
      push Not at hnS'
      obtain ⟨a0, ha0, hna0⟩ := hnS'
      obtain ⟨c1, hc1⟩ := val_ex (M.rd w.1).1 w.2
        (reg (ChangeChart M t' h) (Or.inl rfl) (itV (ChangeChart M t' h) hM1 (Or.inl rfl) ha0 w.1) ha0 w.2 hwt)
      obtain ⟨c, hcP, hcw⟩ := hOv a0 (by rw [hchP]; exact ha0)
      refine ⟨a0 - algebraMap Ω F c, (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.sub_mem _ ha0 (IntegralClosureSubalgebra.mem_c t' c)), ?_, ?_⟩
      · unfold Val PadicSections.V.IsValueAtPlace at hcP; exact hcP
      · have hne : c1 - b.r c ≠ 0 := fun h0 => hna0 c1 hc1 (sub_eq_zero.1 h0 ▸ hcw)
        have ha0V : a0 ∈ M.V w.1 := hVt ha0 w.1
        rw [IntegralClosureSubalgebra.red_sub ha0V (IntegralClosureSubalgebra.alg_mem w.1 c), red_alg M w.1 c]
        unfold Val PadicSections.V.IsValueAtPlace at hc1
        have e : M.red w.1 a0 - algebraMap κ (M.Fb w.1) (b.r c) =
            (M.red w.1 a0 - algebraMap κ (M.Fb w.1) c1) + algebraMap κ (M.Fb w.1) (c1 - b.r c) := by rw [map_sub]; ring
        rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [valuation_const_eq_one hne]; exact hc1), valuation_const_eq_one hne]
    ·
      have hchP : (ChangeChart M t' h).ch wP = t'⁻¹ := chart_eq_inv_of_red_not_mem (ChangeChart M t' h) hwPt
      obtain ⟨c, hcP, hcw⟩ := hOv t'⁻¹ (by rw [hchP]; exact IntegralClosureSubalgebra.mem_u _)
      have hr : M.red wP.1 t'⁻¹ ∈ wP.2.1 := by have := red_chart_regular (ChangeChart M t' h) wP; rw [hchP] at this; exact this
      have einv : M.red wP.1 t'⁻¹ = (M.red wP.1 t')⁻¹ := red_t_inv (ChangeChart M t' h) wP.1
      have hlt : wP.2.1.valuation (M.red wP.1 t'⁻¹) < 1 := by
        refine lt_of_le_of_ne (vle hr) fun h1 => hwPt ?_
        rw [einv, map_inv₀] at h1
        exact (wP.2.1.valuation_le_one_iff _).1 (inv_eq_one.1 h1).le
      have hrc : b.r c = 0 := (val_uniq (val_zero_of_lt hlt) hcw).symm
      obtain ⟨la, hla⟩ := val_ex hFF P htP
      have hprod : Val P (t' * t'⁻¹) (la * c) := val_mul hla hcP (mem_of_val' hcP)
      have ht0 : t' ≠ 0 := fun h0 => h.2.1 (by rw [h0]; exact isAlgebraic_zero)
      rw [mul_inv_cancel₀ ht0] at hprod
      have hlc : la * c = 1 := (val_uniq (by unfold Val PadicSections.V.IsValueAtPlace; simp) hprod).symm
      refine ⟨algebraMap Ω F c * t' - 1, (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (IntegralClosureSubalgebra.mem_c t' c)
        (IntegralClosureSubalgebra.mem_u t')) (Subalgebra.one_mem _)), ?_, ?_⟩
      · have hv := val_mul (val_zero_of_lt (lt_of_le_of_lt (le_refl _) (by
            unfold Val PadicSections.V.IsValueAtPlace at hla; exact hla))) (W := P) (f := t' - algebraMap Ω F la) (g := algebraMap Ω F c)
            (c := 0) (d := c) (by unfold Val PadicSections.V.IsValueAtPlace; simp) (P.2.1 c)
        have hlc' : algebraMap Ω F la * algebraMap Ω F c = 1 := by rw [← map_mul, hlc, map_one]
        have e : algebraMap Ω F c * t' - 1 = (t' - algebraMap Ω F la) * algebraMap Ω F c := by
          linear_combination hlc'
        rw [e]; unfold Val PadicSections.V.IsValueAtPlace at hv; simpa using hv
      · have htV := IntegralClosureSubalgebra.alg_mem w.1 c
        have htw : t' ∈ M.V w.1 := uV (ChangeChart M t' h) (Or.inl rfl) w.1
        rw [IntegralClosureSubalgebra.red_sub (mul_mem htV htw) (one_mem _),
          IntegralClosureSubalgebra.red_mul htV htw, red_alg M w.1 c, hrc, map_zero, zero_mul, zero_sub,
          IntegralClosureSubalgebra.red_one, Valuation.map_neg, map_one]
  choose! σ hσI hσP hσw using hσ
  by_cases ha0 : a = 0
  · exact ⟨0, (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.zero_mem _), 1, (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.one_mem _),
      by rw [IntegralClosureSubalgebra.red_one, map_one], fun i => by rw [ha0, red_zero, mul_zero]⟩
  have hZ := finite_valuation_ne_one₂ hFF hu0
  set S := hZ.toFinset.filter (fun P => M.ch w ∉ P.1 ∧ t' ∈ P.1) with hSdef
  have hSm : ∀ P ∈ S, M.ch w ∉ P.1 ∧ t' ∈ P.1 := fun P hP => (Finset.mem_filter.1 hP).2
  set σ0 : F := ∏ P ∈ S, σ P
  have hσ0I : σ0 ∈ IntegralOverChart b t' := (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.prod_mem _ fun P hP => hσI P (hSm P hP).1 (hSm P hP).2)
  have hσ0w : w.2.1.valuation (M.red w.1 σ0) = 1 := by
    rw [show σ0 = ∏ P ∈ S, σ P from rfl, red_prod M S σ fun P hP => hVt (hσI P (hSm P hP).1 (hSm P hP).2) w.1,
      map_prod]
    exact Finset.prod_eq_one fun P hP => hσw P (hSm P hP).1 (hSm P hP).2
  have hσ0P : ∀ P ∈ S, P.1.valuation σ0 < 1 := by
    intro P hP
    rw [show σ0 = ∏ P ∈ S, σ P from rfl, ← Finset.mul_prod_erase S σ hP, map_mul]
    calc P.1.valuation (σ P) * P.1.valuation (∏ P' ∈ S.erase P, σ P') ≤ P.1.valuation (σ P) * 1 :=
          mul_le_mul' (le_refl _) (vle (prod_mem fun P' hP' => hIt' (hσI P' (hSm P' (Finset.mem_of_mem_erase hP')).1
            (hSm P' (Finset.mem_of_mem_erase hP')).2) P (hSm P hP).2))
      _ < 1 := by rw [mul_one]; exact hσP P (hSm P hP).1 (hSm P hP).2
  have hm : ∀ P ∈ S, ∃ m : ℕ, ∀ s, IsUnif P s → P.1.valuation s ^ m ≤ P.1.valuation a⁻¹ :=
    fun P _ => ord_bd hFF P (inv_ne_zero ha0)
  choose! mP hmP using hm
  refine ⟨σ0 ^ (S.sup mP) * a, ?_, σ0 ^ (S.sup mP), (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.pow_mem _ hσ0I _), ?_, fun i => ?_⟩
  · rw [(hM1 l Ω κ F b (ChangeChart M t' h) t' (Or.inl rfl)).1]
    refine ⟨fun i => mul_mem (pow_mem (hVt hσ0I i) _) (itV M hM1 hu ha i), fun P hP => ?_⟩
    by_cases huP : M.ch w ∈ P.1
    · exact mul_mem (pow_mem (hIt' hσ0I P hP) _) ((((hM1 l Ω κ F b M (M.ch w) hu).1 a).1 ha).2 P huP)
    · have hne : P.1.valuation (M.ch w) ≠ 1 := fun h1 => huP ((P.1.valuation_le_one_iff _).1 h1.le)
      have hPS : P ∈ S := Finset.mem_filter.2 ⟨hZ.mem_toFinset.2 hne, huP, hP⟩
      obtain ⟨s, hs⟩ := unif_ex hFF P
      apply (P.1.valuation_le_one_iff _).1
      rw [map_mul, map_pow]
      have h1 : P.1.valuation σ0 ^ (S.sup mP) ≤ P.1.valuation s ^ (mP P) :=
        le_trans (pow_le_pow_of_le_one zero_le (hσ0P P hPS).le (Finset.le_sup hPS))
          (pow_le_pow_left₀ zero_le (hs.2 _ (hσ0P P hPS)) _)
      calc P.1.valuation σ0 ^ _ * P.1.valuation a ≤ P.1.valuation a⁻¹ * P.1.valuation a :=
            mul_le_mul' (h1.trans (hmP P hPS s hs)) (le_refl _)
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
  · rw [IntegralClosureSubalgebra.red_pow (hVt hσ0I w.1), map_pow, hσ0w, one_pow]
  · rw [IntegralClosureSubalgebra.red_mul (pow_mem (hVt hσ0I i) _) (itV M hM1 hu ha i)]
end M
end ChartGluingRegularity
end PadicSections.G.LocalCurveModels
