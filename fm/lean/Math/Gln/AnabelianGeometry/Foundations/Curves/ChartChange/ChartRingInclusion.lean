import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.PolynomialCongruence
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.ConjugateRootsPolynomial
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
section D
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem LtL_D_chart (hM6 : M6) (M : GaussModel b F) (Q : ℤ[X]) (hQm : Q.Monic) (hQd : 0 < Q.natDegree) :
    ∃ (h1 : IsFunField Ω F ∧ Transcendental Ω M.t⁻¹ ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b M.t⁻¹ U ↔ ∃ i, M.V i = U)
      (t2 : F) (h : IsFunField Ω F ∧ Transcendental Ω t2 ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t2 U ↔ ∃ i, M.V i = U),
      t2 * (Q.map (Int.castRingHom F)).eval M.t⁻¹ = 1 ∧
      (∀ (w : M.SpecialFibrePlace) (P : HPlace Ω F), GaussModel.PlaceReducesTo₂ {M with t := t2, ff := h} P w ↔ M.PlaceReducesTo₂ P w) ∧
      (∀ w : M.SpecialFibrePlace, GaussModel.Gd {M with t := t2, ff := h} w ↔ M.Gd w) := by
  obtain ⟨h1', H1⟩ := hM6 l Ω κ F b M X Polynomial.monic_X (by simp)
  have e1 : (X.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ = M.t⁻¹ := by simp
  generalize hu : (X.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ = u at h1' H1
  rw [e1] at hu; subst hu
  obtain ⟨h2, H2⟩ := hM6 l Ω κ F b {M with t := M.t⁻¹, ff := h1'} (Q.map (Int.castRingHom b.O)) (hQm.map _)
    (by rw [hQm.natDegree_map]; exact hQd)
  have eE : (Q.map (Int.castRingHom b.O)).eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹ = (Q.map (Int.castRingHom F)).eval M.t⁻¹ := by
    rw [Polynomial.eval₂_map, Polynomial.eval_map]; congr 1; exact RingHom.ext_int _ _
  refine ⟨h1', _, h2, ?_, fun w P => ((H2 w).1 P).trans ((H1 w).1 P), fun w => (H2 w).2.trans (H1 w).2⟩
  have hE : (Q.map (Int.castRingHom b.O)).eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹ ≠ 0 := by
    intro h0; apply h2.2.1; show IsAlgebraic Ω ((Q.map (Int.castRingHom b.O)).eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹)⁻¹
    rw [h0, inv_zero]; exact isAlgebraic_zero
  show ((Q.map (Int.castRingHom b.O)).eval₂ (ArtinSchreierPicard.up b.O) M.t⁻¹)⁻¹ * _ = 1
  rw [← eE]; exact inv_mul_cancel₀ hE

theorem LtL_D_ne (M : GaussModel b F) : M.t ≠ 0 := by
  intro h0; apply M.ff.2.1; rw [h0]; exact isAlgebraic_zero

theorem LtL_D_red (M : GaussModel b F) {t2 : F}
    (h1 : IsFunField Ω F ∧ Transcendental Ω M.t⁻¹ ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b M.t⁻¹ U ↔ ∃ i, M.V i = U)
    (h : IsFunField Ω F ∧ Transcendental Ω t2 ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t2 U ↔ ∃ i, M.V i = U)
    (Q : ℤ[X]) (hQm : Q.Monic) (hQd : 0 < Q.natDegree) (hQ0 : Q.coeff 0 = 0)
    (he : t2 * (Q.map (Int.castRingHom F)).eval M.t⁻¹ = 1) (w : M.SpecialFibrePlace) :
    (M.red w.1 M.t ∉ w.2.1 → M.red w.1 t2 ∉ w.2.1) ∧
    (∀ s, Val w.2 (M.red w.1 M.t⁻¹) s → (Q.map (Int.castRingHom κ)).eval s = 0 → M.red w.1 t2 ∉ w.2.1) ∧
    (M.red w.1 t2 ∉ w.2.1 → ∃ s, Val w.2 (M.red w.1 M.t⁻¹) s ∧ (Q.map (Int.castRingHom κ)).eval s = 0) := by
  obtain ⟨i, W⟩ := w
  have : IsAlgClosed κ := b.ok.1.2.1
  have ht2 : t2 ∈ M.V i := gaussModel_parameter_mem {M with t := t2, ff := h} i
  have hti : M.t⁻¹ ∈ M.V i := gaussModel_parameter_mem {M with t := M.t⁻¹, ff := h1} i
  have ht : M.t ∈ M.V i := gaussModel_parameter_mem M i
  have hE := LtL_V_mem (M.V i) Q hti
  have hq : M.red i t2 * (Q.map (Int.castRingHom (M.Fb i))).eval (M.red i M.t⁻¹) = 1 := by
    rw [← LtL_C_poly M i Q hti, ← LtL_C_mul M i ht2 hE, he, LtL_C_one]
  have hp : M.red i M.t * M.red i M.t⁻¹ = 1 := by
    rw [← LtL_C_mul M i ht hti, mul_inv_cancel₀ (LtL_D_ne M), LtL_C_one]
  have hc : ∀ s : κ, (Q.map (Int.castRingHom (M.Fb i))).eval (algebraMap κ (M.Fb i) s) =
      algebraMap κ (M.Fb i) ((Q.map (Int.castRingHom κ)).eval s) := fun s => (LtL_C_hom (algebraMap κ (M.Fb i)) Q s).symm
  refine ⟨fun hw => ?_, fun s hs hz => ?_, fun hw => ?_⟩
  · have hv := LtL_C_g' W.1 hp hw
    exact LtL_C_g W.1 hq (LtL_V_lt W.1 Q hQ0 ((W.1.valuation_le_one_iff _).1 hv.le) hv)
  · refine LtL_C_g W.1 hq (LtL_V_root W.1 Q (W.2.1 s) hs ?_)
    rw [hc, hz, map_zero]
  · have hv := LtL_C_g' W.1 hq hw
    by_cases hpW : M.red i M.t⁻¹ ∈ W.1
    · obtain ⟨s, hs⟩ := exists_value_at_place (M.rd i).1 W hpW
      refine ⟨s, hs, ?_⟩
      by_contra hne
      have h1v := PadicSections.V.place_valuation_nonzero_const W hne
      have hd := LtL_C_diff W.1 Q (W.2.1 s) hs
      rw [hc] at hd
      have : W.1.valuation (algebraMap κ (M.Fb i) ((Q.map (Int.castRingHom κ)).eval s)) < 1 := by
        have e : algebraMap κ (M.Fb i) ((Q.map (Int.castRingHom κ)).eval s) =
          (Q.map (Int.castRingHom (M.Fb i))).eval (M.red i M.t⁻¹) -
            ((Q.map (Int.castRingHom (M.Fb i))).eval (M.red i M.t⁻¹) - algebraMap κ (M.Fb i) ((Q.map (Int.castRingHom κ)).eval s)) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hv hd)
      rw [h1v] at this; exact absurd this (lt_irrefl _)
    · have norms_le_uniformBound : 1 < W.1.valuation (M.red i M.t⁻¹) := lt_of_not_ge fun h' => hpW ((W.1.valuation_le_one_iff _).1 h')
      exact absurd (LtL_V_big W.1 Q hQm hQd norms_le_uniformBound) (not_lt.2 hv.le)

theorem LtL_D_fix {t t2 : F} (Q : ℤ[X]) (he : t2 * (Q.map (Int.castRingHom F)).eval t⁻¹ = 1) (g : F ≃+* F)
    (hg : g t = t) : g t2 = t2 := by
  have h2 : t2 = ((Q.map (Int.castRingHom F)).eval t⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left he
  have hh : g ((Q.map (Int.castRingHom F)).eval t⁻¹) = (Q.map (Int.castRingHom F)).eval (g t⁻¹) :=
    LtL_C_hom (g : F →+* F) Q t⁻¹
  rw [h2, map_inv₀, hh, map_inv₀, hg]

theorem mem_It_of_chart_change (hM1 : M1) (M : GaussModel b F) {t2 : F}
    (h : IsFunField Ω F ∧ Transcendental Ω t2 ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t2 U ↔ ∃ i, M.V i = U)
    (Q : ℤ[X]) (hQ0 : Q.coeff 0 = 0) (he : t2 * (Q.map (Int.castRingHom F)).eval M.t⁻¹ = 1) :
    ∀ a ∈ IntegralOverChart b M.t, a ∈ IntegralOverChart b t2 := by
  have HA := (hM1 l Ω κ F b M M.t (Or.inl rfl)).1
  have HB := (hM1 l Ω κ F b {M with t := t2, ff := h} t2 (Or.inl rfl)).1
  intro a ha
  rw [HB]
  obtain ⟨hN, hP⟩ := (HA a).1 ha
  refine ⟨hN, fun P ht2 => hP P ?_⟩
  by_contra ht
  have hv := LtL_C_g' P.1 (mul_inv_cancel₀ (LtL_D_ne M)) ht
  exact LtL_C_g P.1 he (LtL_V_lt P.1 Q hQ0 ((P.1.valuation_le_one_iff _).1 hv.le) hv) ht2

theorem LtL_D_pt (M : GaussModel b F)
    (h1 : IsFunField Ω F ∧ Transcendental Ω M.t⁻¹ ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b M.t⁻¹ U ↔ ∃ i, M.V i = U)
    (i : Fin M.n) : M.red i M.t * M.red i M.t⁻¹ = 1 := by
  rw [← LtL_C_mul M i (gaussModel_parameter_mem M i) (gaussModel_parameter_mem {M with t := M.t⁻¹, ff := h1} i),
    mul_inv_cancel₀ (LtL_D_ne M), LtL_C_one]

theorem isConjugateOverPrimeField_symm {κ' : Type} [Field κ'] (l' : ℕ) [Fact l'.Prime] [CharP κ' l'] {x s : κ'}
    (h : IsConjugateOverPrimeField l' x s) : IsConjugateOverPrimeField l' s x := by
  unfold IsConjugateOverPrimeField at *; exact h.symm
end D
end PadicSections.G.LocalCurveModels
