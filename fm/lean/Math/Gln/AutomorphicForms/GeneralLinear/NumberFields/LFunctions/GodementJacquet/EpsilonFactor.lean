import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.DiagonalCoefficients

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
open GeneralLinearForms.EpsilonFactors₂ (eul')
open GeneralLinearForms.EpsilonFactors₂.Loc
open Diag

theorem s_epsilon (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h3 : St_quotient K) (h4 : St_fourier K) (h5 : St_model K)
    (h6 : St_coeffs K) (h8 : St_roots K) (h9 : St_factor K) (h10 : St_diagonal K) : St_epsilon K := by
  intro hL f v V _ _ π i hπ
  obtain ⟨hf, M⟩ := h5 f v V π i hπ
  have A := h6 f v V π i hπ
  have fac := (h9.2 f v V π i hπ).factor
  have w1 : ‖(EpsilonFactors₂.epsilonExponentAndRootNumber v f).2‖ = 1 := ((hL.loc f v hf _ _ _).2 ⟨rfl, rfl⟩).2.1
  have w0 := n0 w1
  obtain ⟨d, hd, -⟩ := hL.dif
  obtain ⟨e, e2, he⟩ := hL.sgn f v hf
  have gam := hL.gam f v e d hf he hd
  have dia := h10 f v V π i hπ
  generalize EpsilonFactors₂.epsilonExponentAndRootNumber v f = p at *
  obtain ⟨a, w⟩ := p
  dsimp only at *
  have Q := (h3 v f.n).1
  have qp := one_pos.trans (q1 v)
  obtain ⟨b, hb, -⟩ := A.form
  have pw : ∀ D, IsDif D → ∀ (a : ℤ) (s : ℂ), ((q v ^ a * ‖pv v D.val‖ ^ f.n : ℝ) : ℂ) ^ (1 / 2 - s) = qs v (s - 1 / 2) ^ (a + f.n * d v) := fun D hD a s => by
    rw [← cpow_neg_eq_residueCpow_zpow, neg_sub, hd D hD, zpow_add₀ qp.ne', ← pow_mul, ← Nat.cast_mul, zpow_natCast, mul_comm f.n]
  have main : IsEpsilon (coeffs π) (Local.lr (FunctorialLifts₂.sat f) v) a w := by
    intro μ _ D hD Φ hΦ c hc
    obtain ⟨x, y, rfl⟩ := (A.mem c).1 hc
    obtain ⟨-, -, -, c, P, R, hG, hR, -⟩ := ((h8 v).2 f hf).2.2 μ
    obtain ⟨r, r0, rel⟩ := gam μ c P R hG hR
    obtain ⟨nm, dg⟩ := dia μ _ _ D ⟨c, P, R, hG, hR, rel⟩ hD
    have k0 := kpos μ D f.n
    obtain ⟨t, t0, t1, -⟩ := s_LocalZetaFunction_St_bit K v f.n Φ hΦ
    have hΦ' := ((s_LocalZetaFunction_St_loc2 K v f.n μ _ _ (chr hD) t0 t1).1 Φ hΦ).2.1
    have e1 : ‖e‖ = 1 := norm_eq_one_of_pow_eq_one e2 two_ne_zero
    have ec : conj e = e := by rcases sq_eq_one_iff.1 e2 with rfl | rfl <;> simp
    set N := a + f.n * d v
    have hN : -a - f.n * d v = -N := by ring
    have u0 := residueCpow_ne_zero (v := v) (1 / 2)
    have ur : (‖qs v (1 / 2)‖ : ℂ) = qs v (1 / 2) := by
      have : qs v (1 / 2) = (Real.exp (Real.log (q v) * -(1 / 2)) : ℝ) := by rw [residueCpow_eq_exp, ofReal_exp]; push_cast; rfl
      rw [this, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hr : r = overSelfDual μ D f.n * ‖qs v (1 / 2)‖ ^ N := by
      refine (sq_eq_sq₀ r0.le (mul_pos k0 (zpow_pos (norm_pos_iff.2 u0) N)).le).1 ?_
      rw [norm_mul, norm_div, e1, w1, div_one, mul_one, norm_real, Real.norm_of_nonneg r0.le, hN] at nm
      rw [nm, mul_pow, ← zpow_natCast (_ ^ N), ← _root_.zpow_mul, mul_comm N, _root_.zpow_mul, zpow_natCast, norm_qs_half_sq, _root_.inv_zpow']
    let Gd := fun c : GLv v f.n → ℂ => ∃ F F', IsQuotient μ (Local.lr (FunctorialLifts₂.sat f) v) Φ c F ∧ IsQuotient μ ((Local.lr (FunctorialLifts₂.sat f) v).map conj) (transform μ Φ) (fun h => c h⁻¹) F' ∧
      ∀ s : ℂ, F' (1 - s) = overSelfDual μ D f.n * w * ((q v ^ a * ‖pv v D.val‖ ^ f.n : ℝ) : ℂ) ^ (1 / 2 - s) * F s
    have gadd : ∀ {c c'}, Gd c → Gd c' → Gd (c + c') := fun ⟨F, F', a1, a2, a3⟩ ⟨G, G', b1, b2, b3⟩ =>
      ⟨_, _, (Q μ _ _ _ _ a1).add _ _ b1, (Q μ _ _ _ _ a2).add _ _ b2, fun s => by rw [Pi.add_apply, Pi.add_apply, a3, b3, mul_add]⟩
    have gsm : ∀ (z : ℂ) {c}, Gd c → Gd (z • c) := fun z c ⟨F, F', a1, a2, a3⟩ =>
      ⟨_, _, ((Q μ _ _ _ _ a1).smul z).1, ((Q μ _ _ _ _ a2).smul z).1, fun s => by rw [Pi.smul_apply, Pi.smul_apply, a3, smul_eq_mul, smul_eq_mul]; ring⟩
    have sr : ∀ (z : ℂ) x y, b.inner y (z • x) = z * b.inner y x := fun z x y => by rw [← b.conj_inner_symm, b.smul_left, map_mul, conj_conj, b.conj_inner_symm]
    have ar : ∀ x x' y, b.inner y (x + x') = b.inner y x + b.inner y x' := fun x x' y => by rw [← b.conj_inner_symm, b.add_left, map_add, b.conj_inner_symm, b.conj_inner_symm]
    have g1 : ∀ x, x ≠ 0 → Gd (coef f π i x x) := fun x hx => by
      have hc := (A.mem _).2 ⟨x, x, rfl⟩
      obtain ⟨F, hF⟩ := (fac.2 μ).1 Φ hΦ _ hc
      obtain ⟨G, hG⟩ := (fac.2 μ).1 _ hΦ' _ hc
      have m : π (-1) x = e • x := M.inj (_root_.funext fun g => by rw [hπ.comm, he _ (hπ.cl x hx), map_smul]; rfl)
      have k := (Q μ _ _ _ _ ((Q μ _ _ _ _ ((Q μ _ _ _ _ hG).move (-1) 0 (by simp [det_neg]))).smul e).1).bar
      refine ⟨F, _, hF, by
        convert k using 1
        · funext y
          rw [(h4 v μ f.n D t hD t0 t1).flat]
          simp
        · funext h
          rw [A.inv, Pi.star_apply, Pi.smul_apply, coef, coef, ← hb, ← hb, map_mul, Module.End.mul_apply, m, map_smul, sr, smul_eq_mul, ← mul_assoc, ← sq, e2, one_mul]
          rfl, fun s => ?_⟩
      have h := dg x hx Φ hΦ F G hF hG s
      have x0 := zpow_ne_zero N (residueCpow_ne_zero (v := v) s)
      have x1 := zpow_ne_zero N u0
      have k1 := ofReal_ne_zero.2 k0.ne'
      have sp : qs v (s - 1 / 2) = qs v s / qs v (1 / 2) := by rw [residueCpow_eq_exp, residueCpow_eq_exp, residueCpow_eq_exp, ← exp_sub]; congr 1; ring
      rw [hr, hN, _root_.zpow_neg, ofReal_mul, ofReal_zpow, ur] at h
      simp only [Pi.smul_apply, zpow_zero, one_mul, smul_eq_mul, map_mul, ec, map_sub, map_one]
      rw [pw D hD, sp, div_zpow]
      field_simp at h ⊢
      linear_combination -h
    have g2 : ∀ x, Gd (coef f π i x x) := fun x => by
      by_cases hx : x = 0
      · obtain ⟨x', hx'⟩ := ne hπ.irr
        convert gsm 0 (g1 x' hx') using 1
        funext h
        rw [hx, coef, ← hb, map_zero, ← zero_smul ℂ (0 : V), sr]
        simp
      · exact g1 x hx
    change Gd _
    convert gsm (1 / 4) (gadd (gadd (gsm 1 (g2 (x + (1 : ℂ) • y))) (gsm (-1) (g2 (x + (-1 : ℂ) • y)))) (gadd (gsm I (g2 (x + I • y))) (gsm (-I) (g2 (x + (-I) • y))))) using 1
    funext h
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, coef, ← hb]
    simp only [map_add, map_smul, ar, sr, b.add_left, b.smul_left, map_neg, map_one, conj_I]
    linear_combination (1 / 2 * (b.inner y (π h x) - b.inner x (π h y))) * I_sq
  refine fun a' w' => ⟨fun h => ?_, fun h => by cases h; exact main⟩
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  have key : ∀ s, w' * qs v (s - 1 / 2) ^ (a' + f.n * d v) = w * qs v (s - 1 / 2) ^ (a + f.n * d v) := fun s => by
    by_contra ne
    have : laurent v ≤ LinearMap.ker (LinearMap.proj s : (ℂ → ℂ) →ₗ[ℂ] ℂ) := by
      rw [← (fac.2 μ).2, Submodule.span_le]
      rintro F ⟨Φ, hΦ, c, hc, hF⟩
      obtain ⟨G, G', a1, a2, a3⟩ := h μ D hD Φ hΦ c hc
      obtain ⟨H, H', b1, b2, b3⟩ := main μ D hD Φ hΦ c hc
      obtain rfl := (Q μ _ _ _ _ hF).uniq _ a1
      obtain rfl := (Q μ _ _ _ _ hF).uniq _ b1
      obtain rfl := (Q μ _ _ _ _ a2).uniq _ b2
      have := (a3 s).symm.trans (b3 s)
      rw [pw D hD, pw D hD, mul_assoc _ w', mul_assoc _ w] at this
      exact (mul_eq_mul_right_iff.1 this).resolve_left fun z => ne (mul_left_cancel₀ (ofReal_ne_zero.2 (kpos μ D f.n).ne') z)
    simpa using this (Submodule.subset_span ⟨0, rfl⟩)
  obtain rfl : w' = w := by simpa [qs] using key (1 / 2)
  have := mul_left_cancel₀ w0 (key (-1 / 2))
  rw [qs, show -(-1 / 2 - 1 / 2 : ℂ) = 1 by ring, cpow_one, ← ofReal_zpow, ← ofReal_zpow, ofReal_inj] at this
  rw [add_right_cancel (zpow_right_injective₀ qp (q1 v).ne' this)]

end GeneralLinearForms.GodementJacquetLocalFactors
