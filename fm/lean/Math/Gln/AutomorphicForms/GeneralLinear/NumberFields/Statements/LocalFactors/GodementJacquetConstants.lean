import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.ConductorRootNumber
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.LocalFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Forms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.UOperatorEigenvalues

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Newforms2.NewformLocalConstants
variable {K : Type} [Field K] [NumberField K]
section
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.Loc
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction
variable [AdeleTopologyProperties K] {v : Pl K} {f : RamanujanSelberg.Form K} {β : Multiset ℂ} {a : ℤ} {w : ℂ}

theorem gam (E : Newforms.Equation v f β a w) (hf : Eigen f) {e d} (he : EpsilonFactors₂.Sgn v f e) (hd : EpsilonFactors₂.Dif d) : lr (FunctorialLifts₂.sat f) v = β ∧ EpsilonFactors₂.Gam v f β (-a - f.n * d v) (e / w) := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨φ, hφ⟩ := s_LocalZetaFunction_eigenformClassNonempty K f hf
  have G : EpsilonFactors₂.Gam v f β (-a - f.n * d v) (e / w) := fun μ _ c P Q hG hR =>
    let ⟨r, hr, h⟩ := E.2.2 μ D hD
    ⟨r, hr, neg_add' a _ ▸ (neg_iff hG hR hφ (n0 E.2.1) he).1 ((eventually_localEquation_iff (hd D hD v)).1 (h φ hφ))⟩
  refine ⟨?_, G⟩
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨c, P, Q, -, -, -, hG, -⟩ := s_SelbergMembership_St_loc K v μ f hf
  obtain ⟨o, ho⟩ := s_WhittakerRays_St_o0 K v f hf
  obtain ⟨P', Q', σ, hP, hQ, o', hS⟩ := s_LocalZetaFunction_seriesQuotientWithOrders K v μ f o c φ hφ ho hG
  obtain ⟨r, -, h⟩ := G μ c P' Q' hG ⟨hQ, σ, hS⟩
  exact GodementJacquetLocalFactors.Roots.of_poles hf ho (EpsilonFactors₂.Loc.Rel.poles h hP E.1 o')

theorem iwahori (E : Newforms.Equation v f β a w) (α : List ℂ) (D) (d : ℕ) (hα : HasIwahoriExponents v f α) (hD : IsDif D) (hd : ‖pv v D.val‖ = q v ^ d) : a = f.n - β.card ∧
    ∃ r > (0 : ℝ), w = r * α.prod ^ d * (α.map (-·)).prod / (β.map (-·)).prod := by
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨ξ, F, hE⟩ := s_IwahoriForms_St_ell K v f α hα
  have hf : Eigen f := hE.cl.2.1.mono fun _ ⟨a, h, _⟩ => ⟨a, h⟩
  obtain ⟨c, P, Q, -, -, -, hG, ⟨hQ, σ, hσ⟩, -⟩ := s_SelbergMembership_St_loc K v μ f hf
  obtain ⟨d', hd', -⟩ := dif (K := K)
  obtain rfl : d = d' v := pow_right_injective₀ (one_pos.trans (q1 v)) (q1 v).ne' (hd.symm.trans (hd' D hD v))
  obtain ⟨e, -, he⟩ := sgn v hf
  obtain ⟨g, hg : ξ g ≠ 0⟩ := Function.ne_iff.1 hE.cl.1.ne
  obtain rfl : e = 1 := mul_right_cancel₀ hg (by rw [← he ξ hE.cl, one_mul, hE.iw _ ⟨-1, Units.ext ((map_neg (RingHom.mapMatrix _) 1).trans (congrArg _ (map_one _)))⟩ fun a b h => by simp [one_apply_ne h.ne']])
  obtain ⟨r, r0, hr⟩ := (gam E hf he hd').2 μ c P Q hG ⟨hQ, σ, hσ⟩
  obtain ⟨ϖ, hϖ⟩ := Proofs₂.WhittakerRayIdentity.exUnif v
  have t1 : ‖ϖ.val‖ < 1 := ((((adelic_analysis_basis_statement K).nrm v _).2.1 1).1 hϖ).trans_lt (zpow_lt_one_of_neg₀ (q1 v) (by omega))
  have hI : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v f.n ϖ.val, ∀ a b : Fin f.n, b < a → Valued.v (κ.val a b) < 1 := fun κ hκ a b h =>
    Valued.toNormedField.norm_lt_one_iff.1 (lt_of_le_of_lt (by simpa [one_apply_ne h.ne'] using hκ.2 a b) t1)
  have hLF : HasLevelAlong v (MonoidHom.id _) ϖ.val F := fun κ hκ => hE.rt κ hκ.1 (hI κ hκ)
  have χ := chr (v := v) hD
  rw [hd, ← zpow_natCast, ← neg_neg (d' v : ℤ)] at χ
  obtain ⟨R, ⟨h1, t, τ, t0, h⟩, R0⟩ := (((hG.2 ξ hE.cl).and (psI μ χ hα.1 hα.2.1 ϖ.ne_zero t1 hE.ind hLF)).and (eventually_gt_atTop 0)).exists
  have hIo : ∀ e : ℤ, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) F 1 = c e * F 1 := fun e => by
    obtain ⟨m, -, hm⟩ := s_LocalZetaFunction_truncatedOperatorFiniteSum K v f.n μ ϖ e ϖ.ne_zero (TruncatedTraceCharacter₂ v f.n R) (s_LocalZetaFunction_St_ball K v f.n _ _ ϖ R χ t1.le R0).1
    have hr := hE.rel (m - .single 1 (c e)) fun g => by
      rw [Finsupp.sum_sub_index (fun x a b => by ring), Finsupp.sum_single_index (by ring), ← hm _ (finitePlaceEmbedding v) ξ (fun κ hκ => hE.iw κ hκ.1 (hI κ hκ)) g, h1 e g, map_one, mul_one, sub_self]
    rw [Finsupp.sum_sub_index (fun x a b => by ring), Finsupp.sum_single_index (by ring), sub_eq_zero] at hr
    rw [hm _ (MonoidHom.id _) F hLF 1, ← hr]
    simp
  have k : ∀ X ≠ 0, P.eval X * eulerFactorPolynomial α X = t * α.prod ^ (-d' v : ℤ) * X ^ (-d' v * f.n : ℤ) * Q.eval X * eulerFactorPolynomial ((α : Multiset ℂ).map (·⁻¹)) ((q v : ℂ)⁻¹ * X⁻¹) := by
    refine eq_of_eq_on_residueCpow (v := v) (fun X _ => P.differentiableAt.mul (eul_diff _ X)) (fun X hX => (((differentiableAt_zpow.2 (.inl hX)).const_mul _).mul Q.differentiableAt).mul
      ((eul_diff _ _).comp X ((differentiableAt_inv hX).const_mul _))) fun s (hs : max σ τ < _) => ?_
    obtain ⟨n, h⟩ := h s (max_lt_iff.1 hs).2
    have i := ((hσ s (max_lt_iff.1 hs).1).mul_right (F 1)).unique (by simpa only [hIo, mul_assoc] using h.mul_left (Q.eval (qs v s)))
    have j := Proofs₂.WhittakerRayIdentity.prod_div α (fun z => 1 - (q v * z * qs v s)⁻¹) (fun z => 1 - z * qs v s) fun z m e => by simpa [← sub_eq_zero.1 e] using n z m
    simp only [← mul_assoc] at i
    simp only [mul_right_cancel₀ hE.ne i, eulerFactorPolynomial, Multiset.map_coe, Multiset.prod_coe, List.map_map, Function.comp_def, ← mul_inv, mul_left_comm _ (q v : ℂ)]
    simp only [← mul_assoc (q v : ℂ), ← j]
    ring
  obtain ⟨b, w1, -⟩ := E
  have w0 := n0 w1
  have a0 : ∀ z ∈ (α : Multiset ℂ), z ≠ 0 := fun z m e => hα.2.1 (e ▸ m)
  have p : ∀ {β : Multiset ℂ}, (∀ z ∈ β, z ≠ 0) → (β.map (-·)).prod ≠ 0 := fun h => by simpa using fun m => h 0 m rfl
  have b0 := fun z m => (b z m).1
  have A0 := List.prod_ne_zero hα.2.1
  have r1 := ofReal_ne_zero.2 r0.ne'
  have t2 := ofReal_ne_zero.2 t0.ne'
  have l := fun β γ : Multiset ℂ => (eul_lim β (q v : ℂ)⁻¹).mul (eul_lim (γ.map (·⁻¹)) 1)
  rw [one_mul] at l
  obtain ⟨e1, e2⟩ := lead (j := -a - f.n * d' v + f.n) (j' := -d' v * f.n + β.card) (mul_ne_zero (mul_ne_zero r1 (one_div_ne_zero w0)) (p a0))
    (mul_ne_zero (mul_ne_zero t2 (zpow_ne_zero (-d' v) A0)) (p b0)) (l (β.map conj) α) (l ((α : Multiset ℂ).map (·⁻¹)) β) hQ fun X hX => by
      have i := eul_inv a0 hX
      rw [Multiset.coe_card, hα.1] at i
      have := (congrArg (· * eulerFactorPolynomial α X) (hr X hX)).symm.trans ((mul_right_comm ..).trans (congrArg (· * eulerFactorPolynomial β X) (k X hX)))
      simp only [i, eul_inv b0 hX, eul'_eq] at this
      rw [zpow_add₀ hX, zpow_add₀ hX, zpow_natCast, zpow_natCast]
      linear_combination this
  refine ⟨by linarith, r / t, div_pos r0 t0, ?_⟩
  have := p b0
  rw [_root_.zpow_neg, zpow_natCast, Multiset.map_coe, Multiset.prod_coe] at e2
  push_cast
  field_simp at e2 ⊢
  linear_combination -e2
end
end GeneralLinearForms.MainStatements₂.Newforms2.NewformLocalConstants

namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
open GeneralLinearForms.EpsilonFactors₂ (eul')
open GeneralLinearForms.EpsilonFactors₂.Loc
open Diag

theorem epsilon_free {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {f : Form K} {v : Pl K} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv v f.n) V} {i}
    (hπ : IsComponent f π i) {a w} (E : Newforms.Equation v f (Local.lr (FunctorialLifts₂.sat f) v) a w) :
    ∀ a' w', IsEpsilon (coeffs π) (Local.lr (FunctorialLifts₂.sat f) v) a' w' ↔ (a', w') = (a, w) := by
  have h3 := s_quotient K (s_laurent K)
  have h4 := s_fourier K
  have h5 := s_model K
  have h6 := s_coeffs K h5
  have h8 := s_roots K
  have h9 := factor K
  have h10 := s_diagonal K (s_laurent K) (s_series K (s_laurent K)) h3 h4 h5 h6 h8 h9
  obtain ⟨hf, M⟩ := h5 f v V π i hπ
  have A := h6 f v V π i hπ
  have fac := (h9.2 f v V π i hπ).factor
  have w1 : ‖w‖ = 1 := E.2.1
  have w0 := n0 w1
  obtain ⟨d, hd, -⟩ := dif (K := K)
  obtain ⟨e, e2, he⟩ := sgn v hf
  have gam := (MainStatements₂.Newforms2.NewformLocalConstants.gam E hf he hd).2
  have dia := h10 f v V π i hπ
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

namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SymmetricFunctions GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.LocalZetaIntegral

theorem eigenU_free {K : Type} [Field K] [NumberField K] [IsTotallyReal K] : EigenvaluesOfU K := fun f S a v c hn hf fx hU => or_iff_not_imp_left.2 fun c0 => by
  have := s_Ra_adelesLocallyCompact K
  have ev := S.eventually_cofinite_notMem.mono hf
  have e : Eigen f := ev.mono fun _ h => ⟨_, h⟩
  obtain ⟨φ, cl, rel, -, u⟩ := s_RecurrencesAndSeparation_St_lvl K v f e hU.1
  have fx' : IsFixedByDiagonalUnits v φ := fun t ht g => by
    have a : ∀ F : G K f.n → ℂ, act (Finsupp.single (finitePlaceEmbedding v (blockScalarDiagonal 1 t)) 1 - Finsupp.single 1 1) F = fun g => F (g * finitePlaceEmbedding v (blockScalarDiagonal 1 t)) - F g := fun F => funext fun g => by
      rw [act, Finsupp.sum_sub_index (by simp [sub_mul])]; simp
    refine sub_eq_zero.1 (congrFun ((a φ).symm.trans (rel _ (fun y hy => ?_) ((a _).trans (funext fun g => sub_eq_zero.2 (fx t ht g))))) g)
    rcases Finset.mem_union.1 (Finsupp.support_sub hy) with h | h <;> rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    exacts [on_jFin (adelicAnalysis_aux_three_holds K _) v _, ⟨map_one _, fun _ _ => map_one _⟩]
  have r : Ray v f c := by
    obtain ⟨n, h, φ₀, h₀⟩ := f
    obtain rfl : n = 1 + 1 := hn
    exact ray cl fx' (u _ _ hU) c0
  obtain ⟨o, β, ho, po, -⟩ := LocalInverseRoots.form (v := v) e
  rw [LocalInverseRoots.eq (γ := a) (v := v) (β := β) ⟨⟨1, fun _ => f, 0⟩, fun _ => o, ⟨fun _ => rfl, ev.mono fun w h => ⟨fun _ => a w, fun _ => h, by simp⟩⟩, fun _ => ho, by simpa using po⟩]
  have hq : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
  have h1 := s_WhittakerRays_St_half K v f c r
  have h2 := ((s_WhittakerRays_St_o1 K v f o e ho c c0).1).2 r
  rw [ht, div_lt_iff₀ (Real.log_pos hq)] at h1
  have := po c
  rw [ite_eq_left ⟨c0, (Real.log_lt_log_iff (by positivity) (by linarith)).1 (by rw [Real.log_pow]; push_cast; linarith)⟩] at this
  exact Multiset.count_pos.1 (by omega)
end GeneralLinearForms.MainTheorems₃.MaassForms₂
