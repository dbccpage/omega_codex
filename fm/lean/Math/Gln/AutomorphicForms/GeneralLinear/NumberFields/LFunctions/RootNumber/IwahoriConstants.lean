import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.LocalEquationUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.IwahoriIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction
namespace Loc
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K}

theorem chr {D} (h : IsDif D) : LocalZetaFunction.Chr (fun x => psi (ev v x)) ‖pv v D.val‖ := by
  have d0 := (D.isUnit.map (pv v)).ne_zero
  have p := norm_pos_iff.2 d0
  have k : ∀ y, (∀ x, ‖x‖ ≤ 1 → psi (ev v (y * x)) = 1) ↔ ‖y‖ ≤ ‖pv v D.val‖ := fun y => by
    simpa only [Proofs₂.UnramifiedAdditiveCharacterProof.mul_ev (adelic_analysis_basis_statement K), ← mul_assoc, mul_div_cancel₀ _ d0, norm_div, div_le_one p] using h.2.2 v (y / pv v D.val)
  exact ⟨p, (s_LocalZetaFunction_St_chr K v).choose_spec.add, fun x hx => by simpa using (k x).2 hx 1 (by simp), fun x hx => by simpa using (k x).not.2 hx.not_ge⟩

theorem eul_inv {β : Multiset ℂ} (h : ∀ z ∈ β, z ≠ 0) {X : ℂ} (hX : X ≠ 0) : eulerFactorPolynomial β X = (β.map (-·)).prod * X ^ β.card * eulerFactorPolynomial (β.map (·⁻¹)) (1 * X⁻¹) := by
  rw [eulerFactorPolynomial, eulerFactorPolynomial, Multiset.map_map, ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
  exact congrArg _ (Multiset.map_congr rfl fun z m => by have := h z m; simp only [Function.comp]; field_simp; ring)

theorem iwahori (L : LocalDataRules K) : Iwahori K := fun f v α D d hα hD hd => by
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨ξ, F, hE⟩ := s_IwahoriForms_St_ell K v f α hα
  have hf : Eigen f := hE.cl.2.1.mono fun _ ⟨a, h, _⟩ => ⟨a, h⟩
  obtain ⟨c, P, Q, -, -, -, hG, ⟨hQ, σ, hσ⟩, -⟩ := s_SelbergMembership_St_loc K v μ f hf
  obtain ⟨d', hd', -⟩ := L.dif
  obtain rfl : d = d' v := pow_right_injective₀ (one_pos.trans (q1 v)) (q1 v).ne' (hd.symm.trans (hd' D hD v))
  obtain ⟨e, -, he⟩ := L.sgn f v hf
  obtain ⟨g, hg : ξ g ≠ 0⟩ := Function.ne_iff.1 hE.cl.1.ne
  obtain rfl : e = 1 := mul_right_cancel₀ hg (by rw [← he ξ hE.cl, one_mul, hE.iw _ ⟨-1, Units.ext ((map_neg (RingHom.mapMatrix _) 1).trans (congrArg _ (map_one _)))⟩ fun a b h => by simp [one_apply_ne h.ne']])
  obtain ⟨r, r0, hr⟩ := L.gam f v 1 d' hf he hd' μ c P Q hG ⟨hQ, σ, hσ⟩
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
  obtain ⟨b, w1, -⟩ := (L.loc f v hf _ (epsilonExponentAndRootNumber v f).1 (epsilonExponentAndRootNumber v f).2).2 ⟨rfl, rfl⟩
  have w0 := n0 w1
  have a0 : ∀ z ∈ (α : Multiset ℂ), z ≠ 0 := fun z m e => hα.2.1 (e ▸ m)
  have p : ∀ {β : Multiset ℂ}, (∀ z ∈ β, z ≠ 0) → (β.map (-·)).prod ≠ 0 := fun h => by simpa using fun m => h 0 m rfl
  have b0 := fun z m => (b z m).1
  have A0 := List.prod_ne_zero hα.2.1
  have r1 := ofReal_ne_zero.2 r0.ne'
  have t2 := ofReal_ne_zero.2 t0.ne'
  have l := fun β γ : Multiset ℂ => (eul_lim β (q v : ℂ)⁻¹).mul (eul_lim (γ.map (·⁻¹)) 1)
  rw [one_mul] at l
  obtain ⟨e1, e2⟩ := lead (j := -(epsilonExponentAndRootNumber v f).1 - f.n * d' v + f.n) (j' := -d' v * f.n + (lr (FunctorialLifts₂.sat f) v).card) (mul_ne_zero (mul_ne_zero r1 (one_div_ne_zero w0)) (p a0))
    (mul_ne_zero (mul_ne_zero t2 (zpow_ne_zero (-d' v) A0)) (p b0)) (l ((lr (FunctorialLifts₂.sat f) v).map conj) α) (l ((α : Multiset ℂ).map (·⁻¹)) (lr (FunctorialLifts₂.sat f) v)) hQ fun X hX => by
      have i := eul_inv a0 hX
      rw [Multiset.coe_card, hα.1] at i
      have := (congrArg (· * eulerFactorPolynomial α X) (hr X hX)).symm.trans ((mul_right_comm ..).trans (congrArg (· * eulerFactorPolynomial (lr (FunctorialLifts₂.sat f) v) X) (k X hX)))
      simp only [i, eul_inv b0 hX, eul'_eq] at this
      rw [zpow_add₀ hX, zpow_add₀ hX, zpow_natCast, zpow_natCast]
      linear_combination this
  refine ⟨by linarith, r / t, div_pos r0 t0, ?_⟩
  have := p b0
  rw [_root_.zpow_neg, zpow_natCast, Multiset.map_coe, Multiset.prod_coe] at e2
  push_cast
  field_simp at e2 ⊢
  linear_combination -e2

end Loc
open Loc

theorem iwahoriConstants_holds : IwahoriAndUnramifiedCases := fun K _ _ _ b L => ⟨iwahori L, fun f v a d hf h hd => by
  obtain ⟨α, hα, rfl⟩ := s_SphericalZetaIntegral_St_sphX K v f a hf h
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨e, r, r0, w⟩ := iwahori L f v α D _ hα hD (hd D hD v)
  have w1 : ‖(epsilonExponentAndRootNumber v f).2‖ = 1 := ((L.loc f v hf _ _ _).2 ⟨rfl, rfl⟩).2.1
  rw [(b.2.1.sat _ _ (has hf)).2 v α ⟨fun _ => α, fun _ => h, by simp⟩] at e w
  rw [Multiset.map_coe, Multiset.prod_coe, mul_div_cancel_right₀ _ (by simpa using hα.2.1)] at w
  have : ‖α.prod‖ = 1 := List.prod_induction (‖·‖ = 1) (fun x y hx hy => by rw [norm_mul, hx, hy, mul_one]) norm_one (b.1 f v _ h)
  obtain rfl : r = 1 := by simpa [w, this, abs_of_pos r0] using w1
  exact Prod.ext (by simp [e, hα.1]) (by simp [w]),
  let ⟨f, h⟩ := twists_and_conjugates_one_statement K; have := (numberFieldPlaces_residueCard_holds K).2.1; ⟨f, (h (Classical.arbitrary _)).1.symm, h⟩⟩

end GeneralLinearForms.EpsilonFactors₂
