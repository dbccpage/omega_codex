import Gln.Functoriality.SmallRank.LFunctions.GammaStability.HoweVectors
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Local
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace BaseChangeAndInduction.S3
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m r : ℕ} {χ χ' : AddChar (Fv F v) Circle}
  {V V₀ V' V₀' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V₀'] [Module ℂ V₀'] {π : Representation ℂ (GG n v) V} {Λ : V →ₗ[ℂ] ℂ} {y : V}
  {ξ : Matrix (Fin n) (Fin n) (Fv F v)}
variable {ω ω' μ : (Fv F v)ˣ →* ℂˣ} {ψ : AddChar (Fv F v) Circle} {γ : (Fv F v)ˣ} {k : ℕ}
theorem whittakerFunctional_invTranspose (w : IsWhittakerFunctionalGL π χ Λ) : IsWhittakerFunctionalGL (tρ π) χ⁻¹ (tΛ π Λ) := fun u hu y => by
  rw [tΛ, LinearMap.comp_apply, tρ_app, ← pi_mul, show Jn n _ * invTranspose u = starGL u * Jn n _ by
    rw [starGL_eq, mul_assoc _ (Jn n _), Jn_mul_self_eq_one, mul_one], pi_mul, w _ hu.star, superdiagonalSum_starGL hu, AddChar.inv_apply]; rfl
theorem hessenberg_conj_invTranspose {g : GG n v} {X} (h : Hess (cj g Xᵀ)) : Hess (cj (Jn n _ * invTranspose g) X) := by
  rw [matrixConj_mul₃, ← transpose_transpose X, conj_invT_transpose]; exact h.J
theorem addChar_finset_sum {ι : Type} (s : Finset ι) (f : ι → Fv F v) : (χ (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (χ (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, Circle.coe_mul, ih]
theorem mu_det (C : Ch χ r) (hμ : ∀ u : (Fv F v)ˣ, ‖u.val - 1‖ ≤ (qv v)⁻¹ ^ r → (μ u : ℂ) = χ (u.val - 1)) {κ : GG n v}
    (a : κ ∈ PrincipalCongruenceSubgroupGL v _ r) : (μ (GeneralLinearGroup.det κ) : ℂ) = ph χ 1 κ := by
  obtain ⟨u, b, p1, p2, p3, p4, rfl⟩ := exists_iwahori_factorization_congruence C.r0 a
  have e : ∀ i, ‖b.val i i - 1‖ ≤ (qv v)⁻¹ ^ r := fun i => by simpa using p3.1 i i
  have z : ∀ i, b.val i i ≠ 0 := fun i c => by
    have := e i
    rw [c, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt (pow_lt_one₀ (inv_residueCard_pos₂ v).le (inv_residueCard_lt_one₂ v) C.r0.ne')
  have d : GeneralLinearGroup.det (u * b) = ∏ i, Units.mk0 _ (z i) := Units.ext (by
    rw [GeneralLinearGroup.val_det_apply, Units.val_mul, det_mul, p1.det, one_mul,
      det_of_isLowerTriangular _ fun i j (l : i < j) => p4 i j l, Units.coe_prod]; rfl)
  have : ph χ 1 u = 1 := by
    rw [ph, Matrix.one_mul, trace, Finset.sum_eq_zero fun i _ => by rw [diag_apply, Matrix.sub_apply, p1 i i le_rfl, sub_self]]
    simp
  rw [congruenceChar_mul C IsIntegralMatrix₃.one p2 p3, this, one_mul, d, map_prod, Units.coe_prod, ph, Matrix.one_mul, trace, addChar_finset_sum]
  exact Finset.prod_congr rfl fun i _ => (hμ (Units.mk0 _ (z i)) (e i)).trans (by
    rw [diag_apply, Matrix.sub_apply, one_apply_eq, Units.val_mk0])
section
variable {π : Representation ℂ (GG (m + 1) v) V} {π₀ : Representation ℂ (GG (m + 1) v) V₀}
  {ρ : Representation ℂ (GG m v) V'} {ρ₀ : Representation ℂ (GG m v) V₀'} {Λ₀ : V₀ →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
  {Λ₀' : V₀' →ₗ[ℂ] ℂ} {y₀ : V₀} {y' : V'} {y₀' : V₀'}
theorem core (C : Ch χ r) (m0 : 0 < m) (H : IsHoweVector π χ r ω Λ y) (H₀ : IsHoweVector π₀ χ r ω Λ₀ y₀) (H' : IsHoweVector ρ χ⁻¹ r ω' Λ' y')
    (H₀' : IsHoweVector ρ₀ χ⁻¹ r ω' Λ₀' y₀') (hμ : ∀ u : (Fv F v)ˣ, ‖u.val - 1‖ ≤ (qv v)⁻¹ ^ r → (μ u : ℂ) = χ (u.val - 1)) :
    ∃ (P : GG (m + 1) v) (a : ℂ), a ≠ 0 ∧
    (∀ g, Λ (π (emb m.le_succ g) (π P y)) * Λ' (ρ g y') = Λ₀ (π₀ (emb m.le_succ g) (π₀ P y₀)) * Λ₀' (ρ₀ g y₀')) ∧
    (∀ g, tΛ π Λ (tρ π (emb m.le_succ g) (π P y)) * tΛ ρ Λ' (tρ ρ g y') =
      tΛ π₀ Λ₀ (tρ π₀ (emb m.le_succ g) (π₀ P y₀)) * tΛ ρ₀ Λ₀' (tρ ρ₀ g y₀')) ∧ Λ (π P y) * Λ' y' = a ∧
    ∀ g, Λ (π (emb m.le_succ g) (π P y)) = 0 ∨ ‖g.val.det‖ = 1 ∧
      μ (GeneralLinearGroup.det g) * Λ (π (emb m.le_succ g) (π P y)) * Λ' (ρ g y') = a := by
  obtain ⟨P, h, p1, p2, p3, p4, p5⟩ := univ v m
  have E := H.e.conj p2
  have E₀ := H₀.e.conj p2
  have hx := (hess_f (n := m + 1) (A := Fv F v)).cj p1
  have v1 : Λ (π P y) = χ (supA P.val) := by rw [H.w P p1, H.one, mul_one]
  refine ⟨P, χ (supA P.val), Circle.coe_ne_zero _, pair C hx m.lt_succ_self H.w H₀.w H'.w H₀'.w E E₀ H'.e H₀'.e
    (H.val H₀ m.succ_pos p2 hx) (H'.one.trans H₀'.one.symm), fun g => ?_, by rw [v1, H'.one, mul_one], fun g => ?_⟩
  · have ek := emb_K m.le_succ p3
    have p6 : Hess (cj h (fM m _)ᵀ) := by
      have := p5.bl.add_one
      rwa [bl_conj_emb, show ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) (Fv F v), bl Xᵀ = (bl X)ᵀ from fun X =>
        Matrix.ext fun i j => by rw [transpose_apply, upperLeftBlock_apply, upperLeftBlock_apply, transpose_apply], p4, transpose_sub,
        transpose_one, matrix_conj_sub_one, sub_add_cancel] at this
    have := pair C.inv p5 m.lt_succ_self (whittakerFunctional_invTranspose H.w) (whittakerFunctional_invTranspose H₀.w) (whittakerFunctional_invTranspose H'.w) (whittakerFunctional_invTranspose H₀'.w)
      ((E.equivariant_tilde C.r0).conj ek) ((E₀.equivariant_tilde C.r0).conj ek) ((H'.e.equivariant_tilde C.r0).conj p3) ((H₀'.e.equivariant_tilde C.r0).conj p3)
      (by
        have := H.val H₀ m.succ_pos (mul_mem (mul_mem Jn_mem_integralGL (invTranspose_mem_integralGL_of_mem ek)) p2) (by rw [matrixConj_mul₃]; exact hessenberg_conj_invTranspose p5)
        rw [pi_mul, pi_mul, pi_mul, pi_mul] at this; exact this)
      (by
        have := H'.val H₀' m0 (mul_mem Jn_mem_integralGL (invTranspose_mem_integralGL_of_mem p3)) (hessenberg_conj_invTranspose p6)
        rw [pi_mul, pi_mul] at this; exact this) (g * h⁻¹)
    simpa only [← pi_mul (π := tρ _), ← map_mul (MirabolicRankinSelberg.emb _), inv_mul_cancel_right] using this
  · refine or_iff_not_imp_left.2 fun z => ?_
    obtain ⟨u, κ, a, b, rfl⟩ := supp C H.w E hx m m.lt_succ_self g z
    have q := whittaker_apply_unipotent_mul_congruence H'.w H'.e le_rfl C.r0 a b
    rw [emb_self, emb_self] at q
    have e : ph χ (cj P (fM _ _)) (emb m.le_succ κ) * ph χ 1 κ = ph χ (fM _ _) κ := by
      rw [ph, tr_emb, p4, ph, ph, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← trace_add, ← Matrix.add_mul,
        sub_add_cancel]
    refine ⟨by rw [Units.val_mul, det_mul, a.det, one_mul, norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ _ b)], ?_⟩
    rw [whittaker_apply_unipotent_mul_congruence H.w E _ C.r0 a b, q, v1, H'.one, map_mul, show GeneralLinearGroup.det u = 1 from Units.ext a.det, one_mul,
      mu_det C hμ b, congruenceChar_inv, ← e, AddChar.inv_apply', Circle.coe_inv]
    have := congruenceChar_ne_zero (χ := χ) (ξ := 1) κ
    have := congruenceChar_ne_zero (χ := χ) (ξ := cj P (fM _ _)) (emb m.le_succ κ)
    have := Circle.coe_ne_zero (χ (supA u.val))
    field_simp
end
theorem emb_diagPow : emb m.le_succ (dC m m γ) = dC (m + 1) m γ := Units.ext (Matrix.ext fun a b => by
  rw [emb_val, upperLeftEmbedMatrix_apply]
  have := a.2
  simp only [dC, diagonalGL_val, diagonal_apply, one_apply, Fin.ext_iff]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rw [show (a.val : ℤ) - m = 0 by omega]; rfl
  · rfl)
theorem invTranspose_diagPow (a) : invTranspose (dC n a γ) = (dC n a γ)⁻¹ := Units.ext (diagonal_transpose _)
theorem dC_mul_Jn (a) : dC n a γ * Jn n _ = GeneralLinearGroup.scalar _ (γ ^ ((n : ℤ) - 1 - 2 * a)) * Jn n _ * (dC n a γ)⁻¹ :=
  Units.ext (Matrix.ext fun i j => by
    have := i.2
    rw [dC, ← diagonalGL_inv₃]
    simp only [Units.val_mul, diagonalGL_val, diagonal_mul, mul_diagonal, GeneralLinearGroup.scalar, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, scalar_apply, Jn_val, Pi.inv_apply]
    split_ifs with e
    · rw [mul_one, mul_one, ← Units.val_mul, ← _root_.zpow_sub, e, Fin.val_rev]; congr 2; omega
    · simp)
theorem tilde_functional_cd_dC (cc : ∀ z, π (GeneralLinearGroup.scalar _ z) = (ω z : ℂ) • 1) (a) (g y) :
    tΛ (cd π (dC n a γ)) Λ (tρ (cd π (dC n a γ)) g y) =
      ω (γ ^ ((n : ℤ) - 1 - 2 * a)) * tΛ π Λ (tρ π (dC n a γ * g * dC n a γ) y) := by
  simp only [tΛ, LinearMap.comp_apply, tρ_app, conjRep_apply₃, ← pi_mul, inverseTranspose_mul₃, invTranspose_diagPow]
  rw [dC_mul_Jn, show ∀ s J d h : GG n v, s * J * d⁻¹ * d⁻¹ * (d * h * d⁻¹) =
    s * (J * (d⁻¹ * h * d⁻¹)) from fun _ _ _ _ => by group, pi_mul, cc]; simp
end BaseChangeAndInduction.S3
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.S3
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg
open AutomorphicComparison (Rp)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m r k : ℕ} {ψ : AddChar (Fv F v) Circle}
theorem cod_poly {P : Polynomial ℂ} (h : P ≠ 0) (a b : ℂ) (b0 : b ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, P.eval (Xs v (a + b * s)) ≠ 0 := by
  obtain ⟨s, hs⟩ := (poly_ev (v := v) h).exists
  have d : Differentiable ℂ fun s => P.eval (Xs v (a + b * s)) := P.differentiable.comp
    (Differentiable.const_cpow (by fun_prop) (.inl qc0))
  exact (d.differentiableOn.analyticOnNhd isOpen_univ).preimage_zero_mem_codiscrete (x := (s - a) / b)
    (by rwa [mul_div_cancel₀ _ b0, add_sub_cancel])
theorem ne0 {P : Polynomial ℂ} (h : P.eval 0 = 1) : P ≠ 0 := fun e => by simp [e] at h
theorem gam_spec {π : Rp (GG (m + 1) v)} {ρ : Rp (GG m v)} {Λ Λ'} (S : WhittakerFunctionalData π.π ψ Λ) (S' : WhittakerFunctionalData ρ.π ψ⁻¹ Λ') (m0 : 0 < m) (x) :
    ∃ (P Pd : Polynomial ℂ) (e e' : ℂ → ℂ), P ≠ 0 ∧ Pd ≠ 0 ∧ (∀ c, c = (((m + 1 : ℕ) : ℂ) - m) / 2 →
      Quot v P (QuotientZetaIntegral c (f0 π.π Λ ρ.π Λ' m.le_succ x)) e ∧
      Quot v Pd (QuotientZetaIntegral c (f0 (tρ π.π) (tΛ π.π Λ) (tρ ρ.π) (tΛ ρ.π Λ') m.le_succ x)) e') ∧ ∀ s, Pd.eval (Xs v (1 - s)) ≠ 0 →
      e' (1 - s) * P.eval (Xs v s) = centralCharacterNegOne ρ ^ m * rankinSelbergGammaFactor π ρ ψ s * e s * Pd.eval (Xs v (1 - s)) := by
  obtain ⟨P, Pd, ε, L⟩ := le_lt S S' m.lt_succ_self m0
  have := Classical.epsilon_spec (p := fun t : Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ) => HasPairLAndEpsilonFactors π ρ ψ t.1 t.2.1 t.2.2)
    ⟨(P, Pd, ε), .inl ⟨m.lt_succ_self, L⟩⟩
  unfold rankinSelbergGammaFactor
  generalize Classical.epsilon (α := Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ)) _ = t at this ⊢
  rcases this with ⟨-, G, Gd, fe⟩ | ⟨l, -⟩ | ⟨l, -⟩
  rotate_left; omega; omega
  have w := S.wh.2 ⟨x.1, rfl⟩
  have w' := S'.wh.2 ⟨x.2, rfl⟩
  obtain ⟨e, he⟩ := G.2.1 _ ⟨_, w, _, w', rfl⟩
  obtain ⟨e', he'⟩ := Gd.2.1 _ ⟨_, w, _, w', rfl⟩
  have := fe _ w _ w' e e' he (by
    rw [show m + 1 - m - 1 = 0 by omega, show partialLongWeylElement₂ (m + 1) m v = 1 from toGL_eq (Matrix.ext fun a b => by
      have := a.2; have := b.2
      simp only [Units.val_one, one_apply, of_apply, Fin.ext_iff]; split_ifs <;> first | omega | rfl),
      show ∀ W, rt (1 : GG (m + 1) v) W = (W : _ → ℂ) from fun W => funext fun g => by simp [rt]]
    exact he')
  rw [tilde_Wf, tilde_Wf, psi_zero_eq_quotientZetaIntegral ψ m.le_succ] at he'
  rw [psi_zero_eq_quotientZetaIntegral ψ m.le_succ] at he
  refine ⟨_, _, e, e', ne0 G.1, ne0 Gd.1, fun c hc => hc ▸ ⟨he, he'⟩, fun s z => ?_⟩
  rw [this s]
  simp only [evq, Xs, Nat.add_sub_cancel] at z ⊢
  field_simp
theorem gam_eq {π π₀ : Rp (GG (m + 1) v)} {ρ ρ₀ : Rp (GG m v)} {Λ Λ' Λ₀ Λ₀'} (S : WhittakerFunctionalData π.π ψ Λ) (S' : WhittakerFunctionalData ρ.π ψ⁻¹ Λ')
    (S₀ : WhittakerFunctionalData π₀.π ψ Λ₀) (S₀' : WhittakerFunctionalData ρ₀.π ψ⁻¹ Λ₀') (m0 : 0 < m) (sg : centralCharacterNegOne ρ = centralCharacterNegOne ρ₀) {x x₀}
    (h1 : f0 π.π Λ ρ.π Λ' m.le_succ x = f0 π₀.π Λ₀ ρ₀.π Λ₀' m.le_succ x₀)
    (h2 : f0 (tρ π.π) (tΛ π.π Λ) (tρ ρ.π) (tΛ ρ.π Λ') m.le_succ x =
      f0 (tρ π₀.π) (tΛ π₀.π Λ₀) (tρ ρ₀.π) (tΛ ρ₀.π Λ₀') m.le_succ x₀)
    (G : f0 π.π Λ ρ.π Λ' m.le_succ x 1 = 1 ∧ ∀ g, f0 π.π Λ ρ.π Λ' m.le_succ x g = 0 ∨
      f0 π.π Λ ρ.π Λ' m.le_succ x g = 1 ∧ ‖g.val.det‖ = 1) : MeromorphicEq (rankinSelbergGammaFactor π ρ ψ) (rankinSelbergGammaFactor π₀ ρ₀ ψ) := by
  obtain ⟨P, Pd, e, e', p1, p2, p3, p4⟩ := gam_spec S S' m0 x
  obtain ⟨Q, Qd, f, f', q1, q2, q3, q4⟩ := gam_spec S₀ S₀' m0 x₀
  obtain ⟨a, a0, ha⟩ := exists_Zt_eventually_const (convergent_f0 S S' m.lt_succ_self x) G ((((m + 1 : ℕ) : ℂ) - m) / 2)
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := (p3 _ rfl).imp quot_iff.1 quot_iff.1
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := (q3 _ rfl).imp quot_iff.1 quot_iff.1
  rw [← h1] at c2
  rw [← h2] at c4
  have e1 := La.ext b1 ((isLaurentPolynomialIn_const a).mul (isLaurentPolynomialIn_eval P)) ((b2.and ha).mono fun s h => by rw [h.1, h.2]; rfl)
  have e2 := La.ext c1 ((isLaurentPolynomialIn_const a).mul (isLaurentPolynomialIn_eval Q)) ((c2.and ha).mono fun s h => by rw [h.1, h.2]; rfl)
  have e3 := La.ext (b3.mul (isLaurentPolynomialIn_eval Qd)) (c3.mul (isLaurentPolynomialIn_eval Pd)) ((b4.and c4).mono fun s h => by
    rw [Pi.mul_apply, Pi.mul_apply, h.1, h.2]; ring)
  filter_upwards [cod_poly (v := v) p1 0 1 one_ne_zero, cod_poly (v := v) q1 0 1 one_ne_zero,
    cod_poly (v := v) p2 1 (-1) (by simp), cod_poly (v := v) q2 1 (-1) (by simp)] with s z1 z2 z3 z4
  rw [neg_one_mul, ← sub_eq_add_neg] at z3 z4
  rw [one_mul, zero_add] at z1 z2
  have k1 := p4 s z3
  have k2 := q4 s z4
  have k3 := congrFun e3 (1 - s)
  simp only [e1, e2, Pi.mul_apply, ← sg] at k1 k2 k3
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero m (MirabolicRankinSelberg.sgn_ne ⟨S'.s, S'.i⟩)) a0) z1) z2) z3) z4) ?_
  linear_combination (P.eval (Xs v s) * Q.eval (Xs v s)) * k3 - Q.eval (Xs v s) * Qd.eval (Xs v (1 - s)) * k1 +
    P.eval (Xs v s) * Pd.eval (Xs v (1 - s)) * k2
section
variable {π : Rp (GG (m + 1) v)} {ρ : Rp (GG m v)} {μ ω ω' : (Fv F v)ˣ →* ℂˣ} {γ : (Fv F v)ˣ} (Λ : π.Y →ₗ[ℂ] ℂ) (Λ' : ρ.Y →ₗ[ℂ] ℂ) (y : π.Y) (y' : ρ.Y)
  (a : ℂ) (g : GG m v)
theorem k1 : f0 (twC π (MonoidHom.comp μ GeneralLinearGroup.det)).π Λ ρ.π Λ' m.le_succ (a • y, y')
      (dC m m γ * g * (dC m m γ)⁻¹) = a * (μ (GeneralLinearGroup.det g) *
        (Λ (cd π.π (dC (m + 1) m γ) (MirabolicRankinSelberg.emb m.le_succ g) y) * Λ' (cd ρ.π (dC m m γ) g y'))) := by
  have : GeneralLinearGroup.det (MirabolicRankinSelberg.emb m.le_succ (dC m m γ * g * (dC m m γ)⁻¹)) = GeneralLinearGroup.det g := by
    rw [show ∀ h : GG m v, GeneralLinearGroup.det (MirabolicRankinSelberg.emb m.le_succ h) = GeneralLinearGroup.det h from
      fun h => Units.ext (emb_det _ h), map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  rw [conjRep_apply₃, conjRep_apply₃, ← emb_diagPow, ← map_inv, ← map_mul (MirabolicRankinSelberg.emb _), ← map_mul (MirabolicRankinSelberg.emb _), ← this]
  show Λ ((μ _ : ℂ) • π.π _ (a • y)) * Λ' (ρ.π _ y') = _
  simp only [map_smul, smul_eq_mul]; ring
theorem k2 (c : IsLocalCentralCharacter π ω) (c' : IsLocalCentralCharacter ρ ω') : ω (γ ^ (((m + 1 : ℕ) : ℤ) - 1 - 2 * m)) * ω' (γ ^ ((m : ℤ) - 1 - 2 * m)) *
    f0 (tρ (twC π (MonoidHom.comp μ GeneralLinearGroup.det)).π) (tΛ (twC π (MonoidHom.comp μ GeneralLinearGroup.det)).π Λ)
      (tρ ρ.π) (tΛ ρ.π Λ') m.le_succ (a • y, y') g =
    a * μ (GeneralLinearGroup.det (Jn (m + 1) _)) * μ (GeneralLinearGroup.det (invTranspose (MirabolicRankinSelberg.emb m.le_succ g))) *
      (tΛ (cd π.π (dC (m + 1) m γ)) Λ (tρ (cd π.π (dC (m + 1) m γ)) (MirabolicRankinSelberg.emb m.le_succ ((dC m m γ)⁻¹ * g * (dC m m γ)⁻¹)) y) *
      tΛ (cd ρ.π (dC m m γ)) Λ' (tρ (cd ρ.π (dC m m γ)) ((dC m m γ)⁻¹ * g * (dC m m γ)⁻¹) y')) := by
  rw [tilde_functional_cd_dC c, tilde_functional_cd_dC c', ← emb_diagPow, ← map_mul (MirabolicRankinSelberg.emb _), ← map_mul (MirabolicRankinSelberg.emb _), show ∀ d : GG m v,
    d * (d⁻¹ * g * d⁻¹) * d = g from fun d => by group]
  show _ * (Λ ((μ _ : ℂ) • π.π _ ((μ (GeneralLinearGroup.det (invTranspose (MirabolicRankinSelberg.emb m.le_succ g))) : ℂ) • π.π _ (a • y))) * Λ' (ρ.π _ (ρ.π _ y'))) =
    _ * (_ * Λ (π.π _ (π.π _ y)) * (_ * Λ' (ρ.π _ (ρ.π _ y'))))
  simp only [map_smul, smul_eq_mul]; ring
end
section
open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.H WithZero LocalCoefficients.Loc
variable {x : Pt} {ψ : AddChar x.K Circle} {n : ℕ} {γ : x.Kˣ}
theorem order_units_inv (a : x.Kˣ) : od a⁻¹ = -od a := by simpa using completion_ord_zpow a (-1)
theorem nq (y : x.K) (k : ℕ) : ‖y‖ ≤ (qv x.v)⁻¹ ^ k ↔ Valued.v y ≤ exp (-(k : ℤ)) := qn (v := x.v) k ▸ LocalCoefficients.Loc.k _ _
theorem hasConductorTwoMul_of_order_eq (g : GoodPsi x ψ) (r0 : 0 < r) (o : od γ = r + r + nPsi x ψ) : Ch (v := x.v) (ψ.mulShift (γ⁻¹).val) r := by
  refine ⟨r0, g.1.comp (continuous_const_mul _), fun y h => psi_one g (mul_le_exp (completion_valued_eq_exp_neg_ord₂ γ⁻¹).le
    ((nq y (r + r)).1 (pow_add (qv x.v)⁻¹ r r ▸ h)) (by rw [order_units_inv]; omega)), fun y h => ?_⟩
  by_contra c
  obtain ⟨z, a, b⟩ := psi_ne g
  rw [nq] at c
  have y0 : y ≠ 0 := fun e => c (by simp [e])
  have l : od (Units.mk0 y y0) < r := by
    have := completion_valued_eq_exp_neg_ord₂ (Units.mk0 y y0)
    rw [Units.val_mk0] at this
    rw [this, exp_le_exp] at c; omega
  have := h (z * (γ * (Units.mk0 y y0)⁻¹).val) ((nq _ _).2 (mul_le_exp a (completion_valued_eq_exp_neg_ord₂ _).le (by rw [completion_ord_mul, order_units_inv]; omega)))
  rw [AddChar.mulShift_apply, show (γ⁻¹).val * (z * (γ * (Units.mk0 y y0)⁻¹).val * y) = z by
    simp; field_simp] at this
  exact b (by rw [this]; rfl)
theorem howeVector_of_level {ρ : Rp (GG n x.v)} {ω} (g : GoodPsi x ψ) (G : ρ.Good) (L : Lvl ρ ψ k) (c : IsLocalCentralCharacter ρ ω)
    (C : Ch (v := x.v) (ψ.mulShift (γ⁻¹).val) r) (kr : k + 1 ≤ r) (hγ : (k + 1 : ℕ) ≤ od γ) (a) :
    ∃ Λ y, WhittakerFunctionalData ρ.π ψ Λ ∧ IsHoweVector (cd ρ.π (dC n a γ)) (ψ.mulShift (γ⁻¹).val) r ω Λ y := by
  obtain ⟨Λ, y, w, z, l⟩ := L
  obtain ⟨y1, H⟩ := howe (Λ := Λ) (y := (Λ y)⁻¹ • y) C G.1 w (by rw [map_smul]; exact inv_mul_cancel₀ z) c
    (fun κ h => by rw [map_smul, l κ fun i j => (nq _ (k + 1)).1 (h i j)]) kr
    ((nq _ _).2 ((completion_valued_eq_exp_neg_ord₂ γ).trans_le (exp_le_exp.2 (by omega)))) a
  exact ⟨Λ, y1, ⟨g.1, g.2, G.1, G.2, w, fun e => z (by simp [e])⟩, H⟩
theorem WS_twist_det {ρ : Rp (GG n x.v)} {Λ} (S : WhittakerFunctionalData ρ.π ψ Λ) {μ : Chr x} (c : Continuous μ) :
    WhittakerFunctionalData (twC ρ (μ.comp GeneralLinearGroup.det)).π ψ Λ :=
  have G := ZelevinskyClassification.good_charTwist (ρ := ρ) ⟨S.s, S.i⟩ c
  ⟨S.c, S.c1, G.1, G.2, fun u hu y => by
    show Λ ((μ (GeneralLinearGroup.det u) : ℂ) • ρ.π u y) = _
    rw [show GeneralLinearGroup.det u = 1 from Units.ext hu.det, map_one, Units.val_one, one_smul]
    exact S.w u hu y, S.ne⟩
end
end BaseChangeAndInduction.S3
namespace BaseChangeAndInduction
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg _root_.BaseChangeAndInduction.S3 WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.H WithZero LocalCoefficients.Loc
theorem st3 : GammaStabilityUniformLevel := fun x ψ m k g m0 => by
  refine ⟨max (2 * (k + 1)) (k + 1 - nPsi x ψ).toNat, fun μ cμ ⟨r, hr⟩ l π π₀ ρ ρ₀ ω ω' G G₀ G' G₀' L L₀ L' L₀' c c₀ c' c₀' => ?_⟩
  obtain ⟨γ, hγ⟩ := (ClassFieldsTheory.stab x ψ _ μ g (WeilGroupRankOne.psi.sd x ψ g).1 cμ (by omega)).1
  have o := LocalCoefficients.Stab.IsAdditiveLinearisation.od g hγ cμ (by omega)
  have C := hasConductorTwoMul_of_order_eq (r := r) g (by omega) (o.trans (by rw [hr]; push_cast; rfl))
  have i : (ψ.mulShift (γ⁻¹).val)⁻¹ = ψ⁻¹.mulShift (γ⁻¹).val := AddChar.ext _ _ fun y => by
    simp only [AddChar.inv_apply', AddChar.mulShift_apply]
  obtain ⟨Λ, y, S, H⟩ := howeVector_of_level g G L c C (by omega) (by omega) m
  obtain ⟨Λ₀, y₀, S₀, H₀⟩ := howeVector_of_level g G₀ L₀ c₀ C (by omega) (by omega) m
  obtain ⟨Λ', y', S', H'⟩ := howeVector_of_level (LocalCoefficients.Stab.good_inv g) G' L' c' (i ▸ C.inv) (by omega) (by omega) m
  obtain ⟨Λ₀', y₀', S₀', H₀'⟩ := howeVector_of_level (LocalCoefficients.Stab.good_inv g) G₀' L₀' c₀' (i ▸ C.inv) (by omega) (by omega) m
  obtain ⟨P, a, a0, h1, h2, h3, h4⟩ := core (μ := μ) C m0 H H₀ (i ▸ H') (i ▸ H₀') fun u hu => by
    rw [hγ u (sq_le.2 (((nq _ _).1 hu).trans (exp_le_exp.2 (by omega)))), AddChar.mulShift_apply, div_eq_inv_mul]; simp
  have := G'.2.1
  have := G₀'.2.1
  have sj : ∀ g : GG m x.v, ∃ h, g = dC m m γ * h * (dC m m γ)⁻¹ := fun g => ⟨(dC m m γ)⁻¹ * g * dC m m γ, by group⟩
  refine gam_eq (WS_twist_det S cμ) S' (WS_twist_det S₀ cμ) S₀' m0 ((Ld.sgn_eq (c' _)).trans (Ld.sgn_eq (c₀' _)).symm)
    (x := (a⁻¹ • cd π.π (dC _ m γ) P y, y')) (x₀ := (a⁻¹ • cd π₀.π (dC _ m γ) P y₀, y₀')) (funext fun g => ?_) (funext fun g => ?_)
    ⟨?_, fun g => ?_⟩
  · obtain ⟨h, rfl⟩ := sj g
    rw [k1, k1, h1]
  · exact mul_left_cancel₀ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
      ((k2 _ _ _ _ _ _ c c').trans ((congrArg _ (h2 _)).trans (k2 _ _ _ _ _ _ c₀ c₀').symm))
  · have := k1 (μ := μ) (γ := γ) Λ Λ' (cd π.π (dC (m + 1) m γ) P y) y' a⁻¹ 1
    simp only [mul_one, mul_inv_cancel, map_one, Units.val_one, one_mul, Module.End.one_apply, h3] at this
    rw [this, inv_mul_cancel₀ a0]
  · obtain ⟨h, rfl⟩ := sj g
    rw [k1]
    refine (h4 h).imp (fun z => by simp [z]) fun z => ⟨by rw [← mul_assoc (μ _ : ℂ), z.2, inv_mul_cancel₀ a0], ?_⟩
    rw [← GeneralLinearGroup.val_det_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact z.1
end BaseChangeAndInduction
end
end
