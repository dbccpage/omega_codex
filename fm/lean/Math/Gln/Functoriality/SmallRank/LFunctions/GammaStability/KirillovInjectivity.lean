import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MaximalParabolic
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.LocalConverseTheorem
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.CasselmanShalika
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.S1
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {k m : ℕ} {ψ : AddChar (Fv F v) Circle}
theorem sh_lR (c : ℂ) : Tendsto (· + c) lR lR := fun S hS => by
  obtain ⟨x, h⟩ := ev_lR.1 (show ∀ᶠ s in lR, s ∈ S from hS)
  exact ev_lR.2 ⟨x - c.re, fun s a => h _ (by simp; linarith)⟩
theorem residueCardPow_add (s t : ℂ) : Xs v (s + t) = Xs v s * Xs v t := by
  rw [Xs, neg_add, Complex.cpow_add _ _ qc0]; rfl
theorem Xs_neg_eq_inv (s : ℂ) : Xs v (-s) = (Xs v s)⁻¹ := by rw [Xs, Complex.cpow_neg]; rfl
theorem coef {f : GG k v → ℂ} (h : Cv f) {c C : ℂ} {D : ℤ} (e : ∀ᶠ s in lR, QuotientZetaIntegral c f s = C * Xs v s ^ D) (N : ℤ) :
    cN f N = if N = D then C * Xs v c ^ D else 0 := by
  obtain ⟨L, _, _, _, hL⟩ := h.2.2
  have p : Sp L f := fun μ κ a => (hL μ κ a).1
  have := ser_zero (v := v) (b := fun N => cN f N - if N = D then C * Xs v c ^ D else 0) (L := min D (-(k * L : ℕ)))
    (fun N l => by rw [p.c N (by omega), if_neg (by omega), sub_zero]) (by
      filter_upwards [eventually_hasSum_zetaIntegral h, (sh_lR c).eventually e] with s a b
      rw [← zetaIntegral_shift, sub_self] at b
      have := a.sub (hasSum_ite_eq D (C * Xs v (s + c) ^ D))
      rw [b, sub_self] at this
      refine (congrArg (HasSum · _) (funext fun N => ?_)).mp this
      split_ifs with e
      · rw [e, residueCardPow_add, mul_zpow]; ring
      · simp)
  exact sub_eq_zero.1 (congrFun this N)
def kap (v : Pl F) (E N : ℤ) : ℂ := if N = -E then Xs v 1 ^ E * Xs v (1 / 2) ^ (-E) else 0
theorem zeta_coefficient_eq_of_functional_equation {ρ : Rp (GG (m + 1) v)} {I : Rp (GG m v)} {Λ Λ' P Pd ε} (S : WhittakerTypeFunctional ρ.π ψ Λ) (S' : WhittakerTypeFunctional I.π ψ⁻¹ Λ')
    (L : LEpsilonFactorsOfLt ρ I ψ P Pd ε) (y y') {a b : ℂ} {D f : ℤ}
    (h : ∀ᶠ s in lR, QuotientZetaIntegral (1 / 2) (f0 ρ.π Λ I.π Λ' m.le_succ (y, y')) s = a * Xs v s ^ D)
    (G : ∀ s, ε s * P.eval (Xs v s) * a = b * Xs v s ^ f * Pd.eval (Xs v (1 - s))) (N) :
    cN (f0 (tρ ρ.π) (tΛ ρ.π Λ) (tρ I.π) (tΛ I.π Λ') m.le_succ (y, y')) N = centralCharacterNegOne I ^ m * b * kap v (D + f) N := by
  have w : partialLongWeylElement₂ (m + 1) m v = 1 := toGL_eq (Matrix.ext fun a b => by
    have := a.2; have := b.2
    simp only [Units.val_one, one_apply, of_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega)
  obtain ⟨e, e', q, q', E⟩ := (functionalEquation_of_lEpsilonFactorsOfLt ⟨_, S⟩ m.lt_succ_self L).2 _ _
    ⟨m.lt_succ_self, _, S.wh.2 ⟨y, rfl⟩, _, S'.wh.2 ⟨y', rfl⟩, rfl, rfl⟩
  rw [show m + 1 - m - 1 = 0 by omega, w, rightTranslate_one₃, tilde_Wf, tilde_Wf, Ja.psi_half] at q'
  rw [Ja.psi_half] at q
  have e1 : e = fun s => a * Xs v s ^ D * P.eval (Xs v s) :=
    La.ext (quot_iff.1 q).1 (((isLaurentPolynomialIn_const a).mul (laurent_residuePower_zpow D)).mul (isLaurentPolynomialIn_eval P)) (by
      filter_upwards [(quot_iff.1 q).2, h] with s p r
      rw [p, ← r]; rfl)
  rw [coef (convergent_f0 S.tilde_whittakerType S'.tilde_whittakerType m.lt_succ_self (y, y')) (c := 1 / 2) (C := centralCharacterNegOne I ^ m * b * Xs v 1 ^ (D + f)) (D := -(D + f)), kap]
  · split_ifs <;> simp [mul_assoc]
  filter_upwards [(quot_iff.1 q').2, poly_ev (v := v) (P := Pd) (by rintro rfl; simpa using L.2.1.1)] with s p r
  have := E (1 - s)
  have g := G (1 - s)
  rw [sub_sub_cancel] at this g
  refine mul_right_cancel₀ r ((p.symm.trans this).trans ?_)
  have x : Xs v 1 ^ (D + f) * Xs v s ^ (-(D + f)) = Xs v (1 - s) ^ D * Xs v (1 - s) ^ f := by
    rw [← zpow_add₀ (residueCardNegPow_ne_zero _), sub_eq_add_neg, residueCardPow_add, Xs_neg_eq_inv, mul_zpow, _root_.inv_zpow']
  simp only [e1, Nat.add_sub_cancel]
  linear_combination centralCharacterNegOne I ^ m * Xs v (1 - s) ^ D * g - centralCharacterNegOne I ^ m * b * Pd.eval (Xs v s) * x
variable {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ} {ρ : Representation ℂ (GG (m + 1) v) V}
theorem exists_support_whittaker_emb (S : WhittakerTypeFunctional ρ ψ Λ) (y) : ∃ L, Sp L fun g : GG m v => Wf ρ Λ y (emb m.le_succ g) := by
  obtain ⟨c, C, A, A1, a⟩ := S.gauge y
  refine ⟨c * m, fun μ k hk z i => ?_⟩
  have h := m.lt_succ_self
  have := chain ((a _ _ (emb_K h.le hk)).1 (by rw [← emb_t h.le, ← map_mul]; exact z))
    (m - i) (i.castLE h.le) ⟨m, h⟩ (by simp)
  have l : c * (m - i) ≤ c * m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  simp only [MirabolicRankinSelberg.ext, lt_irrefl, dif_neg, not_false_eq_true, Fin.val_castLE, i.2, dif_pos, ← Nat.cast_mul] at this
  exact le_trans (by omega) this
theorem fin_deg (L : ℕ) (N : ℤ) : {μ : Fin m → ℤ | (∀ i, -(L : ℤ) ≤ μ i) ∧ ∑ i, μ i = N}.Finite :=
  (Set.finite_Icc (fun _ => -(L : ℤ)) fun _ => N + m * L).subset fun μ h => ⟨h.1, fun i => by
    have := Finset.single_le_sum (f := fun i => μ i + L) (fun j _ => by have := h.1 j; omega) (Finset.mem_univ i)
    simp [Finset.sum_add_distrib, h.2] at this
    show μ i ≤ N + m * L
    omega⟩
theorem norm_det_torus_mul_integral_eq_one_iff (μ) {κ} (h : κ ∈ IntegralGLSubgroup v (Fin m)) : ‖(tμ m v μ * κ).val.det‖ = 1 ↔ ∑ i, μ i = 0 := by
  rw [Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det.1 h).2, mul_one, norm_det_tμ,
    zpow_eq_one_iff_right₀ (residueCard_pos₃ v).le (one_lt_residueCard₇ v).ne', neg_eq_zero]
theorem good_tw' {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv ι v)} (h : ρ.Good) (z) : (ρ.tw z).Good := by
  refine ⟨Jac.smooth_iff.2 fun y => ?_, h.2.1, fun A hA => h.2.2 A fun g y hy => ?_⟩
  · filter_upwards [Jac.smooth_iff.1 h.1 y, integralGLSubgroup_open.mem_nhds (IntegralGLSubgroup v ι).one_mem] with g a b
    show ((‖g.val.det‖ : ℂ) ^ z • ρ.π g) y = y
    simp [(mem_integralGL_iff_norm_det.1 b).2, a]
  · have n : (‖g.val.det‖ : ℂ) ^ z ≠ 0 := by simp [g.det_ne_zero]
    exact (A.smul_mem_iff n).1 (hA g y hy)
theorem kirillov_injective (hm : 0 < m) (S : MirabolicRankinSelberg.WhittakerFunctionalData ρ ψ Λ) {y} (h : ∀ g, Wf ρ Λ y (emb m.le_succ g) = 0) : tΛ ρ Λ y = 0 := by
  classical
  have T := whittakerTypeFunctional_of_mirabolic S
  let H := fun g : GG m v => Wf (tρ ρ) (tΛ ρ Λ) y (emb m.le_succ g)
  have X : H ∈ Ja.SmoothWhittakerSpace m ψ⁻¹ := by simpa [H, Wf] using Ja.whittaker_sub_mem_equivariantSpace S.tilde_whittakerData.s S.tilde_whittakerData.s S.tilde_whittakerData.w S.tilde_whittakerData.w y 0
  have X0 : (fun g => if ‖g.val.det‖ = 1 then H g else 0) ∈ Ja.SmoothWhittakerSpace m ψ⁻¹ :=
    ⟨smooth_of_eventually_rightTranslate_eq (by
      filter_upwards [integralGLSubgroup_open.mem_nhds (one_mem _), IsOpen.mem_nhds X.1 (rightTranslate_one₃ H)] with j a b
      funext g
      have : H (g * j) = H g := congrFun b g
      simp only [rt, this, Units.val_mul, det_mul, norm_mul, (mem_integralGL_iff_norm_det.1 a).2, mul_one]), fun u hu g => by
      simp only [X.2 u hu, Units.val_mul, det_mul, hu.det, one_mul, mul_ite, mul_zero]⟩
  obtain ⟨L, hL⟩ := exists_support_whittaker_emb T.tilde_whittakerType y
  have := Ja.eq_zero_of_orthogonal_tilde_whittaker_functions S.c ⟨X0.1.isLocallyConstant.continuous, (fin_deg L 0).subset fun μ ⟨κ, a, b⟩ =>
    ⟨hL μ κ a fun z => b (by simp [H, z]), (norm_det_torus_mul_integral_eq_one_iff μ a).1 (by_contra fun z => b (if_neg z))⟩⟩ X0 fun 𝔤 sc z l hl x => by
    let σ := fun i => (AutomorphicComparison.squareIntegrableRep (𝔤.δ i)).tw (z i)
    have g : ∀ i, (σ i).Good := fun i => good_tw' ⟨(𝔤.δ i).smooth, (𝔤.δ i).irr⟩ _
    have c : ∀ i, (Jac.glD v _).Cusp (σ i).π := fun i μ a b => (coinvariantsKer_congr fun u hu => by
      show (‖u.val.det‖ : ℂ) ^ z i • (𝔤.δ i).π u = (𝔤.δ i).π u
      rw [Rad.det (mem_unipotentRadicalGL.1 hu)]; simp).trans (Jac.sq_cusp _ (sc i) μ a b)
    have ne : ∀ i, Nonempty (𝔤.β.B i) := fun i => let ⟨a, e⟩ := 𝔤.β.surj i; ⟨⟨a, e⟩⟩
    obtain ⟨Λ', S'⟩ := wt_ind T.tilde_whittakerType.c T.tilde_whittakerType.c1 g fun i => Ja.sc_gen T.tilde_whittakerType.c T.tilde_whittakerType.c1 (Ja.sc_fin (g i) (c i))
    obtain ⟨P, Pd, ε, LL⟩ := le_lt (ρ := ⟨V, ρ⟩) T S' m.lt_succ_self hm
    obtain ⟨y', e⟩ := S'.wh.1 (Ja.whittakerFunction_mem_model_of_eq (A := ParabolicInducedSpace 𝔤.β σ 0) (B := 𝔤.InducedFamilySpace z)
      ((Lc.ind_tw 0).trans (by rw [add_zero]; rfl)) _ _ hl x)
    have := zeta_coefficient_eq_of_functional_equation (ρ := ⟨V, ρ⟩) T S' LL y y' (a := 0) (b := 0) (D := 0) (f := 0) (.of_forall fun s => by
      simp only [QuotientZetaIntegral, f0, h, intN]; simp) (by simp) 0
    rw [mul_zero, zero_mul, cN, tsum_subtype] at this
    rw [e, tilde_Wf]
    refine Eq.trans ?_ this
    refine tsum_congr fun μ => ?_
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, norm_det_torus_mul_integral_eq_one_iff μ (Subtype.prop _)]
    split_ifs
    · rfl
    · simp
  simpa [H, Wf] using this
theorem kirillov_injective₂ (hm : 0 < m) (S : MirabolicRankinSelberg.WhittakerFunctionalData ρ ψ Λ) {y} (h : ∀ g, Wf ρ Λ y (emb m.le_succ g) = 0) : y = 0 := by
  let A := (Ja.WhittakerAgreementSubmodule Λ Λ ρ ρ).comap (LinearMap.inl ℂ V V)
  let B := (Ja.WhittakerAgreementSubmodule (tΛ ρ Λ) (tΛ ρ Λ) (tρ ρ) (tρ ρ)).comap (LinearMap.inl ℂ V V)
  have pA : ∀ p : GG (m + 1) v, eA _ _ ᵥ* p.val = eA _ _ → ∀ x ∈ A, ρ p x ∈ A := fun p hp x hx => by
    simpa [A] using Ja.SS_stable_under_mirabolic S.w S.w hp _ hx
  have pB : ∀ p : GG (m + 1) v, eA _ _ ᵥ* p.val = eA _ _ → ∀ x ∈ B, tρ ρ p x ∈ B := fun p hp x hx => by
    simpa [B] using Ja.SS_stable_under_mirabolic S.tilde_whittakerData.w S.tilde_whittakerData.w hp _ hx
  have e : A = B := le_antisymm (fun x hx g => by
      have := kirillov_injective hm S (y := ρ _ x) fun g' => by simpa [Wf] using pA _ (eA_vecMul_emb (invTranspose g)) x hx g'
      rw [← inverseTranspose_embed] at this
      simpa [Wf, tρ_app] using this) fun x hx g => by
    have := kirillov_injective hm S.tilde_whittakerData (y := tρ ρ _ x) fun g' => by simpa [Wf] using pB _ (eA_vecMul_emb (invTranspose g)) x hx g'
    rw [← inverseTranspose_embed, ← tρ_app', tΛ, tΛ, LinearMap.comp_apply, LinearMap.comp_apply, tρ_app, WhittakerTypeLFactors.inverseTranspose_antidiagonal_eq_self, ← pi_mul, Jn_mul_self_eq_one] at this
    simpa [Wf] using this
  have := S.i.2 A (Ja.gen_GL hm _ (fun a b p q x hx => by simpa only [pi_mul] using p _ (q x hx)) pA fun p hp => by
    rw [e]
    refine pB (invTranspose p) ?_
    show _ ᵥ* (p⁻¹).valᵀ = _
    rw [vecMul_transpose]
    conv_lhs => rw [← hp, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec])
  rcases this with z | z
  · exact (Submodule.mem_bot ℂ).1 (z ▸ (fun g => by simpa [Wf] using h g : y ∈ A))
  · exact (S.ne (LinearMap.ext fun x => by simpa [Wf] using (z ▸ Submodule.mem_top : x ∈ A) 1)).elim
end BaseChangeAndInduction.S1
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.S1
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {m : ℕ}
def mon (e : Fin m → ℤ) : (Fin m → Circle) →* ℂ where
  toFun y := ∏ k, (y k : ℂ) ^ e k
  map_one' := by simp
  map_mul' y y' := by simp [mul_zpow, Finset.prod_mul_distrib]
theorem mon_inj : Function.Injective (mon : (Fin m → ℤ) → _) := fun e e' h => funext fun k => by_contra fun c => by
  have d : ((e k - e' k : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 c
  have t : ∀ (e : Fin m → ℤ) (u : Circle), mon e (Pi.mulSingle k u) = (u : ℂ) ^ e k := fun e u => by
    show ∏ j, ((Pi.mulSingle k u : Fin m → Circle) j : ℂ) ^ e j = _
    rw [Finset.prod_eq_single k (fun j _ n => by simp [n]) (by simp)]; simp
  have := DFunLike.congr_fun h (Pi.mulSingle k (Circle.exp (Real.pi / (e k - e' k : ℤ))))
  rw [t, t, ← div_eq_one_iff_eq (zpow_ne_zero _ (Circle.coe_ne_zero _)), ← zpow_sub₀ (Circle.coe_ne_zero _), Circle.coe_exp,
    ← Complex.exp_int_mul, ← mul_assoc, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, mul_div_cancel₀ _ d,
    Complex.exp_pi_mul_I] at this
  norm_num at this
theorem schur_ind {S : Finset (Fin m → ℤ)} (a : (Fin m → ℤ) → ℂ) (hS : ∀ μ ∈ S, Antitone μ)
    (h : ∀ y : Fin m → Circle, ∑ μ ∈ S, a μ * schur μ (fun i => (y i : ℂ)) = 0) : ∀ μ ∈ S, a μ = 0 := fun μ0 h0 => by
  let r : (Fin m → ℤ) → Fin m → ℤ := fun μ i => μ i + (m - 1 - i)
  have sa : ∀ μ ∈ S, StrictAnti (r μ) := fun μ b i j l => by
    have := hS μ b l.le
    have : i.val < j.val := l
    simp only [r]; omega
  have A : ∀ y : Fin m → Circle, ∑ μ ∈ S, a μ * WhittakerFunctionals.alt (r μ) (fun i => (y i : ℂ)) = 0 := fun y => by
    by_cases i : Function.Injective fun i => (y i : ℂ)
    · obtain ⟨c, e⟩ := WhittakerFunctionals.schur_alt0 i fun i => Circle.coe_ne_zero _
      have c0 : c ≠ 0 := fun z => by simpa [z, LC.schur_zero] using e 0 antitone_const
      refine mul_right_cancel₀ c0 ?_
      rw [zero_mul, ← h y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun μ b => by rw [e μ (hS μ b), mul_assoc]
    · obtain ⟨i, j, e, n⟩ := Function.not_injective_iff.1 i
      exact Finset.sum_eq_zero fun μ _ => mul_eq_zero_of_right _ (det_zero_of_column_eq n fun k => by simp only [of_apply, e])
  have I : Function.Injective fun p : S × Equiv.Perm (Fin m) => mon (r p.1 ∘ p.2) := by
    rintro ⟨⟨μ, b⟩, σ⟩ ⟨⟨μ', b'⟩, σ'⟩ e
    replace e : r μ ∘ σ = r μ' ∘ σ' := mon_inj e
    have : r μ = r μ' := ((sa μ b).range_inj (sa μ' b')).1 (by
      rw [← σ.surjective.range_comp (r μ), e, σ'.surjective.range_comp])
    rw [← this] at e
    exact Prod.ext (Subtype.ext (funext fun i => add_right_cancel (congrFun this i)))
      (Equiv.ext fun i => (sa μ b).injective (congrFun e i))
  have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom (Fin m → Circle) ℂ).comp _ I)
    (fun p => a p.1 * (Equiv.Perm.sign p.2 : ℤ)) (funext fun y => by
      rw [Finset.sum_apply, Fintype.sum_prod_type, Pi.zero_apply, ← A y, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [WhittakerFunctionals.alt, det_apply', Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => mul_assoc _ _ _) (⟨μ0, h0⟩, 1)
  simpa using this
theorem schur_const (l : ℤ) (y : Fin m → ℂ) (hm : 0 < m) : schur (fun _ => l) y = (∏ i, y i) ^ l := by
  have := LC.schur_zero y
  have e : lastZ (fun _ : Fin m => l) = l := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [lastZ, dotProduct, Finset.sum_eq_single (Fin.last k) (fun b _ n => by
      rw [eA, if_neg (fun e => n (Fin.ext (by simp; omega))), zero_mul]) (by simp)]
    simp [eA]
  rw [schur, show lastZ (0 : Fin m → ℤ) = 0 by simp [lastZ]] at this
  rw [schur, e]
  simp only [Pi.zero_apply, sub_self, zpow_zero, one_mul] at this ⊢
  rw [this, mul_one]
theorem schur_supp (hm : 0 < m) {T : Set (Fin m → ℤ)} (fT : T.Finite) {a : (Fin m → ℤ) → ℂ} (hT : ∀ μ, a μ ≠ 0 → μ ∈ T ∧ Antitone μ)
    {C : ℂ} {l : ℤ} (h : ∀ y : Fin m → Circle, ∑' μ, a μ * schur μ (fun i => (y i : ℂ)) = C * (∏ i, (y i : ℂ)) ^ l)
    {μ} (e : a μ ≠ 0) : μ = fun _ => l := by
  classical
  let S := insert (fun _ => l) (fT.toFinset.filter Antitone)
  have mS : ∀ μ, a μ ≠ 0 → μ ∈ S := fun μ e => Finset.mem_insert_of_mem (by simpa using hT μ e)
  have := schur_ind (S := S) (fun μ => a μ - if μ = fun _ => l then C else 0) (fun μ b => by
    rcases Finset.mem_insert.1 b with rfl | b
    exacts [antitone_const, (Finset.mem_filter.1 b).2]) (fun y => by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', S, Finset.mem_insert_self, if_true]
      rw [schur_const _ _ hm, ← h y, tsum_eq_sum (s := S) fun μ b => by rw [not_not.1 (mt (mS μ) b), zero_mul], sub_self]) μ (mS μ e)
  by_contra c
  exact e (by simpa [c] using this)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
theorem normDet_torus (s : ℂ) (μ : Fin m → ℤ) : nd s (tμ m v μ) = Xs v s ^ ∑ i, μ i := by
  rw [nd, norm_det_tμ, LA.zpow_cpow, Xs, Complex.cpow_neg, _root_.zpow_neg, _root_.inv_zpow]
set_option backward.isDefEq.respectTransparency true in
theorem aμ_of {f : GG m v → ℂ} {μ C} (h : ∀ κ ∈ IntegralGLSubgroup v (Fin m), f (tμ m v μ * κ) = C) : aμ f μ = ((δnh v μ ^ 2)⁻¹ : ℝ) * C := by
  simp only [aμ, fun κ : IntegralGLSubgroup v (Fin m) => h κ κ.2, integral_const, probReal_univ, one_smul]
theorem zetaIntegral_of_torus_indicator {f : GG m v → ℂ} {ν} (c : ℂ) (h : ∀ μ, ∀ κ ∈ IntegralGLSubgroup v (Fin m), f (tμ m v μ * κ) = if μ = ν then 1 else 0) (s) :
    QuotientZetaIntegral c f s = ((δnh v ν ^ 2)⁻¹ : ℝ) * Xs v (-c) ^ (∑ i, ν i) * Xs v s ^ (∑ i, ν i) := by
  refine (tsum_eq_single ν fun μ b => (aμ_of (f := fun g => f g * nd (s - c) g) (C := 0) (fun κ a => by
    rw [h μ κ a, if_neg b, zero_mul])).trans (mul_zero _)).trans ?_
  refine (aμ_of (f := fun g => f g * nd (s - c) g) (C := Xs v (s - c) ^ ∑ i, ν i) fun κ a => by
    rw [h ν κ a, if_pos rfl, one_mul, normDetPow_mul, normDetPow_of_mem_integralGL _ a, normDet_torus, mul_one]).trans ?_
  rw [sub_eq_add_neg, residueCardPow_add, mul_zpow]; ring
end BaseChangeAndInduction.S1
end
end
