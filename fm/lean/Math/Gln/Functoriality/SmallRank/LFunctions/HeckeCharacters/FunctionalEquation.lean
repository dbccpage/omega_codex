import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.UnitaryCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.Nonvanishing
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter SymmetricPowerDeduction.Loc Complex
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : SymmetricPowerDeduction.TotallyRealSubfield} {χ χ' : AutomorphicRepresentationsGL.Hecke K.K}
lemma fac (T : Tate11) {P Pd ε} (J : AutomorphicRepresentationsGL.AreRankinSelbergLocalFactors χ.cusp χ'.cusp P Pd ε) (σ : ℝ) (v s) :
    AutomorphicRepresentationsGL.evq v (P v) s = ParameterLFactorInv (parameterOfQuasicharacter (pt K v) (lc (nz (χ.hmul χ') σ) v * E.om _ (σ * I))) s ∧
    ε v s = ClassFieldsTheory.heckeLocalEpsilon K.K (nz (χ.hmul χ') σ) (s + σ * I) v := by
  have i (η : AutomorphicRepresentationsGL.Hecke K.K) : AutomorphicRepresentationsGL.IsIsomorphicRep (η.cusp.loc v) (chr (pt K v) (η.loc v)) :=
    AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalCoefficients.locF_holds _ _ _ v).2.2.1 _ (η.isLoc v))
  have e : χ.loc v * χ'.loc v = (χ.hmul χ').loc v := by
    ext b; simp only [MonoidHom.mul_apply, AutomorphicRepresentationsGL.Hecke.loc_apply]; rfl
  obtain ⟨a, -, b⟩ := (T (pt K v) _ _ _ _ _ (χ.loc_cont v) (χ'.loc_cont v) (i χ) (i χ') (psi_good _)).2 _ _ _ (J v) s
  rw [e] at a b
  rw [eps_tate ((χ.hmul χ').loc_cont v) (psi_good _)] at b
  rw [loc_nz _ σ] at a b
  exact ⟨a, b.trans (congrArg (tate (pt K v) · _ _) (by
    rw [← om_mul_om]; ext y; simp only [MonoidHom.mul_apply, mul_assoc]; rfl))⟩
lemma IsUnitaryHeckeCharacter₈.mul (u : IsUnitaryHeckeCharacter₈ χ) (u' : IsUnitaryHeckeCharacter₈ χ') : IsUnitaryHeckeCharacter₈ (χ.hmul χ') := fun x => by
  rw [show ((χ.hmul χ').χ x : ℂ) = χ.χ x * χ'.χ x from rfl, norm_mul, u, u', one_mul]
def qt (f : ℂ → ℂ) (z s : ℂ) : ℂ := f (s + z) / ((s + z) * (1 - (s + z)))
lemma an {f : ℂ → ℂ} (d : Differentiable ℂ f) (z s : ℂ) : AnalyticAt ℂ (fun s => f (s + z)) s :=
  (d.comp (differentiable_id.add_const z)).analyticAt s
lemma meromorphicOn_qt {f : ℂ → ℂ} (d : Differentiable ℂ f) (z) : MeromorphicOn (qt f z) Set.univ := fun s _ =>
  (an d z s).meromorphicAt.div (by fun_prop)
lemma analyticAt_qt {f : ℂ → ℂ} (d : Differentiable ℂ f) {z s : ℂ} (h0 : s + z ≠ 0) (h1 : 1 - (s + z) ≠ 0) :
    AnalyticAt ℂ (qt f z) s := (an d z s).div (by fun_prop) (mul_ne_zero h0 h1)
lemma add_mul_I_ne_zero_and_ne_one {s : ℂ} (h : 1 < s.re) (σ : ℝ) : s + σ * I ≠ 0 ∧ 1 - (s + σ * I) ≠ 0 :=
  ⟨fun e => by have := congrArg re e; simp at this; linarith, fun e => by have := congrArg re e; simp at this; linarith⟩
theorem fe (T : Tate11) : RankinSelbergFunEqRank 1 1 := by
  intro K π π' P Pd ε P' Pd' ε' _ _ u u' J J'
  obtain ⟨χ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π
  obtain ⟨χ', rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π'
  rw [AutomorphicRepresentationsGL.Hecke.unitary_iff] at u u'
  obtain ⟨e, t, r⟩ := exists_ReD_of_unitary u
  obtain ⟨e', t', r'⟩ := exists_ReD_of_unitary u'
  have h := isUnitaryHeckeOfInfinityType_normalise (IsUnitaryHeckeCharacter₈.mul u u') (r.mul r')
  set σ := mean (t + t')
  obtain ⟨f, g, df, dg, -, h1, h2, -⟩ := hecke_functional_equation₂ h
  obtain ⟨L, n, l⟩ := ex_nf (meromorphicOn_qt df (σ * I))
  obtain ⟨L', n', l'⟩ := ex_nf (meromorphicOn_qt dg ((-σ : ℝ) * I))
  rw [dual_cusp, dual_cusp] at J' ⊢
  have i : nz ((hinv χ).hmul (hinv χ')) (-σ) = (nz (χ.hmul χ') σ)⁻¹ := by
    ext x; rw [nz_val, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, nz_val, mul_inv, ← cpow_neg]
    simp [AutomorphicRepresentationsGL.Hecke.hmul, hinv, mul_comm]
  rw [tR_cusp r r' σ, tR_cusp r.inv r'.inv (-σ),
    show (fun w => (-t + -t') w - -σ) = -fun w => (t + t') w - σ by ext; simp; ring]
  refine ⟨L, L', n, n', cont_of h σ (fun v s => (fac T J σ v s).1) (fun s hs => (h1 s hs).1)
    fun s hs => l s (analyticAt_qt df (add_mul_I_ne_zero_and_ne_one hs σ).1 (add_mul_I_ne_zero_and_ne_one hs σ).2), cont_of h.inv (-σ) (fun v s => i ▸ (fac T J' (-σ) v s).1)
    (fun s hs => (h1 s hs).2) fun s hs => l' s (analyticAt_qt dg (add_mul_I_ne_zero_and_ne_one hs _).1 (add_mul_I_ne_zero_and_ne_one hs _).2), fun z => ?_⟩
  filter_upwards [nhdsNE_le_cofinite z (eventually_cofinite_ne (-(σ * I))),
    nhdsNE_le_cofinite z (eventually_cofinite_ne (1 - σ * I))] with s s0 s1
  have a0 : s + σ * I ≠ 0 := fun e => s0 (by linear_combination e)
  have a1 : 1 - (s + σ * I) ≠ 0 := fun e => s1 (by linear_combination -e)
  have e : 1 - s + (-σ : ℝ) * I = 1 - (s + σ * I) := by push_cast; ring
  rw [l s (analyticAt_qt df a0 a1), l' _ (analyticAt_qt dg (by rwa [e]) (by rwa [e, sub_sub_cancel])), qt, qt, e, h2, eps_th,
    finprod_congr fun v => (fac T J σ v s).2, sub_sub_cancel, mul_comm (1 - _), mul_div_assoc]
lemma UIso_refl_rankOne (π : AutomorphicRepresentationsGL.Cusp K.K (Fin 1)) : LocalHarmonicAnalysis.CuspIsometricEquivalent π π :=
  ⟨π.1, LinearMap.id, (LocalCoefficients.inv _ _ π).2.1, le_rfl, (LocalCoefficients.inv _ _ π).1, fun _ h => ⟨h, fun _ => rfl⟩, fun _ _ _ _ _ _ => rfl⟩
theorem mw1 (T : Tate11) : RankinSelbergEntireRank 1 1 := by
  intro K π π' P Pd ε _ _ u u' J N
  obtain ⟨χ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π
  obtain ⟨χ', rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π'
  rw [AutomorphicRepresentationsGL.Hecke.unitary_iff] at u u'
  obtain ⟨e, t, r⟩ := exists_ReD_of_unitary u
  obtain ⟨e', t', r'⟩ := exists_ReD_of_unitary u'
  have h := isUnitaryHeckeOfInfinityType_normalise (IsUnitaryHeckeCharacter₈.mul u u') (r.mul r')
  set σ := mean (t + t')
  obtain ⟨f, g, df, dg, -, h1, -, h3, -⟩ := hecke_functional_equation₂ h
  obtain ⟨f1, f0, -⟩ := h3 fun c => N rfl (σ * I) (by
    have : χ' = (hinv χ).hmul (AutomorphicRepresentationsGL.Hecke.abs _ (σ * I)) := AutomorphicRepresentationsGL.Hecke.ext' fun x => by
      have := nz_val (χ.hmul χ') σ x
      rw [c, cpow_neg] at this
      have n : (AutomorphicRepresentationsGL.abI x : ℂ) ^ (σ * I) ≠ 0 := cpow_ne_zero_iff.2 (.inl (AutomorphicRepresentationsGL.idelicNorm_ne_zero x))
      change (1 : ℂ) = χ.χ x * χ'.χ x * _ at this
      change _ = (((χ.χ x)⁻¹ : ℂˣ) : ℂ) * (AutomorphicRepresentationsGL.abI x : ℂ) ^ (σ * I)
      rw [Units.val_inv_eq_inv_val]; field_simp at this ⊢; rw [this]
    rw [dual_cusp, AutomorphicRepresentationsGL.Cusp.twAbs_eq, AutomorphicRepresentationsGL.Hecke.cusp_tw, ← this]; exact UIso_refl_rankOne _)
  have d := AutomorphicRepresentationsGL.LandauNonvanishing.ds (AutomorphicRepresentationsGL.LandauNonvanishing.ds df 0) 1
  rw [tR_cusp r r' σ]
  refine ⟨fun s => -dslope (dslope f 0) 1 (s + σ * I), (d.comp (differentiable_id.add_const _)).neg,
    cont_of h σ (fun v s => (fac T J σ v s).1) (fun s hs => (h1 s hs).1) fun s hs => ?_⟩
  have a := AutomorphicRepresentationsGL.LandauNonvanishing.sub_mul_dslope_of_eq_zero f0
  have b := AutomorphicRepresentationsGL.LandauNonvanishing.sub_mul_dslope_of_eq_zero (f := dslope f 0) (c := 1) (by simpa [f1] using a 1)
  rw [eq_div_iff (mul_ne_zero (add_mul_I_ne_zero_and_ne_one hs σ).1 (add_mul_I_ne_zero_and_ne_one hs σ).2), ← a, ← b]; ring
lemma ord {f : ℂ → ℂ} (d : Differentiable ℂ f) {c : ℂ} (hc : c = 0 ∨ c = 1) (n : f c ≠ 0) :
    meromorphicOrderAt (qt f 0) c = (-1 : ℤ) := by
  refine (meromorphicOrderAt_eq_int_iff (meromorphicOn_qt d 0 c trivial)).2 ?_
  rcases hc with rfl | rfl
  · refine ⟨fun s => f s / (1 - s), (d.analyticAt _).div (by fun_prop) (by simp), by simpa using n, .of_forall fun s => ?_⟩
    simp [qt, div_eq_mul_inv]; ring
  · refine ⟨fun s => -f s / s, (d.analyticAt _).neg.div (by fun_prop) (by simp), by simpa using n, .of_forall fun s => ?_⟩
    simp only [qt, add_zero, zpow_neg_one, smul_eq_mul, div_eq_mul_inv, mul_inv]
    rw [← neg_sub s 1, inv_neg]; ring
theorem mw2 (T : Tate11) : RankinSelbergPolesRank 1 := by
  intro K π π' P Pd ε _ u u' J N
  obtain ⟨χ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π
  obtain rfl := LocalHarmonicAnalysis.multiplicityOne₄ _ _ _ _ N
  rw [dual_cusp] at *
  rw [AutomorphicRepresentationsGL.Hecke.unitary_iff] at u u'
  obtain ⟨e, t, r⟩ := exists_ReD_of_unitary u
  have h := isUnitaryHeckeOfInfinityType_normalise (IsUnitaryHeckeCharacter₈.mul u u') (r.mul r.inv)
  have m : mean (t + -t) = 0 := by simp [mean]
  rw [m] at h
  obtain ⟨f, g, df, dg, -, h1, -, -, h4⟩ := hecke_functional_equation₂ h
  obtain ⟨f1, f0⟩ := h4 (by ext x; rw [nz_val]; simp [AutomorphicRepresentationsGL.Hecke.hmul, hinv])
  rw [tR_cusp r r.inv 0]
  refine ⟨qt f 0, fun s hs => (analyticAt_qt df ?_ ?_).differentiableAt.differentiableWithinAt,
    cont_of h 0 (fun v s => (fac T J 0 v s).1) (fun s hs => (h1 s hs).1) fun s hs => by simp [qt],
    ord df (.inl rfl) f0, ord df (.inr rfl) f1⟩
  · simpa using fun e => hs (.inl e)
  · simpa [sub_eq_zero] using fun e => hs (.inr e.symm)
lemma mean_zero {e t} (r : ReD χ e t) (c : AutomorphicRepresentationsGL.Cen χ.cusp.1 0) : ∑ w, t w = 0 := by
  have u := χ.unitary_iff.1 ⟨0, rfl, c⟩
  obtain ⟨s, hs⟩ := χ.exp
  obtain rfl : s = 0 := (LocalCoefficients.inv _ _ χ.cusp).2.2.2 _ _ (fun φ hφ t g => by rw [χ.isChar.isCentralCharacter_of_isChar φ hφ, hs]) c
  by_contra n
  have m : (AutomorphicRepresentationsGL.dK K.K : ℝ) * mean t ≠ 0 := mul_ne_zero (by exact_mod_cast AutomorphicRepresentationsGL.dK_pos.ne') (by
    obtain ⟨w₀⟩ : Nonempty (InfinitePlace K.K) := inferInstance
    have : Nonempty (RealInfinitePlace₂ K.K) := ⟨AutomorphicRepresentationsGL.rp w₀⟩
    exact div_ne_zero n (by exact_mod_cast Fintype.card_ne_zero))
  have h := isUnitaryHeckeOfInfinityType_normalise u r
  have := h.split (AutomorphicRepresentationsGL.aI (Real.pi / (AutomorphicRepresentationsGL.dK K.K * mean t)))
  rw [nz_val, hs, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, ofReal_exp, cpow_def_of_ne_zero (exp_ne_zero _), ← ofReal_exp, ← ofReal_log (Real.exp_pos _).le,
    Real.log_exp, show ((AutomorphicRepresentationsGL.dK K.K * (Real.pi / (AutomorphicRepresentationsGL.dK K.K * mean t)) : ℝ) : ℂ) * -(mean t * I) = -(Real.pi * I) by
      rw [mul_neg, ← mul_assoc, ← ofReal_mul]; congr 3; rw [mul_right_comm, mul_div_cancel₀ _ m], Complex.exp_neg, exp_pi_mul_I] at this
  simp only [AutomorphicRepresentationsGL.aI, Units.val_mk0, sign_pos (Real.exp_pos _), ← Finset.sum_mul, h.sum, wf] at this
  rw [show ((1, 1) : IdeleGroup₄ K.K) = 1 from rfl] at this
  norm_num at this
theorem gs (T : Tate11) : RankinSelbergBddStripsRank 1 1 := by
  intro K π π' P Pd ε L _ _ c c' J dL ⟨x, hx⟩ a b
  obtain ⟨χ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π
  obtain ⟨χ', rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π'
  have u := χ.unitary_iff.1 ⟨0, rfl, c⟩
  have u' := χ'.unitary_iff.1 ⟨0, rfl, c'⟩
  obtain ⟨e, t, r⟩ := exists_ReD_of_unitary u
  obtain ⟨e', t', r'⟩ := exists_ReD_of_unitary u'
  have h := isUnitaryHeckeOfInfinityType_normalise (IsUnitaryHeckeCharacter₈.mul u u') (r.mul r')
  have m : mean (t + t') = 0 := by simp [mean, Finset.sum_add_distrib, mean_zero r c, mean_zero r' c']
  rw [m] at h
  obtain ⟨f, g, df, dg, S, h1, -⟩ := hecke_functional_equation₂ h
  obtain ⟨y, hy⟩ := cont_of h 0 (L := qt f 0) (fun v s => (fac T J 0 v s).1) (fun s hs => (h1 s hs).1) fun s hs => by simp [qt]
  rw [tR_cusp r r' 0] at hx
  have : f = fun s => s * (1 - s) * L s := id_thm df (by fun_prop) (max 1 (max x y)) fun s hs => by
    simp only [max_lt_iff] at hs
    obtain ⟨A, a1, a2⟩ := hx s hs.2.1
    obtain ⟨B, b1, b2⟩ := hy s hs.2.2
    rw [a1.unique b1, ← b2, gam_th] at a2
    have := add_mul_I_ne_zero_and_ne_one hs.1 0
    rw [mul_right_cancel₀ (inv_ne_zero (twistedGammaFactor_ne_zero _ (by simp; linarith))) a2, qt]
    simp only [ofReal_zero, zero_mul, add_zero] at this ⊢
    rw [mul_div_cancel₀ _ (mul_ne_zero this.1 this.2)]
  obtain ⟨C, hC⟩ := S a b
  refine ⟨1, one_pos, C, fun s _ x y => le_of_eq_of_le ?_ (hC s x y)⟩
  rw [this]; simp only [norm_mul, norm_sub_rev]
end LocalCoefficients.GlobalHeckeLFunctions
