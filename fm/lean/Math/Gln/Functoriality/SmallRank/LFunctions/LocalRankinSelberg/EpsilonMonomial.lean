import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Ja
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m j : ℕ} {ψ χ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Λ : V →ₗ[ℂ] ℂ}
theorem span_quot {𝓘 : Set (ℂ → ℂ)} {P : ℂ[X]} (G : GeneratesLFactorIdeal v 𝓘 P) (T : Submodule ℂ (ℂ → ℂ))
    (h : ∀ Ψ ∈ 𝓘, ∀ e, Quot v P Ψ e → e ∈ T) : 1 ∈ T := by
  have k : ∀ Φ ∈ Submodule.span ℂ 𝓘, ∃ f ∈ T, Quot v P Φ f := fun Φ hΦ => by
    simp only [quot_iff]
    induction hΦ using Submodule.span_induction with
    | mem _ m => obtain ⟨e, he⟩ := G.2.1 _ m; exact ⟨e, h _ m e he, quot_iff.1 he⟩
    | zero => exact ⟨0, zero_mem _, isLaurentPolynomialIn_const 0, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨f, p, a⟩ := a; obtain ⟨f', q, b⟩ := b
      exact ⟨_, add_mem p q, a.1.add b.1, (a.2.and b.2).mono fun s c => by simp [c.1, c.2, add_mul]⟩
    | smul r _ _ a =>
      obtain ⟨f, p, a⟩ := a
      exact ⟨r • f, T.smul_mem r p, (isLaurentPolynomialIn_const r).mul a.1, a.2.mono fun s c => by simp [c, mul_assoc]⟩
  obtain ⟨Φ, p, q⟩ := G.2.2
  obtain ⟨f, a, b⟩ := k Φ p
  exact quot_uniq b q ▸ a
def Mono (v : Pl F) (η : ℂ → ℂ) : Prop := ∃ (c : ℂ) (f : ℤ), c ≠ 0 ∧ ∀ s, η s = c * (qv v : ℂ) ^ (-(f * s))
theorem mono_of {η e : ℂ → ℂ} (h : La v η) (h' : La v e) (u : ∀ s, η s * e s = 1) : Mono v η := by
  obtain ⟨p, N, a⟩ := h
  obtain ⟨r, M, b⟩ := h'
  have : p * r = X ^ (N + M) := by
    by_contra c
    obtain ⟨s, hs⟩ := (poly_ev (v := v) (sub_ne_zero.2 c)).exists
    refine hs ?_
    rw [eval_sub, eval_mul, ← a, ← b, eval_pow, eval_X]
    linear_combination Xs v s ^ (N + M) * u s
  obtain ⟨i, -, w, hw⟩ := (dvd_prime_pow prime_X _).1 ⟨r, this.symm⟩
  obtain ⟨c, c0, hc⟩ := isUnit_iff.1 w.isUnit
  refine ⟨c⁻¹, i - N, inv_ne_zero c0.ne_zero, fun s => ?_⟩
  have := congrArg (eval (Xs v s)) hw
  rw [← hc, eval_mul, eval_C, ← a, eval_pow, eval_X] at this
  rw [show -(((i - N : ℤ) : ℂ) * s) = ((i - N : ℤ) : ℂ) * -s by ring, Complex.cpow_int_mul,
    show (qv v : ℂ) ^ (-s) = Xs v s from rfl, zpow_sub₀ (residueCardNegPow_ne_zero s), zpow_natCast, zpow_natCast, ← this]
  have := c0.ne_zero
  have := residueCardNegPow_ne_zero (v := v) s
  field_simp
theorem mono_gen {𝓘 𝓙 : Set (ℂ → ℂ)} {P Pd : ℂ[X]} {η : ℂ → ℂ} (G : GeneratesLFactorIdeal v 𝓘 P) (Gd : GeneratesLFactorIdeal v 𝓙 Pd)
    (h : ∀ Ψ ∈ 𝓘, ∀ e, Quot v P Ψ e → ∃ e', La v e' ∧ ∀ s, e' (1 - s) = η s * e s)
    (h' : ∀ Ψ ∈ 𝓙, ∀ e', Quot v Pd Ψ e' → ∃ e, La v e ∧ ∀ s, e' (1 - s) = η s * e s) : Mono v η := by
  have a := span_quot G
    { carrier := {e | La v (η * e)}
      zero_mem' := by show La v _; rw [mul_zero]; exact isLaurentPolynomialIn_const 0
      add_mem' := fun a b => by simpa [mul_add] using IsLaurentPolynomialIn₂.add a b
      smul_mem' := fun c e a => by
        show La v _
        rw [mul_smul_comm]; exact (isLaurentPolynomialIn_const c).mul a } fun Ψ m e q => by
    obtain ⟨e', a, b⟩ := h Ψ m e q
    show La v _
    rw [show η * e = _ from funext fun s => (b s).symm]; exact a.refl
  obtain ⟨e, b, c⟩ := span_quot Gd
    { carrier := {e' | ∃ e, La v e ∧ ∀ s, e' (1 - s) = η s * e s}
      zero_mem' := ⟨_, isLaurentPolynomialIn_const 0, by simp⟩
      add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, fun s => by simp [b, d, mul_add]⟩
      smul_mem' := fun c e ⟨_, a, b⟩ => ⟨_, (isLaurentPolynomialIn_const c).mul a, fun s => by simp [b, mul_left_comm]⟩ } h'
  exact mono_of (by simpa using a) b fun s => (c s).symm
theorem Mono.div {c : ℂ} {ε : ℂ → ℂ} (h : Mono v fun s => c * ε s) : Mono v ε := by
  obtain ⟨a, f, a0, h⟩ := h
  have c0 : c ≠ 0 := fun z => mul_ne_zero a0 (residueCardNegPow_ne_zero (v := v) (f * 0)) ((h 0).symm.trans (by simp [z]))
  exact ⟨a / c, f, div_ne_zero a0 c0, fun s => by rw [div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ c0]⟩
theorem Mono.ne {ε : ℂ → ℂ} (h : Mono v ε) (s) : ε s ≠ 0 :=
  let ⟨_, _, a, h⟩ := h; h s ▸ mul_ne_zero a (residueCardNegPow_ne_zero _)
theorem selfDualVolume_pow_ne_zero (hc : Continuous ψ) (h1 : ψ ≠ 1) (k : ℕ) : ((selfDualVolume₂ ψ ^ k : ℝ) : ℂ) ≠ 0 := by
  obtain ⟨c, a, x, -, b⟩ := exists_conductor ψ hc h1
  refine Complex.ofReal_ne_zero.2 (pow_ne_zero _ (Real.rpow_pos_of_pos ((residueCard_zpow_pos (v := v) c).trans_le (le_csSup
    ⟨‖x‖, ?_⟩ ?_)) _).ne')
  · rintro r ⟨_, _, h⟩; exact not_lt.1 fun l => b (h x l.le)
  · exact ⟨(unif v ^ (-c)).val, by rw [norm_unif_zpow, neg_neg], a⟩
variable {ρ : Representation ℂ (GG n v) V}
theorem row_cut (S : WhittakerFunctionalData ρ χ Λ) (hm : m ≤ n) {r : Fin j} (hr : m + r + 1 < n) (y : V) (l : ℤ) : ∃ z, ∀ g (x : Fin j → Fin m → Fv F v),
    (∀ a : Fin j, r.val + 1 ≤ a → x a = 0) → Wf ρ Λ z (emb hm g * lw hm (of x)) =
      (if ‖x r‖ ≤ qv v ^ l then 1 else 0) * Wf ρ Λ y (emb hm g * lw hm (of x)) := by
  obtain ⟨c, h⟩ := exists_conductor χ S.c S.c1
  have hc : m ≤ m + r + 1 := by omega
  refine ⟨(XD_xk_of_smooth hr S.s).act h y (bl (eA _ _) l), fun g x hx => ?_⟩
  have p : emb hm g * lw hm (of x) = emb hr.le (emb hc g * lw hc (of x)) := by
    rw [map_mul, emb_emb, embed_lowerUnipotent hc hr.le (x := of x) fun a l => hx a (by omega)]
  rw [p]
  refine ((XD_xk_of_smooth hr S.s).functional_act_eq_apply_mul h y _ (Λ ∘ₗ ρ (emb hr.le _)) (eA _ _ ᵥ* (emb hc g * lw hc (of x)).val) fun u _ => ?_).trans ?_
  · rw [LinearMap.comp_apply, ← pi_mul, embed_mul_columnUnipotent, pi_mul, S.w _ (uniT_xk _ _), supA_xk_eq_dotProduct, dotProduct_comm,
      dotProduct_mulVec, dotProduct_comm]; rfl
  have e : ∀ i : Fin (m + r + 1), (eA (m + r + 1) _ ᵥ* (emb hc g * lw hc (of x)).val - eA (m + r + 1) (Fv F v) : Fin _ → Fv F v) i =
      if h : i.val < m then x r ⟨i, h⟩ else 0 := fun i => by
    rw [Pi.sub_apply, MirabolicRankinSelberg.lastBasisVector_vecMul₂, embed_mul_lowerUnipotent_val, Matrix.add_apply, upperLeftEmbedMatrix_apply, lowerBlockMatrix_apply, dif_neg (by simp)]
    simp [eA, one_apply, Fin.ext_iff, eq_comm]
  rw [ballIndicator_apply]
  congr 1
  refine if_congr ?_ rfl rfl
  simp only [pi_norm_le_iff_of_nonneg (residueCard_zpow_pos (v := v) l).le, e]
  refine ⟨fun h i => by simpa using h (i.castLE hc), fun h i => ?_⟩
  split_ifs
  · exact h _
  · exact norm_zero.le.trans (residueCard_zpow_pos _).le
theorem x_cut (S : WhittakerFunctionalData ρ χ Λ) (hm : m ≤ n) (hj : m + j < n) (y : V) (r : ℕ) : ∃ (z : V) (l : Fin j → ℤ),
    ∀ g (x : Fin j → Fin m → Fv F v), (∀ a : Fin j, r ≤ a → x a = 0) → Wf ρ Λ z (emb hm g * lw hm (of x)) =
      (if ∀ a, ‖x a‖ ≤ qv v ^ l a then 1 else 0) * Wf ρ Λ y (emb hm g) := by
  induction r with
  | zero =>
    refine ⟨y, 0, fun g x h => ?_⟩
    obtain rfl : x = 0 := funext fun a => h a (Nat.zero_le _)
    rw [if_pos (by simp), one_mul, show of (0 : Fin j → Fin m → Fv F v) = 0 from rfl, lowerUnipotent_zero₃, mul_one]
  | succ r ih =>
    obtain ⟨z, l, ih⟩ := ih
    by_cases c : r < j
    swap; · exact ⟨z, l, fun g x _ => ih g x fun a e => absurd a.2 (by omega)⟩
    have lc : IsLocallyConstant fun w : Fin m → Fv F v => ρ (lw hm (of (Pi.single (⟨r, c⟩ : Fin j) w))) z :=
      (orb_lc S.s z).comp_continuous ((continuous_lowerUnipotent₃ hm).comp (continuous_single (A := fun _ : Fin j => Fin m → Fv F v) _))
    obtain ⟨ε, hε, e⟩ := Metric.eventually_nhds_iff.1 (lc.eventually_eq 0)
    obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := v) (half_pos hε)
    obtain ⟨z', h⟩ := row_cut S hm (r := ⟨r, c⟩) (by simp; omega) z k
    refine ⟨z', Function.update l ⟨r, c⟩ k, fun g x hx => ?_⟩
    rw [h g x hx, if_congr (Function.forall_update_iff l (fun a k => ‖x a‖ ≤ qv v ^ k)) rfl rfl]
    by_cases b : ‖x ⟨r, c⟩‖ ≤ qv v ^ k
    swap; · simp [b]
    have := e (y := x ⟨r, c⟩) (by rw [dist_zero_right]; exact (b.trans hk).trans_lt (half_lt_self hε))
    rw [Pi.single_zero, show of (0 : Fin j → Fin m → Fv F v) = 0 from rfl, lowerUnipotent_zero₃, map_one, Module.End.one_apply] at this
    have q := ih g (Function.update x ⟨r, c⟩ 0) fun a e => by
      by_cases p : a = ⟨r, c⟩
      · rw [p, Function.update_self]
      · rw [Function.update_of_ne p, hx a (by have : a.val ≠ r := fun c => p (Fin.ext c); omega)]
    rw [Wf, ← this, ← pi_mul, mul_assoc, ← lowerUnipotent_add₃, show of (Function.update x ⟨r, c⟩ 0) + of (Pi.single ⟨r, c⟩ (x ⟨r, c⟩)) =
        of x from funext fun a => by
          show Function.update x ⟨r, c⟩ 0 a + Pi.single (M := fun _ => Fin m → Fv F v) ⟨r, c⟩ (x ⟨r, c⟩) a = x a
          by_cases p : a = ⟨r, c⟩
          · rw [p, Function.update_self, Pi.single_eq_same, zero_add]
          · rw [Function.update_of_ne p, Pi.single_eq_of_ne p, add_zero]] at q
    rw [if_pos b, one_mul, Wf, q]
    congr 1
    refine if_congr ⟨fun h => ⟨b, fun a p => by simpa [p] using h a⟩, fun h a => ?_⟩ rfl rfl
    by_cases p : a = ⟨r, c⟩
    · rw [p, Function.update_self]; exact norm_zero.le.trans (residueCard_zpow_pos _).le
    · rw [Function.update_of_ne p]; exact h.2 a p
theorem exists_IJ_eq_Wf_emb (S : WhittakerFunctionalData ρ χ Λ) (hm : m ≤ n) (hj : m + j < n) (y) :
    ∃ z, ∀ g, LowerUnipotentIntegral j ρ Λ hm z g = Wf ρ Λ y (emb hm g) := by
  obtain ⟨z, l, h⟩ := x_cut S hm hj y j
  let B : Set (Fin j → Fin m → Fv F v) := Set.univ.pi fun a => Metric.closedBall 0 (qv v ^ l a)
  have o : IsOpen B := isOpen_set_pi Set.finite_univ fun a _ => IsUltrametricDist.isOpen_closedBall _ (residueCard_zpow_pos _).ne'
  have c : IsCompact B := isCompact_univ_pi fun a => isCompact_closedBall _ _
  have p : (((mM v j m).real B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
    ⟨o.measure_ne_zero _ ⟨0, fun a _ => Metric.mem_closedBall_self (residueCard_zpow_pos _).le⟩, c.measure_lt_top.ne⟩)
  refine ⟨(((mM v j m).real B : ℝ) : ℂ)⁻¹ • z, fun g => ?_⟩
  have : ∀ x, Wf ρ Λ ((((mM v j m).real B : ℝ) : ℂ)⁻¹ • z) (emb hm g * lw hm (of x)) =
      B.indicator (fun _ => (((mM v j m).real B : ℝ) : ℂ)⁻¹ * Wf ρ Λ y (emb hm g)) x := fun x => by
    rw [Wf, map_smul, map_smul, ← Wf, h g x fun a e => absurd a.2 (by omega)]
    simp [B, Set.indicator]
  simp only [LowerUnipotentIntegral, this]
  rw [integral_indicator_const _ o.measurableSet, Complex.real_smul, mul_inv_cancel_left₀ p]
theorem mono_lt {ρ : AutomorphicComparison.Rp (GG n v)} {ρ' : AutomorphicComparison.Rp (GG m v)} {Λ P Pd ε} (S : WhittakerFunctionalData ρ.π ψ Λ) (hm : m < n)
    (L : LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) : Mono v ε := by
  have hj : m + (n - m - 1) < n := by omega
  have k := selfDualVolume_pow_ne_zero S.c S.c1 ((n - m - 1) * m)
  have key : ∀ y z W', (∀ g, LowerUnipotentIntegral (n - m - 1) (tρ ρ.π) (tΛ ρ.π Λ) hm.le (tρ ρ.π (partialLongWeylElement₂ n m v) y) g =
      Wf (tρ ρ.π) (tΛ ρ.π Λ) z (emb hm.le g)) → PsiJ ψ (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde (Wf ρ.π Λ y))) W' =
      PsiJ ψ 0 (tilde (Wf ρ.π Λ (((selfDualVolume₂ ψ ^ ((n - m - 1) * m) : ℝ) : ℂ) • z))) W' := fun y z W' h => by
    rw [tilde_Wf, tilde_Wf, rt_Wf_eq_Wf_apply, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ hm.le]
    congr 1; funext g
    simp [h, IJ_zero_eq_Wf, Wf]
  refine Mono.div (c := centralCharacterNegOne ρ' ^ (n - 1)) (mono_gen L.1 L.2.1 ?_ ?_)
  · rintro _ ⟨W, hW, W', hW', rfl⟩ e q
    obtain ⟨y, rfl⟩ := S.wh.1 hW
    obtain ⟨z, hz⟩ := (lowerUnipotentIntegral_eq_whittakerFunction S.tilde_whittakerData hm.le hj (tρ ρ.π (partialLongWeylElement₂ n m v) y)).1
    obtain ⟨e', q'⟩ := L.2.1.2.1 _ ⟨_, S.wh.2 ⟨_, rfl⟩, W', hW', key y z _ hz⟩
    exact ⟨e', (quot_iff.1 q').1, L.2.2 _ hW _ hW' e e' q q'⟩
  · rintro _ ⟨W, hW, W', hW', rfl⟩ e' q'
    obtain ⟨z, rfl⟩ := S.wh.1 hW
    obtain ⟨y, hy⟩ := exists_IJ_eq_Wf_emb S.tilde_whittakerData hm.le hj (((selfDualVolume₂ ψ ^ ((n - m - 1) * m) : ℝ) : ℂ)⁻¹ • z)
    have := key (tρ ρ.π (partialLongWeylElement₂ n m v)⁻¹ y) _ (tilde W') (by simpa only [Jac.pi_inv'] using hy)
    rw [smul_inv_smul₀ k] at this
    obtain ⟨e, q⟩ := L.1.2.1 _ ⟨_, S.wh.2 ⟨tρ ρ.π (partialLongWeylElement₂ n m v)⁻¹ y, rfl⟩, W', hW', rfl⟩
    exact ⟨e, (quot_iff.1 q).1, L.2.2 _ (S.wh.2 ⟨_, rfl⟩) _ hW' e e' q (this ▸ q')⟩
theorem mono_eq {ρ ρ' : AutomorphicComparison.Rp (GG n v)} {P Pd ε} (hc : Continuous ψ) (h1 : ψ ≠ 1) (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) :
    Mono v ε := by
  obtain ⟨c, h⟩ := exists_conductor ψ hc h1
  have hH : ∀ φ : SchwartzBruhatSpace n v, hat ψ φ.1 = (((selfDualVolume₂ ψ ^ n : ℝ) : ℂ) • Cond.W h φ).1 := fun _ => rfl
  refine Mono.div (c := centralCharacterNegOne ρ' ^ (n - 1)) (mono_gen L.1 L.2.1 ?_ ?_)
  · rintro _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩ e q
    obtain ⟨e', q'⟩ := L.2.1.2.1 _ ⟨W, hW, W', hW', hat ψ Φ, hH ⟨Φ, hΦ⟩ ▸ Subtype.prop _, rfl⟩
    exact ⟨e', (quot_iff.1 q').1, L.2.2 _ hW _ hW' _ hΦ e e' q q'⟩
  · rintro _ ⟨W, hW, W', hW', Φ, hΦ, rfl⟩ e' q'
    let φ := ((selfDualVolume₂ ψ ^ n : ℝ) : ℂ)⁻¹ • InverseFourierOperator h ⟨Φ, hΦ⟩
    obtain ⟨e, q⟩ := L.1.2.1 _ ⟨W, hW, W', hW', φ.1, φ.2, rfl⟩
    refine ⟨e, (quot_iff.1 q).1, L.2.2 _ hW _ hW' _ φ.2 e e' q ?_⟩
    rwa [hH, map_smul, smul_inv_smul₀ (selfDualVolume_pow_ne_zero hc h1 n), fourier_inverseFourierOperator h]
theorem mono_LE {ρ : AutomorphicComparison.Rp (GG n v)} {ρ' : AutomorphicComparison.Rp (GG m v)} {P Pd ε} (g : ρ.Good) (g' : ρ'.Good) (hc : Continuous ψ)
    (h1 : ψ ≠ 1) (e : Generic ρ ψ) (e' : Generic ρ' ψ) (L : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : Mono v ε := by
  rcases L with ⟨l, L⟩ | ⟨l, L⟩ | ⟨_, L⟩
  · exact let ⟨_, S⟩ := exists_whittakerFunctionalData_of_generic hc h1 g e; mono_lt S l L
  · exact let ⟨_, S⟩ := exists_whittakerFunctionalData_of_generic hc h1 g' e'; mono_lt S l L
  · exact mono_eq hc h1 L
end LocalHarmonicAnalysis.Ja
theorem LocalHarmonicAnalysis.j27 : AutomorphicRepresentationsGL.RankinSelbergEpsilonMonomial := fun _ _ _ _ _ _ _ _ _ _ _ g g' h e e' L =>
  let ⟨c, f, _, k⟩ := LocalHarmonicAnalysis.Ja.mono_LE g g' h.1 h.2 e e' L; ⟨c, f, k⟩
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer WhittakerFunctionals Set MeasureTheory.Measure
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {μ ν ν' m m' : Measure H} {V : Subgroup H}
def IsProportionalMeasure {X : Type} [MeasurableSpace X] (μ ν : Measure X) : Prop := ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • ν
section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {a b c : Measure X}
theorem IsProportionalMeasure.rfl : IsProportionalMeasure a a := ⟨1, one_ne_zero, ENNReal.one_ne_top, (one_smul _ _).symm⟩
theorem IsProportionalMeasure.symm : IsProportionalMeasure a b → IsProportionalMeasure b a := fun ⟨c, p, q, e⟩ => ⟨c⁻¹, ENNReal.inv_ne_zero.2 q, ENNReal.inv_ne_top.2 p, by
  rw [e, smul_smul, ENNReal.inv_mul_cancel p q, one_smul]⟩
theorem IsProportionalMeasure.trans : IsProportionalMeasure a b → IsProportionalMeasure b c → IsProportionalMeasure a c := fun ⟨c, p, q, e⟩ ⟨c', p', q', e'⟩ =>
  ⟨c * c', mul_ne_zero p p', ENNReal.mul_ne_top q q', by rw [e, e', smul_smul]⟩
theorem IsProportionalMeasure.map (f : X → Y) : IsProportionalMeasure a b → IsProportionalMeasure (a.map f) (b.map f) := fun ⟨c, p, q, e⟩ => by
  by_cases hb : AEMeasurable f b
  · exact ⟨c, p, q, by rw [e, Measure.map_smul _ hb]⟩
  have ha : ¬AEMeasurable f a := by rwa [e, aemeasurable_smul_measure_iff p]
  rw [map_of_not_aemeasurable_of_ne_zero ha (by rintro rfl; exact ha aemeasurable_zero_measure),
    map_of_not_aemeasurable_of_ne_zero hb (by rintro rfl; exact hb aemeasurable_zero_measure)]
  exact IsProportionalMeasure.rfl
end
theorem IsProportionalMeasure.cl [SFinite m] : IsProportionalMeasure ν ν' → IsProportionalMeasure (ν ∗ₘ m) (ν' ∗ₘ m) := fun ⟨c, p, q, e⟩ => ⟨c, p, q, by rw [e, mconv_smul_left]⟩
theorem IsProportionalMeasure.cr [SFinite m'] : IsProportionalMeasure m m' → IsProportionalMeasure (ν ∗ₘ m) (ν ∗ₘ m') := fun ⟨c, p, q, e⟩ => ⟨c, p, q, by rw [e, mconv_smul_right]⟩
structure IsLeftHaarOnSubgroup (V : Subgroup H) (ν : Measure H) : Prop where
  supp : ν (V : Set H)ᶜ = 0
  left : ∀ x ∈ V, ν.map (x * ·) = ν
  fin : IsFiniteMeasureOnCompacts ν
  ne : ν ≠ 0
theorem IsLeftHaarOnSubgroup.pr (hV : IsClosed (V : Set H)) (h : IsLeftHaarOnSubgroup V ν) (α : Measure V) [α.IsHaarMeasure] : IsProportionalMeasure ν (α.map Subtype.val) := by
  have := locallyCompactSpace_closed_subgroup hV
  have me : MeasurableEmbedding (Subtype.val : V → H) := hV.isClosedEmbedding_subtypeVal.measurableEmbedding
  have := h.fin
  have : IsFiniteMeasureOnCompacts (ν.comap (Subtype.val : V → H)) := ⟨fun K hK => by
    rw [me.comap_apply]; exact (hK.image continuous_subtype_val).measure_lt_top⟩
  have r : (ν.comap (Subtype.val : V → H)).map Subtype.val = ν := by
    rw [me.map_comap]; erw [Subtype.range_coe_subtype]; exact restrict_eq_self_of_ae_mem h.supp
  have : (ν.comap (Subtype.val : V → H)).IsMulLeftInvariant := ⟨fun g => me.map_injective (by
    rw [map_map me.measurable (measurable_const_mul g), r]
    conv_rhs => rw [← h.left g g.2, ← r, map_map (measurable_const_mul _) me.measurable]
    rfl)⟩
  have k := isMulLeftInvariant_eq_smul (ν.comap (Subtype.val : V → H)) α
  refine ⟨haarScalarFactor (ν.comap Subtype.val) α, fun z => h.ne ?_, ENNReal.coe_ne_top, ?_⟩
  · rw [← r, k, ENNReal.coe_eq_zero.1 z]; simp
  · conv_lhs => rw [← r, k]
    exact Measure.map_smul _ me.measurable.aemeasurable
theorem isProportionalMeasure_convolution_subgroup_haar {A B : Subgroup H} (hA : IsClosed (A : Set H)) (hB : IsCompact (B : Set H)) (u : ∀ g, ∃ a ∈ A, ∃ b ∈ B, g = a * b)
    (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (α : Measure A) [α.IsHaarMeasure] (β : Measure B)
    [β.IsHaarMeasure] [β.IsInvInvariant] : IsProportionalMeasure μ (α.map Subtype.val ∗ₘ β.map Subtype.val) := by
  have := locallyCompactSpace_closed_subgroup hA
  have := locallyCompactSpace_closed_subgroup hB.isClosed
  have e : {g | ∃ a ∈ A, ∃ b ∈ B, g = a * b} = univ := eq_univ_of_forall u
  obtain ⟨c, p, q, h⟩ := inProdHaar H A B μ α β hA hB.isClosed (hB.inter_left hA) (e ▸ isOpen_univ) ‹_› ‹_› ‹_› ‹_›
  refine ⟨c, p, q, ext_of_lintegral _ fun φ hφ => ?_⟩
  have := h φ hφ
  rw [e, setLIntegral_univ] at this
  rw [this, lintegral_smul_measure, lintegral_mconv hφ, lintegral_map (by fun_prop) measurable_subtype_coe, smul_eq_mul]
  congr 2; funext a
  rw [lintegral_map (by fun_prop) measurable_subtype_coe]
  exact lintegral_inv_eq_self (fun b : B => φ (a.1 * b.1))
variable {N : Subgroup H} (hN : IsClosed (N : Set H)) (α : Measure N) [α.IsHaarMeasure] [α.IsMulRightInvariant]
include hN
theorem quot_l [SFinite m] [SFinite m'] (h : IsProportionalMeasure (α.map Subtype.val ∗ₘ m) (α.map Subtype.val ∗ₘ m')) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : H → ℝ≥0∞, Measurable f → (∀ x ∈ N, ∀ g, f (x * g) = f g) →
      ∫⁻ g, f g ∂m = c * ∫⁻ g, f g ∂m' := by
  have := locallyCompactSpace_closed_subgroup hN
  obtain ⟨β, b1, b2⟩ := inBruhat H N hN α inferInstance inferInstance
  have mb : Measurable fun h => (β h : ℝ≥0∞) := b1.measurable.coe_nnreal_ennreal
  obtain ⟨c, p, q, e⟩ := h
  refine ⟨c, p, q, fun f hf hi => ?_⟩
  have k : ∀ (m : Measure H) [SFinite m], ∫⁻ g, β g * f g ∂(α.map Subtype.val ∗ₘ m) = ∫⁻ g, f g ∂m := fun m _ => by
    rw [lintegral_mconv (f := fun g => β g * f g) (mb.mul hf), lintegral_map (by fun_prop) measurable_subtype_coe,
      lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun g => ?_
    simp only [hi _ (Subtype.prop _)]
    rw [lintegral_mul_const _ (by fun_prop), b2, one_mul]
  rw [← k m, e, lintegral_smul_measure, k, smul_eq_mul]
theorem quot_c [SFinite m] [SFinite m'] (h : IsProportionalMeasure (α.map Subtype.val ∗ₘ m) (α.map Subtype.val ∗ₘ m')) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ f : H → ℂ, Measurable f → (∀ x ∈ N, ∀ g, f (x * g) = f g) →
      ∫ g, f g ∂m = c * ∫ g, f g ∂m' := by
  obtain ⟨c, p, q, e⟩ := quot_l hN α h
  refine ⟨c.toReal, ENNReal.toReal_ne_zero.2 ⟨p, q⟩, fun f hf hi => ?_⟩
  rw [← integral_map (f := fun z => z) hf.aemeasurable aestronglyMeasurable_id,
    ← integral_map (μ := m') (f := fun z => z) hf.aemeasurable aestronglyMeasurable_id, ← Complex.real_smul, ← integral_smul_measure]
  congr 1
  ext s hs
  rw [Measure.smul_apply, map_apply hf hs, map_apply hf hs, ← lintegral_indicator_one (hf hs), ← lintegral_indicator_one (hf hs)]
  exact e (fun y => s.indicator 1 (f y)) ((measurable_one.indicator hs).comp hf) fun u hu y => by rw [hi u hu]
theorem quot_fin [SFinite m] [IsFiniteMeasureOnCompacts μ] (h : IsProportionalMeasure μ (α.map Subtype.val ∗ₘ m)) {C : Set H} (hC : IsCompact C) :
    m ((N : Set H) * C) < ⊤ := by
  have := locallyCompactSpace_closed_subgroup hN
  obtain ⟨c, p, q, e⟩ := h.symm
  obtain ⟨U, U1, U2⟩ := exists_compact_mem_nhds (1 : H)
  have hU := U1.mul hC
  have mU := hU.isClosed.measurableSet
  have pos : α (Subtype.val ⁻¹' U) ≠ 0 := (measure_pos_of_mem_nhds α (continuous_subtype_val.continuousAt (x := (1 : N)) U2)).ne'
  have mS := (hN.mul_right_of_isCompact hC).measurableSet
  have : α (Subtype.val ⁻¹' U) * m ((N : Set H) * C) ≤ (α.map Subtype.val ∗ₘ m) (U * C) := by
    have mI : Measurable ((U * C).indicator (1 : H → ℝ≥0∞)) := measurable_one.indicator mU
    rw [← lintegral_indicator_one mU, lintegral_mconv mI, lintegral_map (by fun_prop) measurable_subtype_coe,
      lintegral_lintegral_swap (by fun_prop), ← setLIntegral_const,
      ← lintegral_indicator mS]
    refine lintegral_mono fun g => ?_
    by_cases hg : g ∈ (N : Set H) * C
    swap; · simp [hg]
    obtain ⟨x, hx, y, hy, rfl⟩ := id hg
    rw [indicator_of_mem hg, ← measure_preimage_mul_right α ⟨x, hx⟩, ← lintegral_indicator_one
      (measurable_mul_const _ (measurable_subtype_coe U1.isClosed.measurableSet))]
    refine lintegral_mono fun z => ?_
    by_cases q : z.1 * x ∈ U
    · rw [indicator_of_mem (show z.1 * (x * y) ∈ U * C from ⟨_, q, y, hy, mul_assoc _ _ _⟩)]
      exact indicator_le_self _ _ z
    · exact (indicator_of_notMem (show z ∉ _ from q) _).trans_le zero_le
  refine lt_top_iff_ne_top.2 fun t => ?_
  rw [t, ENNReal.mul_top pos, e, Measure.smul_apply, top_le_iff] at this
  exact ENNReal.mul_ne_top q hU.measure_lt_top.ne this
omit hN
theorem conv_comm [SFinite ν] [SFinite ν'] {S S' : Set H} (h : ∀ᵐ x ∂ν, x ∈ S) (h' : ∀ᵐ x ∂ν', x ∈ S')
    (c : ∀ x ∈ S, ∀ y ∈ S', x * y = y * x) : ν ∗ₘ ν' = ν' ∗ₘ ν := ext_of_lintegral _ fun φ hφ => by
  rw [lintegral_mconv hφ, lintegral_mconv hφ, lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr_ae (h'.mono fun y hy => lintegral_congr_ae (h.mono fun x hx => ?_))
  simp only [c x hx y hy]
theorem conv_left [SFinite ν] [SFinite ν'] {x} (h : ν.map (x * ·) = ν) : (ν ∗ₘ ν').map (x * ·) = ν ∗ₘ ν' := by
  rw [← dirac_mconv, ← mconv_assoc, dirac_mconv, h]
theorem conv_semi [SFinite ν] [SFinite ν'] {x} (h : ∀ᵐ a ∂ν, ∃ c, ν'.map (c * ·) = ν' ∧ x * a = a * c) :
    (ν ∗ₘ ν').map (x * ·) = ν ∗ₘ ν' := ext_of_lintegral _ fun φ hφ => by
  rw [lintegral_map hφ (measurable_const_mul x), lintegral_mconv (by fun_prop), lintegral_mconv hφ]
  refine lintegral_congr_ae (h.mono fun a ⟨c, e, e'⟩ => ?_)
  beta_reduce
  conv_rhs => rw [← e, lintegral_map (by fun_prop) (measurable_const_mul c)]
  simp only [← mul_assoc, e']
theorem conv_fin [SFinite ν] [SFinite ν'] [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts ν'] {S S' : Set H}
    (h : ∀ᵐ x ∂ν, x ∈ S) (h' : ∀ᵐ x ∂ν', x ∈ S')
    (c : ∀ C, IsCompact C → ∃ C', IsCompact C' ∧ ∀ x ∈ S, ∀ y ∈ S', x * y ∈ C → x ∈ C') :
    IsFiniteMeasureOnCompacts (ν ∗ₘ ν') := ⟨fun C hC => by
  obtain ⟨D, hD, e⟩ := c C hC
  have mC := hC.isClosed.measurableSet
  have hE := hD.inv.mul hC
  rw [← lintegral_indicator_one mC, lintegral_mconv (measurable_one.indicator mC)]
  refine lt_of_le_of_lt (b := ν' (D⁻¹ * C) * ν D) ?_ (ENNReal.mul_lt_top hE.measure_lt_top hD.measure_lt_top)
  rw [← setLIntegral_const, ← lintegral_indicator hD.isClosed.measurableSet]
  refine lintegral_mono_ae (h.mono fun x hx => ?_)
  by_cases p : x ∈ D
  · rw [indicator_of_mem p, ← lintegral_indicator_one hE.isClosed.measurableSet]
    refine lintegral_mono fun y => ?_
    by_cases q : x * y ∈ C
    · rw [indicator_of_mem q, indicator_of_mem (show y ∈ D⁻¹ * C from ⟨x⁻¹, by simpa using p, _, q, by simp⟩)]; rfl
    · simp [q]
  · rw [indicator_of_notMem p, lintegral_congr_ae (g := 0) (h'.mono fun y hy => indicator_of_notMem (fun q => p (e x hx y hy q)) _)]
    simp⟩
theorem conv_ne [SFinite ν'] (h : ν ≠ 0) (h' : ν' ≠ 0) : ν ∗ₘ ν' ≠ 0 := fun z => by
  have := congrArg (· univ) z
  simp only [mconv, map_apply measurable_mul MeasurableSet.univ, preimage_univ, ← univ_prod_univ, prod_prod] at this
  simp [h, h'] at this
theorem conv_supp [SFinite ν'] (hV : IsClosed (V : Set H)) (h : ∀ᵐ x ∂ν, x ∈ V) (h' : ∀ᵐ x ∂ν', x ∈ V) :
    ∀ᵐ x ∂(ν ∗ₘ ν'), x ∈ V := by
  refine (ae_map_iff measurable_mul.aemeasurable hV.measurableSet).2 ((ae_prod_iff_ae_ae (measurable_mul hV.measurableSet)).2 ?_)
  exact h.mono fun x hx => h'.mono fun y hy => mul_mem hx hy
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped ENNReal NNReal Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2 WhittakerFunctionals MeasureTheory.Measure
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {f f' : GG n v → ℂ}
theorem valuationDet_mul (g h : GG n v) : vd (g * h) = vd g + vd h := detValuation_eq_of_norm_det (by
  rw [Units.val_mul, det_mul, norm_mul, norm_det_eq_zpow_neg_detValuation, norm_det_eq_zpow_neg_detValuation, ← zpow_add₀ (residueCard_ne_zero₄ v), neg_add])
theorem vd_eq_zero_of_norm_det_eq_one {g : GG n v} (h : ‖g.val.det‖ = 1) : vd g = 0 := detValuation_eq_of_norm_det (by simpa using h)
theorem valuationDet_eq_zero_of_integral {g : GG n v} (h : g ∈ IntegralGLSubgroup v (Fin n)) : vd g = 0 := vd_eq_zero_of_norm_det_eq_one (norm_det_integralGLSubgroup h)
theorem valuationDet_one : vd (1 : GG n v) = 0 := valuationDet_eq_zero_of_integral (one_mem _)
theorem valuationDet_inv (g : GG n v) : vd g⁻¹ = -vd g := by have := valuationDet_mul g g⁻¹; rw [mul_inv_cancel, valuationDet_one] at this; omega
theorem vd_eq_zero_of_uniT {u : GG n v} (h : UniT u) : vd u = 0 := vd_eq_zero_of_norm_det_eq_one (by rw [WhittakerFunctionals.IsUpperUnitriangular₄.det h, norm_one])
theorem vd_eq_of_det_eq {g : GG n v} {h : GG m v} (e : g.val.det = h.val.det) : vd g = vd h := detValuation_eq_of_norm_det (e ▸ norm_det_eq_zpow_neg_detValuation h)
theorem vd_torus_eq_sum (μ : Fin n → ℤ) : vd (tμ n v μ) = ∑ i, μ i := detValuation_eq_of_norm_det (norm_det_tμ μ)
theorem isLocallyConstant_valuationDet : IsLocallyConstant (vd : GG n v → ℤ) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [(show Continuous fun g : GG n v => x⁻¹ * g by fun_prop).continuousAt.eventually
    (integralGLSubgroup_open.mem_nhds (show x⁻¹ * x ∈ IntegralGLSubgroup v (Fin n) by simp))] with g hg
  have := valuationDet_eq_zero_of_integral hg
  rw [valuationDet_mul, valuationDet_inv] at this; omega
def hN (n : ℕ) (v : Pl F) : Measure (GG n v) := (haarAny (UpperUnipotentGroup n v)).map Subtype.val
instance : LocallyCompactSpace (UpperUnipotentGroup n v) := locallyCompactSpace_closed_subgroup isClosed_unitriangularGroup
instance : (haarAny (UpperUnipotentGroup n v)).IsMulRightInvariant := haar_right_uni isClosed_unitriangularGroup (fun _ h => h) _
instance : SFinite (hN n v) := by unfold hN; infer_instance
instance : SFinite (mN n v) := by unfold mN; infer_instance
theorem pr_haar_hN_comp_mN : IsProportionalMeasure (haarAny (GG n v)) (hN n v ∗ₘ mN n v) := by
  let ν := haarAny (UpperUnipotentGroup n v)
  obtain ⟨c, c0, c1, hc⟩ := iwasawa_integration_formula (haarAny (GG n v)) ν (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) isClosed_unitriangularGroup
    integralGLSubgroup_compact integralGLSubgroup_open (tμ n v) (fun μ => ENNReal.ofReal (δnh v μ ^ 2)⁻¹) (fun μ => by
      obtain ⟨c, h1, h2⟩ := exists_isModulus_unipotent (v := v) μ
      have p := pow_pos (Sph.δnh_pos (v := v) μ) 2
      erw [isMod_any h1 ν integralGLSubgroup_open.measurableSet]
      rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, h2,
        ← ENNReal.ofReal_mul (inv_pos.2 p).le, inv_mul_cancel₀ p.ne', ENNReal.ofReal_one, one_mul]; rfl)
    (fun g => let ⟨x, μ, k, a, b, e⟩ := iwasawa_GL g; ⟨μ, x, b, k, a, e⟩)
    (fun a b x hx k hk e => iwasawa_unique UniT.one hx (one_mem _) hk (by simpa using e))
  refine ⟨c, c0, c1, ext_of_lintegral _ fun φ hφ => ?_⟩
  rw [hc φ hφ, lintegral_smul_measure, lintegral_mconv hφ, hN, lintegral_map (by fun_prop) measurable_subtype_coe,
    lintegral_lintegral_swap (by fun_prop), lm _ (by fun_prop)]
  simp only [mul_assoc, smul_eq_mul]; rfl
theorem mN_NU_mul_lt_top_of_isCompact {C : Set (GG n v)} (h : IsCompact C) : mN n v ((UpperUnipotentGroup n v : Set (GG n v)) * C) < ⊤ :=
  quot_fin isClosed_unitriangularGroup _ pr_haar_hN_comp_mN h
theorem int_of {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] {N C : Set H} {μ : Measure H}
    (hC : IsCompact C) (fin : μ (N * C) < ⊤) {f : H → ℂ} (c : Continuous f) (i : ∀ u ∈ N, ∀ g, ‖f (u * g)‖ = ‖f g‖)
    (s : ∀ g, f g ≠ 0 → g ∈ N * C) [SecondCountableTopology H] : Integrable f μ := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn c.continuousOn
  rw [← integrableOn_iff_integrable_of_support_subset (s := N * C) s]
  refine Measure.integrableOn_of_bounded fin.ne c.aestronglyMeasurable (M := max B 0) (.of_forall fun g => ?_)
  by_cases z : f g = 0
  · simp [z]
  obtain ⟨u, hu, x, hx, rfl⟩ := s g z
  exact (i u hu x).trans_le ((hB x hx).trans (le_max_left _ _))
theorem cut_cont {X : Type} [TopologicalSpace X] {f : X → ℂ} (c : Continuous f) {h : X → ℤ} (l : IsLocallyConstant h) (k : ℤ) :
    Continuous fun x => if h x = k then f x else 0 := by
  have : (fun x => if h x = k then f x else 0) = fun x => (if h x = k then 1 else 0) * f x := funext fun x => by simp
  rw [this]; exact (l.comp fun a => if a = k then (1 : ℂ) else 0).continuous.mul c
def Ok (f : GG n v → ℂ) : Prop := Continuous f ∧ (∀ u, UniT u → ∀ g, f (u * g) = f g) ∧
  ∀ k, ∃ C, IsCompact C ∧ ∀ g, vd g = k → f g ≠ 0 → g ∈ (UpperUnipotentGroup n v : Set (GG n v)) * C
theorem Ok.inv (h : Ok f) (k) (u) (hu : UniT u) (g) :
    (if vd (u * g) = k then f (u * g) else 0) = if vd g = k then f g else 0 := by rw [valuationDet_mul, vd_eq_zero_of_uniT hu, zero_add, h.2.1 u hu]
theorem Ok.int (h : Ok f) (k) : Integrable (fun g => if vd g = k then f g else 0) (mN n v) :=
  let ⟨C, a, b⟩ := h.2.2 k
  int_of a (mN_NU_mul_lt_top_of_isCompact a) (cut_cont h.1 isLocallyConstant_valuationDet k) (fun u hu g => by rw [h.inv k u hu]) fun g z => by
    split_ifs at z with e; exacts [b g e z, (z rfl).elim]
theorem Ok.mul (h : Ok f) (c : Continuous f') (i : ∀ u, UniT u → ∀ g, f' (u * g) = f' g) : Ok fun g => f g * f' g :=
  ⟨h.1.mul c, fun u hu g => by simp only [h.2.1 u hu, i u hu], fun k => let ⟨C, a, b⟩ := h.2.2 k
    ⟨C, a, fun g e z => b g e (left_ne_zero_of_mul z)⟩⟩
theorem Ok.add (h : Ok f) (h' : Ok f') : Ok fun g => f g + f' g :=
  ⟨h.1.add h'.1, fun u hu g => by simp only [h.2.1 u hu, h'.2.1 u hu], fun k => by
    obtain ⟨C, a, b⟩ := h.2.2 k
    obtain ⟨C', a', b'⟩ := h'.2.2 k
    refine ⟨_, a.union a', fun g e z => ?_⟩
    by_cases p : f g = 0
    · exact Set.mul_subset_mul_left Set.subset_union_right (b' g e (by simpa [p] using z))
    · exact Set.mul_subset_mul_left Set.subset_union_left (b g e p)⟩
theorem Ok.rt (h : Ok f) (x) : Ok fun g => f (g * x) :=
  ⟨h.1.comp (continuous_mul_const x), fun u hu g => by simp only [mul_assoc, h.2.1 u hu], fun k => by
    obtain ⟨C, a, b⟩ := h.2.2 (k + vd x)
    refine ⟨_, a.image (continuous_mul_const x⁻¹), fun g e z => ?_⟩
    obtain ⟨u, hu, c, hc, e⟩ := b _ (by rw [valuationDet_mul, e]) z
    exact ⟨u, hu, _, ⟨c, hc, rfl⟩, by simp only at e ⊢; rw [← mul_assoc, e, mul_inv_cancel_right]⟩⟩
theorem Zs_map_add (h : Ok f) (h' : Ok f') : Zs (fun g => f g + f' g) = Zs f + Zs f' := funext fun k => by
  rw [Pi.add_apply, Zs, Zs, Zs, ← integral_add (h.int k) (h'.int k)]
  congr 1; funext g; split_ifs <;> simp
theorem zetaSeriesCoefficient_smul (c : ℂ) (f : GG n v → ℂ) : Zs (fun g => c * f g) = c • Zs f := funext fun k => by
  rw [Pi.smul_apply, Zs, Zs, smul_eq_mul, ← integral_const_mul]
  congr 1; funext g; split_ifs <;> simp
theorem Zs_mul_right_eq_shift (c : Continuous f) (i : ∀ u, UniT u → ∀ g, f (u * g) = f g) (x k) :
    Zs (fun g => f (g * x)) k = Zs f (k + vd x) := by
  rw [Zs, Zs, ← int_inv (cut_cont c isLocallyConstant_valuationDet (k + vd x)) (fun u hu g => by rw [valuationDet_mul, vd_eq_zero_of_uniT hu, zero_add, i u hu]) x]
  congr 1; funext g; exact if_congr (by rw [valuationDet_mul]; omega) rfl rfl
theorem ok_of_torus_support_bounds (c : Continuous f) (i : ∀ u, UniT u → ∀ g, f (u * g) = f g) {L : ℤ}
    (s : (∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n), f (tμ n v μ * k) ≠ 0 → ∀ a, -L ≤ μ a) ∨
      ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n), f (tμ n v μ * k) ≠ 0 → ∀ a, μ a ≤ L) : Ok f := ⟨c, i, fun k => by
  let R : ℤ := |k| + n * |L|
  refine ⟨_, (Set.finite_Icc (fun _ => -R) fun _ => R).isCompact_biUnion fun μ _ =>
    integralGLSubgroup_compact.image (continuous_const_mul (tμ n v μ)), fun g e z => ?_⟩
  obtain ⟨u, μ, κ, hκ, hu, rfl⟩ := iwasawa_GL g
  rw [mul_assoc, i u hu] at z
  rw [valuationDet_mul, valuationDet_mul, vd_eq_zero_of_uniT hu, valuationDet_eq_zero_of_integral hκ, vd_torus_eq_sum, zero_add, add_zero] at e
  refine ⟨u, hu, _, Set.mem_biUnion (x := μ) ?_ ⟨κ, hκ, rfl⟩, (mul_assoc _ _ _).symm⟩
  have l := le_abs_self L
  have l0 := abs_nonneg L
  have k1 := le_abs_self k
  have k2 := neg_abs_le k
  have key : ∀ ν : Fin n → ℤ, (∀ a, -|L| ≤ ν a) → ∀ a, -(n * |L|) ≤ ν a ∧ ν a ≤ ∑ i, ν i + n * |L| := fun ν h a => by
    have p := Finset.single_le_sum (f := fun i => ν i + |L|) (fun i _ => by linarith [h i]) (Finset.mem_univ a)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at p
    have : (1 : ℤ) ≤ n := by exact_mod_cast a.pos
    constructor <;> nlinarith [h a]
  rcases s with s | s
  · have := key μ fun a => by linarith [s μ κ hκ z a]
    exact ⟨fun a => by linarith [(this a).1, abs_nonneg k], fun a => by linarith [(this a).2]⟩
  · have := key (-μ) fun a => by simp only [Pi.neg_apply]; linarith [s μ κ hκ z a]
    simp only [Pi.neg_apply, Finset.sum_neg_distrib] at this
    exact ⟨fun a => by linarith [(this a).2], fun a => by linarith [(this a).1, abs_nonneg k]⟩⟩
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped ENNReal NNReal Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg Jac WhittakerFunctionals MeasureTheory.Measure
section
variable {A : Type} [CommRing A] {n o k o' k' p q : ℕ}
theorem blockInclusion_mul_transpose_add_eq_one (h : p + q = n) : ShiftedInclusionMatrix A n 0 p * (ShiftedInclusionMatrix A n 0 p)ᵀ + ShiftedInclusionMatrix A n p q * (ShiftedInclusionMatrix A n p q)ᵀ = 1 := Matrix.ext fun a b => by
  have := a.2; have := b.2
  rw [Matrix.add_apply, mul_shiftedInclusion_transpose_apply, mul_shiftedInclusion_transpose_apply]; simp only [ShiftedInclusionMatrix, of_apply, one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp
def ComplementaryBlocks (n o k o' k' : ℕ) : Prop := o = 0 ∧ o' = k ∧ k + k' = n ∨ o' = 0 ∧ o = k' ∧ k' + k = n
theorem ComplementaryBlocks.s (h : ComplementaryBlocks n o k o' k') : ShiftedInclusionMatrix A n o k * (ShiftedInclusionMatrix A n o k)ᵀ + ShiftedInclusionMatrix A n o' k' * (ShiftedInclusionMatrix A n o' k')ᵀ = 1 := by
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · exact blockInclusion_mul_transpose_add_eq_one h
  · rw [add_comm]; exact blockInclusion_mul_transpose_add_eq_one h
theorem ComplementaryBlocks.symm (h : ComplementaryBlocks n o k o' k') : ComplementaryBlocks n o' k' o k := Or.symm h
theorem ComplementaryBlocks.mul (h : ComplementaryBlocks n o k o' k') {α β : Type} (X : Matrix α (Fin n) A) (Y : Matrix (Fin n) β A) :
    X * Y = X * ShiftedInclusionMatrix A n o k * ((ShiftedInclusionMatrix A n o k)ᵀ * Y) + X * ShiftedInclusionMatrix A n o' k' * ((ShiftedInclusionMatrix A n o' k')ᵀ * Y) := by
  conv_lhs => rw [← Matrix.one_mul Y, ← h.s]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
theorem ComplementaryBlocks.dec (h : ComplementaryBlocks n o k o' k') {g : GL (Fin n) A} (e : (ShiftedInclusionMatrix A n o k)ᵀ * g.val * ShiftedInclusionMatrix A n o' k' = 0)
    (e' : (ShiftedInclusionMatrix A n o k)ᵀ * (g⁻¹).val * ShiftedInclusionMatrix A n o' k' = 0) : ∃ (a : GL (Fin k) A) (b : GL (Fin k') A) (x : Matrix (Fin k') (Fin k) A),
      a.val = (ShiftedInclusionMatrix A n o k)ᵀ * g.val * ShiftedInclusionMatrix A n o k ∧ b.val = (ShiftedInclusionMatrix A n o' k')ᵀ * g.val * ShiftedInclusionMatrix A n o' k' ∧
      g = eb n o a * eb n o' b * uu n o' o x := by
  have r : o + k ≤ n ∧ o' + k' ≤ n ∧ (o + k ≤ o' ∨ o' + k' ≤ o) := by unfold ComplementaryBlocks at h; omega
  have a1 : ∀ g g' : Matrix (Fin n) (Fin n) A, g * g' = 1 → (ShiftedInclusionMatrix A n o k)ᵀ * g * ShiftedInclusionMatrix A n o' k' = 0 →
      (ShiftedInclusionMatrix A n o k)ᵀ * g * ShiftedInclusionMatrix A n o k * ((ShiftedInclusionMatrix A n o k)ᵀ * g' * ShiftedInclusionMatrix A n o k) = 1 := fun g g' u z => by
    have := h.mul ((ShiftedInclusionMatrix A n o k)ᵀ * g) (g' * ShiftedInclusionMatrix A n o k)
    rw [z, Matrix.zero_mul, add_zero, Matrix.mul_assoc, ← Matrix.mul_assoc g, u, Matrix.one_mul, transpose_shiftedInclusion_mul_self r.1] at this
    rw [Matrix.mul_assoc _ g', ← this]
  have a2 : ∀ g g' : Matrix (Fin n) (Fin n) A, g * g' = 1 → (ShiftedInclusionMatrix A n o k)ᵀ * g' * ShiftedInclusionMatrix A n o' k' = 0 →
      (ShiftedInclusionMatrix A n o' k')ᵀ * g * ShiftedInclusionMatrix A n o' k' * ((ShiftedInclusionMatrix A n o' k')ᵀ * g' * ShiftedInclusionMatrix A n o' k') = 1 := fun g g' u z => by
    have := h.mul ((ShiftedInclusionMatrix A n o' k')ᵀ * g) (g' * ShiftedInclusionMatrix A n o' k')
    rw [← Matrix.mul_assoc (ShiftedInclusionMatrix A n o k)ᵀ, z, Matrix.mul_zero, zero_add, Matrix.mul_assoc, ← Matrix.mul_assoc g, u,
      Matrix.one_mul, transpose_shiftedInclusion_mul_self r.2.1] at this
    rw [Matrix.mul_assoc _ g', ← this]
  let b : GL (Fin k') A := ⟨_, _, a2 _ _ g.mul_inv e', a2 _ _ g.inv_mul e⟩
  refine ⟨⟨_, _, a1 _ _ g.mul_inv e, a1 _ _ g.inv_mul e'⟩, b, (b⁻¹).val * ((ShiftedInclusionMatrix A n o' k')ᵀ * g.val * ShiftedInclusionMatrix A n o k), rfl, rfl,
    Units.ext ?_⟩
  have hb : ∀ X : Matrix (Fin k') (Fin n) A, b.val * ((b⁻¹).val * X) = X := fun X => by rw [← Matrix.mul_assoc]; simp
  have eb' : b.val = (ShiftedInclusionMatrix A n o' k')ᵀ * (g.val * ShiftedInclusionMatrix A n o' k') := Matrix.mul_assoc _ _ _
  have s := h.s (A := A)
  have e2 : ShiftedInclusionMatrix A n o k * ((ShiftedInclusionMatrix A n o k)ᵀ * (g.val * (ShiftedInclusionMatrix A n o' k' * (ShiftedInclusionMatrix A n o' k')ᵀ))) = 0 := by
    simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc _ _ g.val, Matrix.mul_assoc (ShiftedInclusionMatrix A n o k), e]; simp
  have t : g.val = (ShiftedInclusionMatrix A n o k * (ShiftedInclusionMatrix A n o k)ᵀ + ShiftedInclusionMatrix A n o' k' * (ShiftedInclusionMatrix A n o' k')ᵀ) * g.val *
    (ShiftedInclusionMatrix A n o k * (ShiftedInclusionMatrix A n o k)ᵀ + ShiftedInclusionMatrix A n o' k' * (ShiftedInclusionMatrix A n o' k')ᵀ) := by rw [s]; simp
  obtain ⟨r1, r2, r3⟩ := r
  simp (disch := omega) only [Units.val_mul, blockEmbed_val, blockUnipotent_val₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero, transpose_shiftedInclusion_mul_cancel,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.sub_mul, Matrix.mul_sub, hb, sub_zero]
  rw [eb']
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, e2] at t ⊢
  rw [← s]; nth_rewrite 1 [t]; abel
theorem ComplementaryBlocks.bk (h : ComplementaryBlocks n o k o' k') (a : GL (Fin k) A) (b : GL (Fin k') A) (x : Matrix (Fin k') (Fin k) A) :
    (ShiftedInclusionMatrix A n o k)ᵀ * (eb n o a * eb n o' b * uu n o' o x).val * ShiftedInclusionMatrix A n o k = a.val ∧
    (ShiftedInclusionMatrix A n o' k')ᵀ * (eb n o a * eb n o' b * uu n o' o x).val * ShiftedInclusionMatrix A n o' k' = b.val ∧
    (ShiftedInclusionMatrix A n o k)ᵀ * (eb n o a * eb n o' b * uu n o' o x).val * ShiftedInclusionMatrix A n o' k' = 0 ∧
    (ShiftedInclusionMatrix A n o' k')ᵀ * (eb n o a * eb n o' b * uu n o' o x).val * ShiftedInclusionMatrix A n o k = b.val * x := by
  obtain ⟨r1, r2, r3⟩ : o + k ≤ n ∧ o' + k' ≤ n ∧ (o + k ≤ o' ∨ o' + k' ≤ o) := by unfold ComplementaryBlocks at h; omega
  simp (disch := omega) only [Units.val_mul, blockEmbed_val, blockUnipotent_val₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_shiftedInclusion_mul_mul_eq_zero, transpose_shiftedInclusion_mul_cancel,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.sub_mul, Matrix.mul_sub, sub_zero, transpose_shiftedInclusion_mul_self, transpose_shiftedInclusion_mul_eq_zero, zero_add]
  simp
theorem ComplementaryBlocks.inv (h : ComplementaryBlocks n o k o' k') (a : GL (Fin k) A) (b : GL (Fin k') A) (x : Matrix (Fin k') (Fin k) A) :
    (eb n o a * eb n o' b * uu n o' o x)⁻¹ = eb n o a⁻¹ * eb n o' b⁻¹ * uu n o' o (-(b.val * x * (a⁻¹).val)) := by
  obtain ⟨r1, r2, r3⟩ : o + k ≤ n ∧ o' + k' ≤ n ∧ (o + k ≤ o' ∨ o' + k' ≤ o) := by unfold ComplementaryBlocks at h; omega
  rw [← blockUnipotent_inv₂, inv_eq_iff_eq_inv, _root_.mul_inv_rev, inv_inv, _root_.mul_inv_rev, ← map_inv, ← map_inv, inv_inv, inv_inv,
    ← eb_mul_eb_comm r1 r2 r3, ← mul_assoc, uu_mul_eb_eq_eb_mul_uu_right r1 r3, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, mul_assoc, mul_assoc,
    eb_mul_uu_eq_uu_mul_left r2 r3.symm]
def bk (o k o' k' : ℕ) (g : Matrix (Fin n) (Fin n) A) : Matrix (Fin k) (Fin k') A := (ShiftedInclusionMatrix A n o k)ᵀ * g * ShiftedInclusionMatrix A n o' k'
theorem matrixBlock_apply (h : o + k ≤ n) (h' : o' + k' ≤ n) (g : Matrix (Fin n) (Fin n) A) (a b) :
    bk o k o' k' g a b = g ⟨o + a, by omega⟩ ⟨o' + b, by omega⟩ := by rw [bk, mul_Q h', shiftedInclusion_transpose_mul_apply h]
theorem continuous_matrixBlock [TopologicalSpace A] [IsTopologicalRing A] : Continuous (bk o k o' k' : Matrix (Fin n) (Fin n) A → _) := by
  unfold bk; fun_prop
theorem sig_meas {X Y : Type} [TopologicalSpace X] [SigmaCompactSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} (h : Continuous f) : MeasurableSet (Set.range f) := by
  rw [← Set.image_univ, ← iUnion_compactCovering, Set.image_iUnion]
  exact MeasurableSet.iUnion fun i => ((isCompact_compactCovering X i).image h).measurableSet
end
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n o k o' k' p q : ℕ}
theorem cpt_gl {S S' : Set (Matrix (Fin n) (Fin n) (Fv F v))} (h : IsCompact S) (h' : IsCompact S') :
    IsCompact {g : GG n v | g.val ∈ S ∧ (g⁻¹).val ∈ S'} :=
  Units.isClosedEmbedding_embedProduct.isCompact_preimage (h.prod (h'.image MulOpposite.continuous_op)) |>.of_isClosed_subset
    ((h.isClosed.preimage Units.continuous_val).inter (h'.isClosed.preimage Units.continuous_coe_inv))
    fun g e => ⟨e.1, _, e.2, rfl⟩
theorem exists_isCompact_diagonalBlock (o k : ℕ) {C : Set (GG n v)} (h : IsCompact C) : ∃ D : Set (GG k v), IsCompact D ∧ ∀ g ∈ C, ∀ a : GG k v,
    bk o k o k g.val = a.val → bk o k o k (g⁻¹).val = (a⁻¹).val → a ∈ D := by
  have c1 := Units.continuous_val (M := Matrix (Fin n) (Fin n) (Fv F v))
  have c2 := Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) (Fv F v))
  have d1 : Continuous fun g : GG n v => bk o k o k g.val := continuous_matrixBlock.comp c1
  have d2 : Continuous fun g : GG n v => bk o k o k (g⁻¹).val := continuous_matrixBlock.comp c2
  exact ⟨_, cpt_gl (h.image d1) (h.image d2), fun g hg a e e' => ⟨⟨g, hg, e⟩, g, hg, e'⟩⟩
theorem ComplementaryBlocks.cpt (h : ComplementaryBlocks n o k o' k') {C : Set (GG n v)} (hC : IsCompact C) : ∃ (D : Set (GG k v)) (D' : Set (GG k' v)),
    IsCompact D ∧ IsCompact D' ∧ ∀ a b (x : Matrix (Fin k') (Fin k) (Fv F v)), eb n o a * eb n o' b * uu n o' o x ∈ C → a ∈ D ∧ b ∈ D' := by
  obtain ⟨D, c, d⟩ := exists_isCompact_diagonalBlock o k hC
  obtain ⟨D', c', d'⟩ := exists_isCompact_diagonalBlock o' k' hC
  exact ⟨D, D', c, c', fun a b x e => ⟨d _ e a (h.bk a b x).1 (by rw [h.inv]; exact (h.bk _ _ _).1),
    d' _ e b (h.bk a b x).2.1 (by rw [h.inv]; exact (h.bk _ _ _).2.1)⟩⟩
def uM (v : Pl F) (n o o' k k' : ℕ) : Measure (GG n v) := (mM v k k').map fun x => uu n o o' (of x)
theorem continuous_blockUnipotent_of : Continuous fun x : Fin k → Fin k' → Fv F v => uu n o o' (of x) := continuous_blockUnipotent₂
instance : SFinite (uM v n o o' k k') := by unfold uM; infer_instance
theorem map_uM_mul_left (x : Matrix (Fin k) (Fin k') (Fv F v)) : (uM v n o o' k k').map (uu n o o' x * ·) = uM v n o o' k k' := by
  rw [uM, map_map (measurable_const_mul _) continuous_blockUnipotent_of.measurable]
  conv_rhs => rw [← map_add_left_eq_self (mM v k k') (of.symm x), map_map continuous_blockUnipotent_of.measurable (measurable_const_add _)]
  congr 1; funext y; exact (blockUnipotent_add₂ _ _).symm
theorem isLeftHaarOnSubgroup_block_product (h : ComplementaryBlocks n o k o' k') {S : Subgroup (GG k v)} {S' : Subgroup (GG k' v)} {α β} [SFinite α] [SFinite β] (a : IsLeftHaarOnSubgroup S α)
    (b : IsLeftHaarOnSubgroup S' β) {V : Subgroup (GG n v)} (hV : IsClosed (V : Set (GG n v)))
    (e : ∀ g, g ∈ V ↔ ∃ x ∈ S, ∃ y ∈ S', g = eb n o x * eb n o' y) : IsLeftHaarOnSubgroup V (α.map (eb n o) ∗ₘ β.map (eb n o')) := by
  obtain ⟨r1, r2, r3⟩ : o + k ≤ n ∧ o' + k' ≤ n ∧ (o + k ≤ o' ∨ o' + k' ≤ o) := by unfold ComplementaryBlocks at h; omega
  have m1 := (continuous_eb (n := n) (o := o) (k := k) (A := Fv F v)).measurable
  have m2 := (continuous_eb (n := n) (o := o') (k := k') (A := Fv F v)).measurable
  have := a.fin; have := b.fin
  have : IsFiniteMeasureOnCompacts (α.map (eb n o)) := ⟨fun C hC => by
    obtain ⟨D, D', c, -, d⟩ := h.cpt hC
    rw [map_apply m1 hC.isClosed.measurableSet]
    exact (measure_mono fun x hx => (d x 1 0 (by simpa [blockUnipotent_zero₃] using hx)).1).trans_lt c.measure_lt_top⟩
  have : IsFiniteMeasureOnCompacts (β.map (eb n o')) := ⟨fun C hC => by
    obtain ⟨D, D', -, c, d⟩ := h.cpt hC
    rw [map_apply m2 hC.isClosed.measurableSet]
    exact (measure_mono fun x hx => (d 1 x 0 (by simpa [blockUnipotent_zero₃] using hx)).2).trans_lt c.measure_lt_top⟩
  have cl : ∀ {o k}, o + k ≤ n → MeasurableSet (Set.range (eb n o : GG k v → GG n v)) := fun {o k} r =>
    sig_meas continuous_eb
  have s1 := ae_map_mem_range (f := (eb n o : GG k v → _)) (cl r1) (μ := α) m1.aemeasurable
  have s2 := ae_map_mem_range (f := (eb n o' : GG k' v → _)) (cl r2) (μ := β) m2.aemeasurable
  have cm := conv_comm s1 s2 (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact eb_mul_eb_comm r1 r2 r3 x y)
  have l : ∀ {o k} {S : Subgroup (GG k v)} {α}, IsLeftHaarOnSubgroup S α → ∀ x ∈ S, (α.map (eb n o)).map (eb n o x * ·) = α.map (eb n o) :=
    fun {o k S α} a x hx => by
      conv_rhs => rw [← a.left x hx, map_map continuous_eb.measurable (measurable_const_mul _)]
      rw [map_map (measurable_const_mul _) continuous_eb.measurable]; congr 1; funext y; exact (map_mul _ _ _).symm
  refine ⟨conv_supp hV ((ae_map_iff m1.aemeasurable hV.measurableSet).2 (Filter.Eventually.mono a.supp fun x hx =>
    (e _).2 ⟨x, hx, 1, one_mem _, by simp⟩)) ((ae_map_iff m2.aemeasurable hV.measurableSet).2 (Filter.Eventually.mono b.supp
    fun x hx => (e _).2 ⟨1, one_mem _, x, hx, by simp⟩)), fun g hg => ?_, conv_fin s1 s2 fun C hC => ?_,
    conv_ne ((map_ne_zero_iff m1.aemeasurable).2 a.ne) ((map_ne_zero_iff m2.aemeasurable).2 b.ne)⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := (e g).1 hg
    rw [show (eb n o x * eb n o' y * ·) = (eb n o x * ·) ∘ (eb n o' y * ·) from funext fun _ => mul_assoc _ _ _,
      ← map_map (measurable_const_mul _) (measurable_const_mul _), cm, conv_left (l b y hy), ← cm, conv_left (l a x hx)]
  · obtain ⟨D, D', c, -, d⟩ := h.cpt hC
    refine ⟨_, c.image (continuous_eb (n := n) (o := o)), ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ z
    exact ⟨x, (d x y 0 (by simpa [blockUnipotent_zero₃] using z)).1, rfl⟩
theorem isLeftHaarOnSubgroup_mul_blockUnipotent (h : ComplementaryBlocks n o k o' k') {M V : Subgroup (GG n v)} {ν} [SFinite ν] (a : IsLeftHaarOnSubgroup M ν) (hM : ∀ g ∈ M, ∃ (x : GG k v) (y : GG k' v), g = eb n o x * eb n o' y)
    (hV : IsClosed (V : Set (GG n v))) (e : ∀ g, g ∈ V ↔ ∃ x ∈ M, ∃ y : Matrix (Fin k') (Fin k) (Fv F v), g = x * uu n o' o y) :
    IsLeftHaarOnSubgroup V (ν ∗ₘ uM v n o' o k' k) := by
  obtain ⟨r1, r2, r3⟩ : o + k ≤ n ∧ o' + k' ≤ n ∧ (o + k ≤ o' ∨ o' + k' ≤ o) := by unfold ComplementaryBlocks at h; omega
  have m1 := (continuous_blockUnipotent_of (v := v) (n := n) (o := o') (o' := o) (k := k') (k' := k)).measurable
  have := a.fin
  have : IsFiniteMeasureOnCompacts (uM v n o' o k' k) := ⟨fun C hC => by
    have c1 := Units.continuous_val (M := Matrix (Fin n) (Fin n) (Fv F v))
    have c2 : Continuous fun g : GG n v => bk o' k' o k g.val := continuous_matrixBlock.comp c1
    rw [uM, map_apply m1 hC.isClosed.measurableSet]
    have c3 : IsCompact (X := Fin k' → Fin k → Fv F v) _ := hC.image c2
    refine (measure_mono fun x hx => ?_).trans_lt c3.measure_lt_top
    have := (h.bk 1 1 (of x)).2.2.2
    simp only [map_one, one_mul, Units.val_one, Matrix.one_mul] at this
    exact ⟨uu n o' o (of x), hx, this⟩⟩
  have s2 : ∀ᵐ g ∂uM v n o' o k' k, g ∈ Set.range fun x => uu n o' o (of x) :=
    ae_map_mem_range (sig_meas continuous_blockUnipotent_of) m1.aemeasurable
  refine ⟨conv_supp hV (Filter.Eventually.mono a.supp fun x hx => (e _).2 ⟨x, hx, 0, by simp [blockUnipotent_zero₃]⟩)
    (s2.mono (by rintro _ ⟨x, rfl⟩; exact (e _).2 ⟨1, one_mem _, _, (one_mul _).symm⟩)), fun g hg => ?_,
    conv_fin a.supp s2 fun C hC => ?_, conv_ne a.ne ((map_ne_zero_iff m1.aemeasurable).2 (NeZero.ne _))⟩
  · obtain ⟨x, hx, y, rfl⟩ := (e g).1 hg
    rw [show (x * uu n o' o y * ·) = (x * ·) ∘ (uu n o' o y * ·) from funext fun _ => mul_assoc _ _ _,
      ← map_map (measurable_const_mul _) (measurable_const_mul _), conv_semi, conv_left (a.left x hx)]
    refine Filter.Eventually.mono a.supp fun z hz => ?_
    obtain ⟨s, t, rfl⟩ := hM z hz
    refine ⟨_, map_uM_mul_left ((t⁻¹).val * (y * s.val)), ?_⟩
    rw [← mul_assoc, uu_mul_eb_eq_eb_mul_uu_right r1 r3, mul_assoc, mul_assoc, eb_mul_uu_eq_uu_mul_left r2 r3.symm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  · obtain ⟨D, D', c, c', d⟩ := h.cpt hC
    refine ⟨_, (c.image (continuous_eb (n := n) (o := o))).mul (c'.image (continuous_eb (n := n) (o := o'))), ?_⟩
    rintro z hz _ ⟨y, rfl⟩ w
    obtain ⟨s, t, rfl⟩ := hM z hz
    exact ⟨_, ⟨s, (d _ _ _ w).1, rfl⟩, _, ⟨t, (d _ _ _ w).2, rfl⟩, rfl⟩
def LowerTwoBlockParabolic (v : Pl F) (n p : ℕ) : Subgroup (GG n v) := weightParabolicGL v fun a : Fin n => if a.val < p then 0 else 1
theorem mem_lowerParabolic_iff (h : p + q = n) {g : GG n v} : g ∈ LowerTwoBlockParabolic v n p ↔ bk 0 p p q g.val = 0 :=
  ⟨fun e => Matrix.ext fun a b => by
    rw [matrixBlock_apply (by omega) h.le]; exact e _ _ (by simp), fun e a b l => by
    have := b.2
    have l' : a.val < p ∧ p ≤ b.val := by dsimp only at l; split_ifs at l <;> omega
    have := congrFun (congrFun e ⟨a, l'.1⟩) ⟨b - p, by omega⟩
    rw [matrixBlock_apply (by omega) h.le] at this
    simpa [Nat.add_sub_cancel' l'.2] using this⟩
theorem isClosed_PL : IsClosed (LowerTwoBlockParabolic v n p : Set (GG n v)) := (glD v (Fin n)).P_closed _
theorem mem_PL_iff_exists_block_decomposition (h : p + q = n) {g : GG n v} : g ∈ LowerTwoBlockParabolic v n p ↔
    ∃ (a : GG p v) (b : GG q v) (x : Matrix (Fin q) (Fin p) (Fv F v)), g = eb n 0 a * eb n p b * uu n p 0 x := by
  have c : ComplementaryBlocks n 0 p p q := .inl ⟨rfl, rfl, h⟩
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨a, b, x, -, -, r⟩ := c.dec ((mem_lowerParabolic_iff h).1 e) ((mem_lowerParabolic_iff h).1 (inv_mem e)); exact ⟨a, b, x, r⟩
  · rintro ⟨a, b, x, rfl⟩; exact (mem_lowerParabolic_iff h).2 (c.bk a b x).2.2.1
theorem unitriangular_diagonalBlock (h : o + k ≤ n) {g : GG n v} (u : UniT g) {a : GG k v} (e : a.val = bk o k o k g.val) :
    UniT a := fun i j l => by
  rw [e, matrixBlock_apply h h, u _ _ (Nat.add_le_add_left l o)]; simp [one_apply, Fin.ext_iff]
theorem N_dec (h : p + q = n) {g : GG n v} (u : UniT g) : ∃ (a : GG p v) (b : GG q v) (x : Matrix (Fin p) (Fin q) (Fv F v)),
    UniT a ∧ UniT b ∧ g = eb n 0 a * eb n p b * uu n 0 p x := by
  have c : ComplementaryBlocks n p q 0 p := .inr ⟨rfl, rfl, h⟩
  have z : ∀ g : GG n v, UniT g → bk p q 0 p g.val = 0 := fun g u => Matrix.ext fun a b => by
    have := b.2
    rw [matrixBlock_apply h.le (by omega), u _ _ (by simp [Fin.le_def]; omega), one_apply_ne (by simp [Fin.ext_iff]; omega)]; rfl
  obtain ⟨b, a, x, e, e', r⟩ := c.dec (z g u) (z _ ((UpperUnipotentGroup n v).inv_mem u))
  exact ⟨a, b, x, unitriangular_diagonalBlock (by omega) u e', unitriangular_diagonalBlock h.le u e, by rw [r, eb_mul_eb_comm h.le (by omega) (by omega)]⟩
def N0 (v : Pl F) (n p : ℕ) : Subgroup (GG n v) := UpperUnipotentGroup n v ⊓ LowerTwoBlockParabolic v n p
theorem N0_closed : IsClosed (N0 v n p : Set (GG n v)) := isClosed_unitriangularGroup.inter isClosed_PL
theorem mem_N0 (h : p + q = n) {g : GG n v} : g ∈ N0 v n p ↔ ∃ a ∈ UpperUnipotentGroup p v, ∃ b ∈ UpperUnipotentGroup q v, g = eb n 0 a * eb n p b := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨a, b, x, ua, ub, rfl⟩ := N_dec h e.1
    have c : ComplementaryBlocks n p q 0 p := .inr ⟨rfl, rfl, h⟩
    have := (mem_lowerParabolic_iff h).1 e.2
    rw [← eb_mul_eb_comm h.le (by omega) (by omega), bk, (c.bk b a x).2.2.2] at this
    have : x = 0 := by simpa [← Matrix.mul_assoc] using congrArg ((a⁻¹).val * ·) this
    exact ⟨a, ua, b, ub, by rw [this, blockUnipotent_zero₃, mul_one]⟩
  · rintro ⟨a, ua, b, ub, rfl⟩
    exact ⟨(uniT_eb (by omega) ua).mul (uniT_eb h.le ub), (mem_PL_iff_exists_block_decomposition h).2 ⟨a, b, 0, by rw [blockUnipotent_zero₃, mul_one]⟩⟩
instance : LocallyCompactSpace (N0 v n p) := locallyCompactSpace_closed_subgroup N0_closed
instance : (haarAny (N0 v n p)).IsMulRightInvariant := haar_right_uni N0_closed (fun _ h => h.1) _
def h0 (v : Pl F) (n p : ℕ) : Measure (GG n v) := (haarAny (N0 v n p)).map Subtype.val
theorem isLeftHaarOnSubgroup_haarAny {V : Subgroup (GG n v)} (hV : IsClosed (V : Set (GG n v))) : IsLeftHaarOnSubgroup V ((haarAny V).map Subtype.val) := by
  have := locallyCompactSpace_closed_subgroup hV
  have : (haarAny V).IsHaarMeasure := inferInstance
  have me : MeasurableEmbedding (Subtype.val : V → GG n v) := hV.isClosedEmbedding_subtypeVal.measurableEmbedding
  refine ⟨by rw [me.map_apply]; rw [show Subtype.val ⁻¹' (V : Set (GG n v))ᶜ = (∅ : Set V) by ext x; simp, measure_empty], fun x hx => ?_, ⟨fun C hC => ?_⟩,
    (map_ne_zero_iff me.measurable.aemeasurable).2 (NeZero.ne _)⟩
  · conv_rhs => rw [← map_mul_left_eq_self (haarAny V) ⟨x, hx⟩, map_map me.measurable (measurable_const_mul _)]
    rw [map_map (measurable_const_mul _) me.measurable]; rfl
  · rw [me.map_apply]; exact (hV.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top
theorem isProportionalMeasure_leviUnipotent (h : p + q = n) : IsProportionalMeasure ((hN p v).map (eb n 0) ∗ₘ (hN q v).map (eb n p)) (h0 v n p) :=
  (isLeftHaarOnSubgroup_block_product (.inl ⟨rfl, rfl, h⟩) (isLeftHaarOnSubgroup_haarAny isClosed_unitriangularGroup) (isLeftHaarOnSubgroup_haarAny isClosed_unitriangularGroup) N0_closed fun _ => mem_N0 h).pr N0_closed _
theorem pr_hN_h0_comp_uM (h : p + q = n) : IsProportionalMeasure (hN n v) (h0 v n p ∗ₘ uM v n 0 p p q) := by
  refine ((isLeftHaarOnSubgroup_mul_blockUnipotent (.inr ⟨rfl, rfl, h⟩) (isLeftHaarOnSubgroup_haarAny N0_closed) (fun g e => ?_) isClosed_unitriangularGroup fun g => ⟨fun e => ?_, ?_⟩).pr isClosed_unitriangularGroup _).symm
  · obtain ⟨a, -, b, -, rfl⟩ := (mem_N0 h).1 e; exact ⟨b, a, eb_mul_eb_comm (by omega) h.le (by omega) _ _⟩
  · obtain ⟨a, b, x, ua, ub, rfl⟩ := N_dec h e; exact ⟨_, (mem_N0 h).2 ⟨a, ua, b, ub, rfl⟩, x, rfl⟩
  · rintro ⟨x, hx, y, rfl⟩; exact hx.1.mul (blockUnipotent_unitriangular (by omega) y)
def integralSubgroupMeasure (v : Pl F) (n : ℕ) : Measure (GG n v) := (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ).map Subtype.val
instance : SFinite (integralSubgroupMeasure v n) := by unfold integralSubgroupMeasure; infer_instance
def m1 (v : Pl F) (n p q : ℕ) : Measure (GG n v) := uM v n 0 p p q ∗ₘ mN n v
def m2 (v : Pl F) (n p q : ℕ) : Measure (GG n v) :=
  (mN p v).map (eb n 0) ∗ₘ (mN q v).map (eb n p) ∗ₘ uM v n p 0 q p ∗ₘ integralSubgroupMeasure v n
instance : SFinite (m1 v n p q) := by unfold m1; infer_instance
instance : SFinite (m2 v n p q) := by unfold m2; infer_instance
instance : SFinite (h0 v n p) := by unfold h0; infer_instance
theorem isProportionalMeasure_haar_first_decomposition (h : p + q = n) : IsProportionalMeasure (haarAny (GG n v)) (h0 v n p ∗ₘ m1 v n p q) := by
  rw [m1, ← mconv_assoc]; exact pr_haar_hN_comp_mN.trans (pr_hN_h0_comp_uM h).cl
theorem iwasawa_decomposition_PL (g : GG n v) : ∃ a ∈ LowerTwoBlockParabolic v n p, ∃ b ∈ IntegralGLSubgroup v (Fin n), g = a * b := by
  obtain ⟨u, μ, κ, hκ, hu, e⟩ := iwasawa_GL (Jn n _ * g)
  refine ⟨Jn n _ * (u * tμ n v μ) * Jn n _, fun a b l => ?_, Jn n _ * κ, mul_mem Jn_mem_integralGL hκ, ?_⟩
  · have l' : a < b := by dsimp only at l; split_ifs at l <;> omega
    simp only [Units.val_mul, mul_apply, Jn_val, tμ, diagonalGL_val, diagonal_apply]
    simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with z
    · rw [hu a.rev x (by rw [← Fin.rev_le_rev, ← z, Fin.rev_rev]; exact l'.le), one_apply_ne (by rintro rfl; simp [z] at l'), zero_mul]
    · rfl
  · rw [mul_assoc, ← mul_assoc (Jn n _) (Jn n _), Jn_mul_self_eq_one, one_mul, mul_assoc, ← e, ← mul_assoc, Jn_mul_self_eq_one, one_mul]
theorem isProportionalMeasure_haar_second_decomposition (h : p + q = n) : IsProportionalMeasure (haarAny (GG n v)) (h0 v n p ∗ₘ m2 v n p q) := by
  have c : ComplementaryBlocks n 0 p p q := .inl ⟨rfl, rfl, h⟩
  have t : ∀ k, IsLeftHaarOnSubgroup ⊤ (haarAny (GG k v)) := fun k => ⟨by simp, fun x _ => map_mul_left_eq_self _ x, inferInstance, NeZero.ne _⟩
  let M : Subgroup (GG n v) := LowerTwoBlockParabolic v n p ⊓ weightParabolicGL v fun a : Fin n => if a.val < p then 1 else 0
  have eM : ∀ g, g ∈ M ↔ ∃ x ∈ (⊤ : Subgroup (GG p v)), ∃ y ∈ (⊤ : Subgroup (GG q v)), g = eb n 0 x * eb n p y := fun g => by
    have z : ∀ g : GG n v, (g ∈ weightParabolicGL v fun a : Fin n => if a.val < p then 1 else 0) ↔
        bk p q 0 p g.val = 0 := fun g => ⟨fun e => Matrix.ext fun a b => by
      rw [matrixBlock_apply h.le (by omega)]; exact e _ _ (by simp), fun e a b l => by
      have := a.2
      have l' : b.val < p ∧ p ≤ a.val := by dsimp only at l; split_ifs at l <;> omega
      have := congrFun (congrFun e ⟨a - p, by omega⟩) ⟨b, l'.1⟩
      rw [matrixBlock_apply h.le (by omega)] at this
      simpa [Nat.add_sub_cancel' l'.2] using this⟩
    refine ⟨fun e => ?_, ?_⟩
    · obtain ⟨a, b, x, rfl⟩ := (mem_PL_iff_exists_block_decomposition h).1 e.1
      have := (z _).1 e.2
      rw [bk, (c.bk a b x).2.2.2] at this
      have : x = 0 := by simpa [← Matrix.mul_assoc] using congrArg ((b⁻¹).val * ·) this
      exact ⟨a, trivial, b, trivial, by rw [this, blockUnipotent_zero₃, mul_one]⟩
    · rintro ⟨a, -, b, -, rfl⟩
      exact ⟨(mem_PL_iff_exists_block_decomposition h).2 ⟨a, b, 0, by rw [blockUnipotent_zero₃, mul_one]⟩, (z _).2 (by simpa [blockUnipotent_zero₃, bk] using (c.bk a b 0).2.2.2)⟩
  have sf : ∀ k, SFinite (haarAny (GG k v)) := fun k => inferInstance
  have l := isLeftHaarOnSubgroup_mul_blockUnipotent c (isLeftHaarOnSubgroup_block_product c (t p) (t q) (isClosed_PL.inter ((glD v (Fin n)).P_closed _)) eM)
    (fun g e => let ⟨a, _, b, _, r⟩ := (eM g).1 e; ⟨a, b, r⟩) isClosed_PL fun g => (mem_PL_iff_exists_block_decomposition h).trans
      ⟨fun ⟨a, b, x, r⟩ => ⟨_, (eM _).2 ⟨a, trivial, b, trivial, rfl⟩, x, r⟩, fun ⟨_, e, x, r⟩ =>
        let ⟨a, _, b, _, r'⟩ := (eM _).1 e; ⟨a, b, x, r' ▸ r⟩⟩
  have := locallyCompactSpace_closed_subgroup (isClosed_PL (v := v) (n := n) (p := p))
  suffices A : IsProportionalMeasure ((haarAny (GG p v)).map (eb n 0) ∗ₘ (haarAny (GG q v)).map (eb n p))
      (h0 v n p ∗ₘ ((mN p v).map (eb n 0) ∗ₘ (mN q v).map (eb n p))) by
    have := (isProportionalMeasure_convolution_subgroup_haar (isClosed_PL (p := p)) integralGLSubgroup_compact iwasawa_decomposition_PL (haarAny _) (haarAny _) (normalizedHaar _ Set.univ)).trans
      ((l.pr isClosed_PL (haarAny _)).symm.trans A.cl).cl
    simpa only [m2, integralSubgroupMeasure, mconv_assoc] using this
  refine (((pr_haar_hN_comp_mN.map _).cl).trans (pr_haar_hN_comp_mN.map _).cr).trans ?_
  have cl : ∀ {o k}, MeasurableSet (Set.range (eb n o : GG k v → GG n v)) := fun {o k} =>
    sig_meas continuous_eb
  rw [map_mconv_monoidHom _ continuous_eb.measurable, map_mconv_monoidHom _ continuous_eb.measurable, mconv_assoc,
    ← mconv_assoc ((mN p v).map _), conv_comm (ae_map_mem_range (f := (eb n 0 : GG p v → _)) cl continuous_eb.measurable.aemeasurable)
      (ae_map_mem_range (f := (eb n p : GG q v → _)) cl continuous_eb.measurable.aemeasurable)
      (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact eb_mul_eb_comm (by omega) h.le (by omega) x y), mconv_assoc, ← mconv_assoc]
  exact (isProportionalMeasure_leviUnipotent h).cl
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2 MeasureTheory.Measure
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m j k l : ℕ} {ψ χ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG n v) V}
abbrev LocalRectangularArray (v : Pl F) (j k : ℕ) := Fin j → Fin k → Fv F v
instance : MeasurableAdd (LocalRectangularArray v j k) := @ContinuousAdd.measurableAdd _ _ _ mfB _ _
instance : SFinite (mM v j k) := inferInstance
theorem map_box {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] (μ : Measure X) [μ.IsAddHaarMeasure] (e : X ≃ₜ+ LocalRectangularArray v j k) (h : μ (e ⁻¹' MatrixNormBall v j k 0) = 1) :
    MeasurePreserving e μ (mM v j k) := ⟨e.continuous.measurable, by
  have := e.isAddHaarMeasure_map μ
  refine addHaar_unique _ _ (B := MatrixNormBall v j k 0) ?_ (by simp [isAddHaarMeasure_and_matrixNormBall_zero.2]) (by simp [isAddHaarMeasure_and_matrixNormBall_zero.2])
  exact (map_apply e.continuous.measurable (isOpen_matrixNormBall 0).measurableSet).trans (h.trans isAddHaarMeasure_and_matrixNormBall_zero.2.symm)⟩
theorem int_eqv {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] (μ : Measure X) [μ.IsAddHaarMeasure] (e : X ≃ₜ+ LocalRectangularArray v j k) (h : μ (e ⁻¹' MatrixNormBall v j k 0) = 1)
    (f : LocalRectangularArray v j k → ℂ) : ∫ x, f x ∂mM v j k = ∫ x, f (e x) ∂μ ∧ (Integrable f (mM v j k) → Integrable (fun x => f (e x)) μ) :=
  ⟨((map_box μ e h).integral_comp e.toHomeomorph.measurableEmbedding f).symm, fun i => (map_box μ e h).integrable_comp_of_integrable i⟩
def eR (v : Pl F) (j k l : ℕ) : (LocalRectangularArray v j l × LocalRectangularArray v k l) ≃ₜ+ LocalRectangularArray v (j + k) l where
  toFun x := Fin.append x.1 x.2
  invFun x := (fun a => x (Fin.castAdd k a), fun a => x (Fin.natAdd j a))
  left_inv x := by simp
  right_inv x := Fin.append_castAdd_natAdd
  map_add' x y := funext fun a => by refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp
  continuous_toFun := continuous_pi fun a => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp only [Fin.append_left, Fin.append_right] <;> fun_prop
  continuous_invFun := by fun_prop
def eC (v : Pl F) (j k l : ℕ) : (LocalRectangularArray v l j × LocalRectangularArray v l k) ≃ₜ+ LocalRectangularArray v l (j + k) where
  toFun x a := Fin.append (x.1 a) (x.2 a)
  invFun x := (fun a b => x a (Fin.castAdd k b), fun a b => x a (Fin.natAdd j b))
  left_inv x := by simp
  right_inv x := funext fun a => Fin.append_castAdd_natAdd
  map_add' x y := funext fun b => funext fun a => by refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp
  continuous_toFun := continuous_pi fun b => continuous_pi fun a => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp only [Fin.append_left, Fin.append_right] <;> fun_prop
  continuous_invFun := by fun_prop
def eT (v : Pl F) (j k : ℕ) : LocalRectangularArray v j k ≃ₜ+ LocalRectangularArray v k j where
  toFun x a b := x b a
  invFun x a b := x b a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem int_T (f : LocalRectangularArray v k j → ℂ) : ∫ x, f x ∂mM v k j = ∫ x, f (fun a b => x b a) ∂mM v j k ∧
    (Integrable f (mM v k j) → Integrable (fun x : LocalRectangularArray v j k => f fun a b => x b a) (mM v j k)) :=
  int_eqv _ (eT v j k) ((congrArg _ (Set.ext fun _ => forall_comm)).trans isAddHaarMeasure_and_matrixNormBall_zero.2) f
theorem int_R (f : LocalRectangularArray v (j + k) l → ℂ) : ∫ x, f x ∂mM v (j + k) l = ∫ x, f (Fin.append x.1 x.2) ∂(mM v j l).prod (mM v k l) ∧
    (Integrable f (mM v (j + k) l) → Integrable (fun x : LocalRectangularArray v j l × LocalRectangularArray v k l => f (Fin.append x.1 x.2)) ((mM v j l).prod (mM v k l))) :=
  int_eqv _ (eR v j k l) (by
    rw [show eR v j k l ⁻¹' MatrixNormBall v (j + k) l 0 = MatrixNormBall v j l 0 ×ˢ MatrixNormBall v k l 0 from Set.ext fun x => by
      simp [MatrixNormBall, eR, Fin.forall_fin_add], prod_prod, isAddHaarMeasure_and_matrixNormBall_zero.2, isAddHaarMeasure_and_matrixNormBall_zero.2, one_mul]) f
theorem int_C (f : LocalRectangularArray v l (j + k) → ℂ) :
    ∫ x, f x ∂mM v l (j + k) = ∫ x, f (fun a => Fin.append (x.1 a) (x.2 a)) ∂(mM v l j).prod (mM v l k) ∧
    (Integrable f (mM v l (j + k)) →
      Integrable (fun x : LocalRectangularArray v l j × LocalRectangularArray v l k => f fun a => Fin.append (x.1 a) (x.2 a)) ((mM v l j).prod (mM v l k))) := by
  refine int_eqv _ (eC v j k l) ?_ f
  rw [show eC v j k l ⁻¹' MatrixNormBall v l (j + k) 0 = MatrixNormBall v l j 0 ×ˢ MatrixNormBall v l k 0 from Set.ext fun x => by
    simp [MatrixNormBall, eC, Fin.forall_fin_add, forall_and], prod_prod, isAddHaarMeasure_and_matrixNormBall_zero.2, isAddHaarMeasure_and_matrixNormBall_zero.2, one_mul]
theorem int_1 (f : LocalRectangularArray v 1 m → ℂ) : ∫ x, f x ∂mM v 1 m = ∫ x, f (fun _ => x) ∂integralVectorHaar m v :=
  (int_eqv (integralVectorHaar m v) (⟨⟨⟨fun x _ => x, fun x => x 0, fun _ => rfl, fun x => funext fun a => by rw [Subsingleton.elim a 0]⟩,
    fun _ _ => rfl⟩, by fun_prop, by fun_prop⟩ : (Fin m → Fv F v) ≃ₜ+ LocalRectangularArray v 1 m) ((congrArg _ (Set.ext fun x => by
      simp [MatrixNormBall, pi_norm_le_iff_of_nonneg])).trans vectorVolume_unitBall) f).1
theorem eventually_mem_box_of_functional_ne_zero (hc : Continuous χ) (h1 : χ ≠ 1) (hs : Smooth π) {lam : LocalRectangularArray v j m → GG n v} (lc : Continuous lam)
    (la : ∀ x y, lam (x + y) = lam x * lam y) {τ : Fin j → (Fin m → Fv F v) → GG n v} (T : ∀ r, AdditiveUnipotentFamily π (τ r)) {ord : Fin j → ℕ}
    (oi : Function.Injective ord) {𝓛 : Set (V →ₗ[ℂ] ℂ)} (H : ∀ ℓ ∈ 𝓛, ∀ r x w y, (∀ a, ord r < ord a → x a = 0) →
      ℓ (π (lam x * τ r w) y) = χ (w ⬝ᵥ x r) * ℓ (π (lam x) y)) (N : ℕ) : ∀ y, ∀ᶠ R : ℤ in atTop,
    ∀ ℓ ∈ 𝓛, ∀ x, (∀ a, N ≤ ord a → x a = 0) → ℓ (π (lam x) y) ≠ 0 → x ∈ MatrixNormBall v j m R := by
  obtain ⟨c, h⟩ := exists_conductor χ hc h1
  induction N with
  | zero =>
    refine fun y => .of_forall fun R g _ x h _ a b => ?_
    rw [h a (Nat.zero_le _)]; exact norm_zero.le.trans (residueCard_zpow_pos _).le
  | succ N ih =>
    intro y
    by_cases l : ∃ r, ord r = N
    swap; · exact (ih y).mono fun R h g hg x e => h g hg x fun a e' => e a (e'.lt_of_ne fun z => l ⟨a, z.symm⟩)
    obtain ⟨r, rfl⟩ := l
    obtain ⟨ε, hε, e⟩ := Metric.eventually_nhds_iff.1 (((T r).lc y).eventually_eq 0)
    obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := v) (half_pos hε)
    have fin := Jac.orb_fin hs ((isCompact_matrixNormBall (j := j) (c - k)).image lc) y
    filter_upwards [(eventually_all_finite fin).2 fun y _ => ih y, eventually_ge_atTop (c - k)] with R h2 h3 g hg x hx z
    have b : ‖x r‖ ≤ qv v ^ (c - k) := not_lt.1 fun l => by
      obtain ⟨w, w1, w2⟩ := Cond.exists_dot h l
      have := e (y := w) (by rw [dist_zero_right]; exact (w1.trans hk).trans_lt (half_lt_self hε))
      have q := H g hg r x w y hx
      rw [pi_mul, this, (T r).x0, map_one, Module.End.one_apply] at q
      exact w2 (Circle.coe_eq_one.1 ((mul_eq_right₀ z).1 q.symm))
    have s : ∀ a, ‖x r a‖ ≤ qv v ^ (c - k) := fun a => (norm_le_pi_norm _ a).trans b
    have := h2 _ ⟨_, ⟨Pi.single r (x r), fun a b => by
      by_cases e : a = r
      · rw [e, Pi.single_eq_same]; exact s b
      · rw [Pi.single_eq_of_ne e]; exact norm_zero.le.trans (residueCard_zpow_pos _).le, rfl⟩, rfl⟩ g hg (Function.update x r 0)
      (fun a e => by
        by_cases p : a = r
        · rw [p, Function.update_self]
        · rw [Function.update_of_ne p, hx a (e.lt_of_ne fun c => p (oi c.symm))]) (by
      rwa [← pi_mul, ← la, show Function.update x r 0 + Pi.single r (x r) = x from funext fun a => by
          by_cases p : a = r
          · rw [p]; simp
          · simp [p]])
    intro a b
    by_cases p : a = r
    · rw [p]; exact (s b).trans (residueCard_zpow_mono h3)
    · have := this a b; rwa [Function.update_of_ne p] at this
theorem exists_integral_functional_eq (hs : Smooth π) {lam : LocalRectangularArray v j m → GG n v} (lc : Continuous lam) {𝓛 : Set (V →ₗ[ℂ] ℂ)} {y} {R : ℤ}
    (h : ∀ ℓ ∈ 𝓛, ∀ x, ℓ (π (lam x) y) ≠ 0 → x ∈ MatrixNormBall v j m R) : ∃ z, ∀ ℓ ∈ 𝓛,
      Integrable (fun x => ℓ (π (lam x) y)) (mM v j m) ∧ ∫ x, ℓ (π (lam x) y) ∂mM v j m = ℓ z := by
  obtain ⟨z, hz⟩ := GelfandKazhdan.ex_int ((GelfandKazhdan.orb_lc hs y).comp_continuous lc) (mM v j m) (isCompact_matrixNormBall R)
  refine ⟨z, fun ℓ hl => ⟨(((GelfandKazhdan.orb_lc hs y).comp ℓ).continuous.comp lc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_matrixNormBall R) (h ℓ hl)), ?_⟩⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by_contra fun c => hx (h ℓ hl x c)]
  exact (hz ℓ).symm
theorem uu_eq_uu_of_subblock {A : Type} [CommRing A] {a b a' b' j' k'} (X : Matrix (Fin j) (Fin k) A) (Y : Matrix (Fin j') (Fin k') A)
    (d : a + j ≤ b ∨ b + k ≤ a) (h : a ≤ a' ∧ a' + j' ≤ a + j ∧ b ≤ b' ∧ b' + k' ≤ b + k)
    (e : ∀ r s, X r s = if h : (a' ≤ a + r ∧ a + r - a' < j') ∧ b' ≤ b + s ∧ b + s - b' < k' then
      Y ⟨_, h.1.2⟩ ⟨_, h.2.2⟩ else 0) : uu n a b X = uu n a' b' Y := Units.ext (by
  rw [blockUnipotent_val₂ d, blockUnipotent_val₂ (by omega)]; congr 1; ext r s
  simp only [← bm.eq_1, placedBlock_apply, e]
  split_ifs <;> first | omega | rfl | (congr 2 <;> omega))
def cl (w : Fin m → Fv F v) : Matrix (Fin m) (Fin 1) (Fv F v) := of fun a _ => w a
def rw' (w : Fin m → Fv F v) : Matrix (Fin 1) (Fin m) (Fv F v) := of fun _ a => w a
theorem additiveActionData_column (hs : Smooth π) (a b) : AdditiveUnipotentFamily π fun w : Fin m → Fv F v => uu n a b (cl w) :=
  ⟨hs, continuous_blockUnipotent₂.comp (show Continuous fun w : Fin m → Fv F v => fun a (_ : Fin 1) => w a by fun_prop), fun u w => blockUnipotent_add₂ (cl u) (cl w)⟩
theorem additiveActionData_row (hs : Smooth π) (a b) : AdditiveUnipotentFamily π fun w : Fin m → Fv F v => uu n a b (rw' w) :=
  ⟨hs, continuous_blockUnipotent₂.comp (show Continuous fun w : Fin m → Fv F v => fun (_ : Fin 1) a => w a by fun_prop), fun u w => blockUnipotent_add₂ (rw' u) (rw' w)⟩
variable (ψ π) in
def LowerBlockEquivariantFunctionals (o j m : ℕ) : Set (V →ₗ[ℂ] ℂ) := {ℓ | ∀ r < j, ∀ y,
  (∀ Z : Matrix (Fin (r + 1)) (Fin 1) _, ℓ (π (uu n o (o + r + 1) Z) y) = ψ (Z (Fin.last r) 0) * ℓ y) ∧
  ∀ Z : Matrix (Fin m) (Fin 1) _, ℓ (π (uu n 0 (o + r + 1) Z) y) = ℓ y}
variable (ψ π) in
def UpperBlockEquivariantFunctionals (o j m : ℕ) : Set (V →ₗ[ℂ] ℂ) := {ℓ | ∀ r < j, ∀ y,
  (∀ k (Z : Matrix (Fin 1) (Fin (k + 1)) _), r + k < j → ℓ (π (uu n (o + r) (o + r + 1) Z) y) = ψ (Z 0 0) * ℓ y) ∧
  ∀ Z : Matrix (Fin 1) (Fin m) _, ℓ (π (uu n (o + r) 0 Z) y) = ℓ y}
theorem LowerBlockEquivariantFunctionals.eq {o ℓ} (h : ℓ ∈ LowerBlockEquivariantFunctionals ψ π o j m) (ho : m ≤ o) (hm : m ≤ n) (r : Fin j) (x : LocalRectangularArray v j m) (w y) (hx : ∀ a, r < a → x a = 0) :
    ℓ (π (uu n o 0 (of x) * uu n 0 (o + r + 1) (cl w)) y) = ψ (w ⬝ᵥ x r) * ℓ (π (uu n o 0 (of x)) y) := by
  have := r.2
  rw [uu_eq_uu_of_subblock (of x) (of fun (a : Fin (r + 1)) b => x (a.castLE this) b) (.inr (by omega)) (by omega) (a' := o) (b' := 0) fun a b => by
    split_ifs with e
    · simp
    · rw [of_apply, hx a (by have := b.2; rw [Fin.lt_def]; omega)]; rfl,
    uu_mul_uu_heisenberg (by omega) (by omega) (by omega) (by omega), pi_mul, (h r this _).1, pi_mul, (h r this _).2, dotProduct_comm]
  rfl
theorem UpperBlockEquivariantFunctionals.eq {o ℓ} (h : ℓ ∈ UpperBlockEquivariantFunctionals ψ π o j m) (ho : m ≤ o) (hm : m ≤ n) (r : Fin j) (x : LocalRectangularArray v j m) (w y) (hx : ∀ a, a < r → x a = 0) :
    ℓ (π (uu n 0 (o + 1) (of x)ᵀ * uu n (o + r) 0 (rw' w)) y) = ψ⁻¹ (w ⬝ᵥ x r) * ℓ (π (uu n 0 (o + 1) (of x)ᵀ) y) := by
  have := r.2
  obtain ⟨k, hk⟩ : ∃ k, r + k + 1 = j := ⟨j - r - 1, by omega⟩
  rw [uu_eq_uu_of_subblock (of x)ᵀ (of fun b (a : Fin (k + 1)) => x ⟨r + a, by omega⟩ b) (.inl (by omega)) (by omega) (a' := 0)
    (b' := o + r + 1) fun a b => by
    split_ifs with e
    · exact congrArg₂ x (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    · rw [transpose_apply, of_apply, hx b (by have := a.2; have := b.2; rw [Fin.lt_def]; omega)]; rfl,
    inv_mul_eq_iff_eq_mul.2 (uu_mul_uu_heisenberg (by omega) (by omega) (by omega) (by omega) (rw' w) _) |>.symm, blockUnipotent_inv₂,
    pi_mul, (h r this _).1 k _ (by omega), pi_mul, (h r this _).2, AddChar.inv_apply]
  rfl
variable (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth π)
include hc h1 hs
theorem redL {o} (ho : m ≤ o) (hm : m ≤ n) (y) : ∀ᶠ R : ℤ in atTop, ∀ ℓ ∈ LowerBlockEquivariantFunctionals ψ π o j m, ∀ x : LocalRectangularArray v j m,
    ℓ (π (uu n o 0 (of x)) y) ≠ 0 → x ∈ MatrixNormBall v j m R :=
  (eventually_mem_box_of_functional_ne_zero hc h1 hs continuous_blockUnipotent₂ (fun _ _ => blockUnipotent_add₂ _ _) (fun r => additiveActionData_column hs 0 (o + r + 1)) Fin.val_injective
    (fun ℓ h r x w y hx => LowerBlockEquivariantFunctionals.eq h ho hm r x w y hx) j y).mono fun R h ℓ a x => h ℓ a x fun a e => absurd a.2 (by omega)
theorem redR {o} (ho : m ≤ o) (hm : m ≤ n) (y) : ∃ z, ∀ ℓ ∈ UpperBlockEquivariantFunctionals ψ π o j m,
    Integrable (fun x : LocalRectangularArray v m j => ℓ (π (uu n 0 (o + 1) (of x)) y)) (mM v m j) ∧
      ∫ x, ℓ (π (uu n 0 (o + 1) (of x)) y) ∂mM v m j = ℓ z := by
  have c : Continuous fun x : LocalRectangularArray v j m => uu n 0 (o + 1) (of x)ᵀ := continuous_blockUnipotent₂.comp (eT v j m).continuous
  obtain ⟨R, h⟩ := (eventually_mem_box_of_functional_ne_zero (cont_inv hc) (inv_ne_one.2 h1) hs c (fun _ _ => blockUnipotent_add₂ _ _) (fun r => additiveActionData_row hs (o + r) 0)
    (ord := fun r => j - r) (fun a b e => Fin.ext (by have := a.2; have := b.2; dsimp only at e; omega))
    (fun ℓ h r x w y hx => UpperBlockEquivariantFunctionals.eq h ho hm r x w y fun a e => hx a (by have := r.2; rw [Fin.lt_def] at e; omega)) (j + 1) y).exists
  obtain ⟨z, hz⟩ := exists_integral_functional_eq hs c fun ℓ a x => h ℓ a x fun a e => absurd e (by omega)
  exact ⟨z, fun ℓ a => ⟨(int_T _).2 (hz ℓ a).1, (int_T _).1.trans (hz ℓ a).2⟩⟩
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2 MeasureTheory.Measure
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m j k l o p q : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG n v) V} {Λ : V →ₗ[ℂ] ℂ}
theorem selfDualVolume_sq_mul_zpow (h : Cond ψ c) : selfDualVolume₂ ψ ^ 2 * qv v ^ c = 1 := by
  have : sSup {r : ℝ | ∃ x : Fv F v, ‖x‖ = r ∧ ∀ y, ‖y‖ ≤ r → ψ y = 1} = qv v ^ c := IsGreatest.csSup_eq
    ⟨⟨(unif v ^ (-c)).val, by rw [norm_unif_zpow, neg_neg], h.1⟩, by
      rintro _ ⟨x, rfl, hx⟩
      by_cases z : x = 0
      · rw [z, norm_zero]; exact (residueCard_zpow_pos _).le
      obtain ⟨k, hk⟩ := exists_norm_zpow z
      obtain ⟨y, a, b⟩ := h.2
      rw [hk] at hx ⊢
      exact residueCard_zpow_mono (not_lt.1 fun l => b (hx y (a.trans (residueCard_zpow_mono l))))⟩
  rw [selfDualVolume₂, this, ← Real.rpow_natCast, ← Real.rpow_mul (residueCard_zpow_pos _).le]
  norm_num [Real.rpow_neg_one, (residueCard_zpow_pos (v := v) c).ne']
theorem whittaker_apply_unipotent_mul (w : IsWhittakerFunctionalGL π ψ Λ) {g g' u : GG n v} (hu : UniT u) (e : g' = u * g) (y) :
    Λ (π g' y) = ψ (supA u.val) * Λ (π g y) := by rw [e, pi_mul, w u hu]
theorem cl_mem (w : IsWhittakerFunctionalGL π ψ Λ) (h : GG m v) (ho : m ≤ o) (hj : o + j < n) : Λ ∘ₗ π (eb n 0 h) ∈ LowerBlockEquivariantFunctionals ψ π o j m :=
  fun r hr y => ⟨fun Z => by
    simp only [LinearMap.comp_apply, ← pi_mul]
    rw [whittaker_apply_unipotent_mul w (blockUnipotent_unitriangular (by omega) Z) (eb_mul_uu_comm (by omega) (by omega) (by omega) h Z), superdiagonalSum_blockUnipotent (by omega), dif_pos (by omega)]
    rfl, fun Z => by
    simp only [LinearMap.comp_apply, ← pi_mul]
    rw [whittaker_apply_unipotent_mul w (blockUnipotent_unitriangular (by omega) _) (eb_mul_uu_eq_uu_mul_left (by omega) (by omega) h Z), supA_uu_eq_zero (by omega)]; simp⟩
theorem whittaker_om_levi_uu_lower (w : IsWhittakerFunctionalGL π ψ Λ) (a : GG p v) (b : GG q v) {r s} (h : p + q ≤ r) (h' : r + k ≤ s) (h'' : s + l ≤ n)
    (Z : Matrix (Fin k) (Fin l) (Fv F v)) (y) : Λ (π (om _ n p * (eb n 0 a * eb n p b)) (π (uu n r s Z) y)) =
      ψ (supA (uu n (r - p) (s - p) Z).val) * Λ (π (om _ n p * (eb n 0 a * eb n p b)) y) := by
  rw [← pi_mul]
  refine whittaker_apply_unipotent_mul w (blockUnipotent_unitriangular (by omega) Z) ?_ y
  rw [mul_assoc, mul_assoc, eb_mul_uu_comm (by omega) (by omega) (by omega), ← mul_assoc (eb n 0 a),
    eb_mul_uu_comm (by omega) (by omega) (by omega), mul_assoc, ← mul_assoc, om_mul_uu (by omega) (by omega) (by omega) (by omega)
      (.inl ⟨by omega, rfl⟩) (.inl ⟨by omega, rfl⟩), mul_assoc]
theorem whittaker_om_levi_uu_row (w : IsWhittakerFunctionalGL π ψ Λ) (a : GG p v) (b : GG q v) {r} (h : p + q ≤ r) (h' : r + k ≤ n)
    (Z : Matrix (Fin k) (Fin p) (Fv F v)) (y) : Λ (π (om _ n p * (eb n 0 a * eb n p b)) (π (uu n r 0 Z) y)) =
      ψ (supA (uu n (r - p) (n - p) (Z * (a⁻¹).val)).val) * Λ (π (om _ n p * (eb n 0 a * eb n p b)) y) := by
  rw [← pi_mul]
  refine whittaker_apply_unipotent_mul w (blockUnipotent_unitriangular (by omega) _) ?_ y
  have := uu_mul_eb_eq_eb_mul_uu_right (n := n) (o := 0) (o' := r) (by omega) (by omega) a (Z * (a⁻¹).val)
  rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at this
  rw [mul_assoc, mul_assoc, eb_mul_uu_comm (by omega) (by omega) (by omega), ← mul_assoc (eb n 0 a), ← this, mul_assoc, ← mul_assoc,
    om_mul_uu (by omega) (by omega) (by omega) (by omega) (.inl ⟨by omega, rfl⟩) (.inr ⟨by omega, rfl⟩), mul_assoc, zero_add]
theorem translated_whittakerFunctional_mem (w : IsWhittakerFunctionalGL π ψ Λ) (a : GG p v) (b : GG q v) (ho : p + q ≤ o) (hj : o + j < n) :
    Λ ∘ₗ π (om _ n p * (eb n 0 a * eb n p b)) ∈ UpperBlockEquivariantFunctionals ψ π o j p := fun r hr y => ⟨fun k Z l => by
  simp only [LinearMap.comp_apply]
  rw [whittaker_om_levi_uu_lower w a b (by omega) (by omega) (by omega), superdiagonalSum_blockUnipotent (by omega), dif_pos (by omega)]; rfl, fun Z => by
  simp only [LinearMap.comp_apply]
  rw [whittaker_om_levi_uu_row w a b (by omega) (by omega), supA_uu_eq_zero (by omega)]; simp⟩
theorem e0 (h : GG m v) : om _ n m * eb n 0 h = om _ n m * (eb n 0 h * eb n m (1 : GG 0 v)) := by rw [map_one, mul_one]
variable (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth π) (w : IsWhittakerFunctionalGL π ψ Λ)
include hc h1 hs w
theorem exists_LJ_Wf_eq_and_integrable (hj : m + j < n) (y) : ∃ z, ∀ h : GG m v, LeftSideUnipotentIntegral j (Wf π Λ y) h = Wf π Λ z (eb n 0 h) ∧
    Integrable (fun x : LocalRectangularArray v j m => Wf π Λ y (eb n 0 h * uu n m 0 (of x))) (mM v j m) := by
  obtain ⟨R, hR⟩ := (redL (j := j) hc h1 hs le_rfl (show m ≤ n by omega) y).exists
  obtain ⟨z, hz⟩ := exists_integral_functional_eq hs (lam := fun x => uu n m 0 (of x)) continuous_blockUnipotent₂ hR
  exact ⟨z, fun h => by simpa only [LeftSideUnipotentIntegral, Wf, pi_mul, LinearMap.comp_apply] using (hz _ (cl_mem w h le_rfl hj)).symm⟩
theorem exists_RJ_Wf_eq_and_integrable (hj : m + j < n) (y) : ∃ z, ∀ h : GG m v, PartialUnipotentIntegral j (Wf π Λ y) h = Wf π Λ z (om _ n m * eb n 0 h) ∧
    Integrable (fun x : LocalRectangularArray v m j => Wf π Λ y (om _ n m * eb n 0 h * uu n 0 (n - j) (of x))) (mM v m j) := by
  obtain ⟨z, hz⟩ := redR (j := j) (o := n - j - 1) hc h1 hs (show m ≤ _ by omega) (by omega) y
  rw [show n - j - 1 + 1 = n - j by omega] at hz
  refine ⟨z, fun h => ?_⟩
  have := hz _ (translated_whittakerFunctional_mem w h (1 : GG 0 v) (by omega) (by omega))
  rw [← e0] at this
  have e : ∀ g, Wf π Λ y (om _ n m * eb n 0 h * g) = (Λ ∘ₗ π (om _ n m * eb n 0 h)) (π g y) := fun g => by rw [Wf, pi_mul]; rfl
  simp only [PartialUnipotentIntegral, e]
  exact this.symm
theorem heis {j'} (hn : m + j + j' + 2 = n) (hψ : Cond ψ c) (y) : ∃ z, ∀ h : GG m v,
    LeftSideUnipotentIntegral (j + 1) (Wf π Λ y) h = LeftSideUnipotentIntegral j (Wf π Λ z) h ∧ PartialUnipotentIntegral (1 + j') (Wf π Λ z) h = (qv v ^ (m * c) : ℝ) * PartialUnipotentIntegral j' (Wf π Λ y) h := by
  let X := additiveActionData_row (m := m) hs (m + j) 0
  let U := additiveActionData_column (m := m) hs 0 (m + j + 1)
  obtain ⟨ε, hε, e⟩ := Metric.eventually_nhds_iff.1 ((U.lc y).eventually_eq 0)
  obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := v) (half_pos hε)
  obtain ⟨C, hC, hC'⟩ := ((redL (j := j + 1) hc h1 hs le_rfl (show m ≤ n by omega) y).and (eventually_ge_atTop (c - k))).exists
  refine ⟨X.pf y (ind m v C), fun h => ⟨?_, ?_⟩⟩
  · obtain ⟨_, hz⟩ := exists_LJ_Wf_eq_and_integrable (j := j + 1) hc h1 hs w (show m + _ < n by omega) y
    have a := int_R fun x : LocalRectangularArray v (j + 1) m => Wf π Λ y (eb n 0 h * uu n m 0 (of x))
    rw [LeftSideUnipotentIntegral, a.1, integral_prod _ (a.2 (hz h).2)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have := X.map_integratedAction_eq_integral y (ind m v C) (Λ ∘ₗ π (eb n 0 h * uu n m 0 (of x)))
    refine (int_1 _).trans (Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) this.symm)
    have r : uu n m 0 (of (Fin.append x fun _ : Fin 1 => t)) = uu n m 0 (of x) * uu n (m + j) 0 (rw' t) := by
      rw [uu_eq_mul_split_rows (by omega)]; congr 2 <;> ext <;> simp [rw']
    have s := hC _ (cl_mem w h le_rfl (by omega)) (Fin.append x fun _ : Fin 1 => t)
    simp only [Wf, r, LinearMap.comp_apply, ← pi_mul, mul_assoc] at s ⊢
    by_cases z : ‖t‖ ≤ qv v ^ C
    · simp [ind, z]
    · simp only [ind, if_neg z, zero_mul]
      by_contra z'
      exact z ((pi_norm_le_iff_of_nonneg (residueCard_zpow_pos _).le).2 fun b => by simpa using s z' (Fin.natAdd j 0) b)
  obtain ⟨_, hz⟩ := exists_RJ_Wf_eq_and_integrable (j := 1 + j') hc h1 hs w (show m + _ < n by omega) (X.pf y (ind m v C))
  have a := int_C fun x : LocalRectangularArray v m (1 + j') => Wf π Λ (X.pf y (ind m v C)) (om _ n m * eb n 0 h * uu n 0 (n - (1 + j')) (of x))
  rw [PartialUnipotentIntegral, a.1, integral_prod_symm _ (a.2 (hz h).2), PartialUnipotentIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  let ℓ := Λ ∘ₗ π (om _ n m * eb n 0 h) ∘ₗ π (uu n 0 (n - j') (of x))
  have L : ℓ ∈ UpperBlockEquivariantFunctionals ψ π (m + j) 1 m := fun r hr y => ⟨fun k Z l => by
    obtain rfl : k = 0 := by omega
    simp only [ℓ, LinearMap.comp_apply]
    rw [← pi_mul (uu _ _ _ _), blockUnipotent_comm (by omega) (by omega), pi_mul (uu _ _ _ Z), e0, whittaker_om_levi_uu_lower w _ _ (by omega) (by omega) (by omega),
      superdiagonalSum_blockUnipotent (by omega), dif_pos (by omega)]; rfl, fun Z => by
    simp only [ℓ, LinearMap.comp_apply]
    rw [← pi_mul (uu _ _ _ _), inv_mul_eq_iff_eq_mul.2 (uu_mul_uu_heisenberg (by omega) (by omega) (by omega) (by omega) Z (of x)) |>.symm, blockUnipotent_inv₂,
      pi_mul (uu _ _ _ (-_)), e0, whittaker_om_levi_uu_lower w _ _ (by omega) (by omega) (by omega), supA_uu_eq_zero (by omega), pi_mul (uu _ _ _ Z), whittaker_om_levi_uu_row w _ _ (by omega) (by omega),
      supA_uu_eq_zero (by omega)]; simp⟩
  have r : ∀ s : Fin m → Fv F v, Wf π Λ (X.pf y (ind m v C)) (om _ n m * eb n 0 h * uu n 0 (n - (1 + j'))
      (of fun a => Fin.append (fun _ : Fin 1 => s a) (x a))) = (qv v ^ (m * C) : ℝ) * ((ind m v (c - C)).1 s * ℓ y) := fun s => by
    have := X.map_integratedAction_eq_integral y (ind m v C) (ℓ ∘ₗ π (uu n 0 (m + j + 1) (cl s)))
    simp only [LinearMap.comp_apply, ← pi_mul] at this
    have k : ∀ t, ℓ (π (uu n 0 (m + j + 1) (cl s) * uu n (m + j) 0 (rw' t)) y) = ψ⁻¹ (t ⬝ᵥ s) * ℓ (π (uu n 0 (m + j + 1) (cl s)) y) :=
      fun t => UpperBlockEquivariantFunctionals.eq L (by omega) (by omega) 0 (fun _ => s) t y fun a e => by simp at e
    simp only [k] at this
    have f := congrArg (fun Φ => Φ.1 (-s)) (hψ.W_ind (n := m) C)
    simp only [Cond.W_apply, dotProduct_neg, ← AddChar.inv_apply, ← mul_assoc, integral_mul_const] at this f
    rw [f] at this
    rw [uu_eq_mul_split_cols (by omega), blockUnipotent_comm (by omega) (by omega), show n - (1 + j') = m + j + 1 by omega,
      show m + j + 1 + 1 = n - j' by omega, ← mul_assoc, Wf, pi_mul, pi_mul (om _ n m * eb n 0 h),
      show (of fun a => Fin.append (fun _ : Fin 1 => s a) (x a)).submatrix id (Fin.natAdd 1) = of x by ext; simp,
      show (of fun a => Fin.append (fun _ : Fin 1 => s a) (x a)).submatrix id (Fin.castAdd j') = cl s by ext; simp [cl]]
    refine this.trans ?_
    by_cases z : ‖s‖ ≤ qv v ^ (c - C)
    · have := e (y := s) (by
        rw [dist_zero_right]; exact ((z.trans (residueCard_zpow_mono (by omega))).trans hk).trans_lt (half_lt_self hε))
      rw [U.x0, map_one, Module.End.one_apply] at this
      simp [ind, z, mul_assoc]; exact .inl (congrArg ℓ this)
    · simp [ind, z]
  refine (int_T _).1.trans ((int_1 _).trans ?_)
  simp only [r, integral_const_mul, integral_mul_const]
  rw [show ∫ s, (ind m v (c - C)).1 s ∂integralVectorHaar m v = _ from J_ind _, ← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ (residueCard_ne_zero₄ v)]
  rw [Wf, pi_mul, show (m : ℤ) * C + m * (c - C) = m * c by ring]; rfl
omit w hs
theorem functionalEquation_index_step {ρ : AutomorphicComparison.Rp (GG n v)} (hs : Smooth ρ.π) {j' 𝒲 A B} (hn : m + j + j' + 2 = n)
    (h : FEl (m := m) ψ (Wh ρ ψ) 𝒲 j (j' + 1) A B) : FEl ψ (Wh ρ ψ) 𝒲 (j + 1) j' A B := by
  obtain ⟨c, hψ⟩ := exists_conductor ψ hc h1
  rintro _ ⟨Λ, w, y, rfl⟩ W' hW'
  obtain ⟨z, hz⟩ := heis hc h1 hs w hn hψ y
  have := h _ ⟨Λ, w, z, rfl⟩ W' hW'
  have a : aS ψ (j + 1) (Wf ρ.π Λ y) W' = ((selfDualVolume₂ ψ ^ m : ℝ) : ℂ) • aS ψ j (Wf ρ.π Λ z) W' := by
    rw [aS, aS, ← zetaSeriesCoefficient_smul]; congr 1; funext g; rw [(hz g).1]; push_cast; ring
  have b : bS ψ j' (Wf ρ.π Λ y) W' = ((selfDualVolume₂ ψ ^ m : ℝ) : ℂ) • bS ψ (j' + 1) (Wf ρ.π Λ z) W' := by
    have s : ((selfDualVolume₂ ψ : ℂ) ^ 2 * (qv v : ℂ) ^ c) ^ m = 1 := by
      have : (selfDualVolume₂ ψ ^ 2 * qv v ^ c) ^ m = 1 := by rw [selfDualVolume_sq_mul_zpow hψ, one_pow]
      exact_mod_cast this
    rw [bS, bS, ← zetaSeriesCoefficient_smul, add_comm j' 1]; congr 1; funext g; rw [(hz g).2]; push_cast
    rw [mul_comm (m : ℤ), _root_.zpow_mul, zpow_natCast]
    linear_combination (-(selfDualVolume₂ ψ : ℂ) ^ (j' * m) * PartialUnipotentIntegral j' (Wf ρ.π Λ y) g * W' g * nd ((n - m) / 2 - 1) g) * s
  exact (congrArg _ b).trans (((map_smul _ _ _).trans (congrArg _ this)).trans ((map_smul _ _ _).symm.trans (congrArg _ a.symm)))
theorem functionalEquation_all_indices {ρ : AutomorphicComparison.Rp (GG n v)} (hs : Smooth ρ.π) {𝒲 A B} (h : FEl (m := m) ψ (Wh ρ ψ) 𝒲 0 (n - m - 1) A B) :
    ∀ j j', m + j + j' + 1 = n → FEl ψ (Wh ρ ψ) 𝒲 j j' A B := fun j => by
  induction j with
  | zero => intro j' e; rwa [show j' = n - m - 1 by omega]
  | succ j ih => exact fun j' e => functionalEquation_index_step hc h1 hs (by omega) (ih _ (by omega))
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2 MeasureTheory.Measure
section
variable {I Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
theorem int_aeval (σ : I → I) (A : ℂ[X]) {f : Ω → I → ℂ} (h : ∀ i, Integrable (f · i) μ) (i) :
    Integrable (fun x => aeval (LinearMap.funLeft ℂ ℂ σ : Module.End ℂ _) A (f x) i) μ ∧
    ∫ x, aeval (LinearMap.funLeft ℂ ℂ σ : Module.End ℂ _) A (f x) i ∂μ =
      aeval (LinearMap.funLeft ℂ ℂ σ : Module.End ℂ _) A (fun i => ∫ x, f x i ∂μ) i := by
  have p : ∀ (k : ℕ) (g : I → ℂ) i, ((LinearMap.funLeft ℂ ℂ σ : Module.End ℂ _) ^ k) g i = g (σ^[k] i) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro g i; rw [pow_succ', Module.End.mul_apply, LinearMap.funLeft_apply, ih]; rfl
  induction A using Polynomial.induction_on' with
  | add p q a b => simp only [map_add, LinearMap.add_apply, Pi.add_apply]; exact ⟨a.1.add b.1, by rw [integral_add a.1 b.1, a.2, b.2]⟩
  | monomial k c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, p, smul_eq_mul]
    exact ⟨(h _).const_mul c, integral_const_mul _ _⟩
theorem aeval_integral_eq_of_aeval_eq {A B : ℂ[X]} {f g : Ω → ℤ → ℂ} (hf : ∀ i, Integrable (f · i) μ) (hg : ∀ i, Integrable (g · i) μ)
    (e : ∀ x, aeval Sh A (f x) = aeval Sh B (g x)) :
    aeval Sh A (fun i => ∫ x, f x i ∂μ) = aeval Sh B (fun i => ∫ x, g x i ∂μ) := funext fun i => by
  rw [Sh, ← (int_aeval _ A hf i).2, ← (int_aeval _ B hg i).2]; exact congrArg _ (funext fun x => congrFun (e x) i)
end
def S1 : Module.End ℂ (ℤ × ℤ → ℂ) := LinearMap.funLeft ℂ ℂ fun i => (i.1 - 1, i.2)
def S2 : Module.End ℂ (ℤ × ℤ → ℂ) := LinearMap.funLeft ℂ ℂ fun i => (i.1, i.2 - 1)
theorem S1_app (A : ℂ[X]) (c i j) : aeval S1 A c (i, j) = aeval Sh A (fun i => c (i, j)) i :=
  congrFun (map_aeval_of_intertwining (LinearMap.funLeft ℂ ℂ fun i => (i, j)) (a := S1) (b := Sh) (fun _ => rfl) A c) i
theorem S2_app (A : ℂ[X]) (c i j) : aeval S2 A c (i, j) = aeval Sh A (fun j => c (i, j)) j :=
  congrFun (map_aeval_of_intertwining (LinearMap.funLeft ℂ ℂ fun j => (i, j)) (a := S2) (b := Sh) (fun _ => rfl) A c) j
theorem two_step {A B A' B' : ℂ[X]} {c0 c1 c2 : ℤ × ℤ → ℂ}
    (h : ∀ j, aeval Sh A (fun i => c1 (i, j)) = aeval Sh B fun i => c0 (i, j))
    (h' : ∀ i, aeval Sh A' (fun j => c2 (i, j)) = aeval Sh B' fun j => c1 (i, j)) :
    aeval S1 A (aeval S2 A' c2) = aeval S2 B' (aeval S1 B c0) := by
  rw [show aeval S2 A' c2 = aeval S2 B' c1 from funext fun ⟨i, j⟩ => by rw [S2_app, S2_app, h'],
    show aeval S1 B c0 = aeval S1 A c1 from funext fun ⟨i, j⟩ => by rw [S1_app, S1_app, h]]
  exact map_aeval_of_intertwining (aeval S1 A) (fun x => (map_aeval_of_intertwining S2 (a := S1) (b := S1) (fun _ => rfl) A x).symm) B' c1
def AntidiagonallyFinite : Submodule ℂ (ℤ × ℤ → ℂ) where
  carrier := {c | ∀ k, (Function.support fun j => c (k - j, j)).Finite}
  zero_mem' := by simp
  add_mem' := fun a b k => ((a k).union (b k)).subset (Function.support_add _ _)
  smul_mem' := fun c _ a k => (a k).subset (Function.support_const_smul_subset c _)
def antidiagonalSum : AntidiagonallyFinite →ₗ[ℂ] ℤ → ℂ where
  toFun c k := ∑ᶠ j, c.1 (k - j, j)
  map_add' a b := funext fun k => finsum_add_distrib (a.2 k) (b.2 k)
  map_smul' c a := funext fun k => (smul_finsum' c (a.2 k)).symm
theorem firstShift_mem_antidiagonallyFinite : ∀ c ∈ AntidiagonallyFinite, S1 c ∈ AntidiagonallyFinite := fun c h k => by
  simpa only [S1, LinearMap.funLeft_apply, sub_right_comm k _ 1] using h (k - 1)
theorem secondShift_mem_antidiagonallyFinite : ∀ c ∈ AntidiagonallyFinite, S2 c ∈ AntidiagonallyFinite := fun c h k => ((h (k - 1)).preimage (f := (· - 1)) (sub_left_injective.injOn)).subset
  fun j z => by simpa [S2] using z
theorem diag {A B A' B' : ℂ[X]} {c0 c2 : AntidiagonallyFinite} (h : aeval S1 A (aeval S2 A' c2.1) = aeval S2 B' (aeval S1 B c0.1)) :
    aeval Sh (A * A') (antidiagonalSum c2) = aeval Sh (B * B') (antidiagonalSum c0) := by
  have a1 := map_aeval_of_intertwining antidiagonalSum (a := S1.restrict firstShift_mem_antidiagonallyFinite) (b := Sh) fun c => funext fun k => by
    simp only [antidiagonalSum, S1, Sh, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_restrict_apply, LinearMap.funLeft_apply,
      sub_right_comm k _ 1]
  have a2 := map_aeval_of_intertwining antidiagonalSum (a := S2.restrict secondShift_mem_antidiagonallyFinite) (b := Sh) fun c => funext fun k => by
    simp only [antidiagonalSum, S2, Sh, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_restrict_apply, LinearMap.funLeft_apply]
    rw [← finsum_comp_equiv (Equiv.addRight 1)]; simp [sub_sub, add_comm]
  have b1 := map_aeval_of_intertwining AntidiagonallyFinite.subtype (a := S1.restrict firstShift_mem_antidiagonallyFinite) (b := S1) fun _ => rfl
  have b2 := map_aeval_of_intertwining AntidiagonallyFinite.subtype (a := S2.restrict secondShift_mem_antidiagonallyFinite) (b := S2) fun _ => rfl
  rw [mul_comm B, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← a2, ← a1, ← a1, ← a2]
  congr 1; apply AntidiagonallyFinite.subtype_injective; rw [b1, b2, b2, b1]; exact h
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m j k : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG n v) V}
theorem int_left' (g : GG j v) (f : Matrix (Fin j) (Fin m) (Fv F v) → ℂ) :
    ∫ x : LocalRectangularArray v j m, f (HMul.hMul g.val (of x)) ∂mM v j m = nd (-m) g * ∫ x, f (of x) ∂mM v j m := by
  have := int_right (j := m) (invTranspose g⁻¹) fun x => f xᵀ
  rw [(int_T _).1, (int_T fun x => f (of x)).1]
  refine Eq.trans (congrArg _ (funext fun x => congrArg f ?_)) (this.trans ?_)
  · rw [transpose_mul]; rfl
  · congr 1; simp [invTranspose, nd, Complex.cpow_neg]
theorem int_right' (g : GG m v) (f : Matrix (Fin j) (Fin m) (Fv F v) → ℂ) :
    ∫ x : LocalRectangularArray v j m, f (HMul.hMul (of x) g.val) ∂mM v j m = nd (-j) g * ∫ x, f (of x) ∂mM v j m := by
  rw [int_right]; simp [nd, Complex.cpow_neg]
theorem LJ_zero_eq_apply_eb (W : GG n v → ℂ) (h : GG m v) : LeftSideUnipotentIntegral 0 W h = W (eb n 0 h) := by
  have : mM v 0 m Set.univ = 1 := by
    rw [← (isAddHaarMeasure_and_matrixNormBall_zero (v := v) (j := 0) (m := m)).2]; congr 1; exact (Set.eq_univ_of_forall fun x a => a.elim0).symm
  simp only [LeftSideUnipotentIntegral, show ∀ x : Fin 0 → Fin m → Fv F v, of x = 0 from fun x => funext fun a => a.elim0, blockUnipotent_zero₃, mul_one,
    integral_const, Measure.real, this]
  simp
theorem RJ_zero_eq_apply_om_mul_eb (W : GG n v → ℂ) (h : GG m v) : PartialUnipotentIntegral 0 W h = W (om _ n m * eb n 0 h) := by
  have : mM v m 0 Set.univ = 1 := by
    rw [← (isAddHaarMeasure_and_matrixNormBall_zero (v := v) (j := m) (m := 0)).2]; congr 1; exact (Set.eq_univ_of_forall fun x _ a => a.elim0).symm
  simp only [PartialUnipotentIntegral, show ∀ x : Fin m → Fin 0 → Fv F v, of x = 0 from fun x => Matrix.ext fun _ a => a.elim0, blockUnipotent_zero₃, mul_one,
    integral_const, Measure.real, this]
  simp
theorem inverseTranspose_mem_integralGL {κ : GG n v} (h : κ ∈ IntegralGLSubgroup v (Fin n)) : invTranspose κ ∈ IntegralGLSubgroup v (Fin n) :=
  mem_integralGLSubgroup.2 ⟨fun i j => (mem_integralGLSubgroup.1 h).2 j i, fun i j => (mem_integralGLSubgroup.1 h).1 j i⟩
def IsAlmostDominant (L : ℕ) (g : GG n v) : Prop := ∀ u μ κ, UniT u → κ ∈ IntegralGLSubgroup v (Fin n) → g = u * tμ n v μ * κ →
  ∀ i j : Fin n, j.val = i + 1 → μ j - L ≤ μ i
theorem chn (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth π) (z) : ∃ L, ∀ ℓ, IsWhittakerFunctionalGL π ψ ℓ → ∀ g, ℓ (π g z) ≠ 0 → IsAlmostDominant L g := by
  obtain ⟨c, h⟩ := exists_conductor ψ hc h1
  obtain ⟨m, hm⟩ := ((eventually_all_finite (Jac.orb_fin hs integralGLSubgroup_compact z)).2 fun y _ => eventually_isCommonLevel hs hs y y).exists
  refine ⟨(c + m).toNat, fun ℓ w g e u μ κ hu hκ r i j l => ?_⟩
  have s := hm _ ⟨κ, hκ, rfl⟩
  rw [r, mul_assoc, pi_mul, w u hu, pi_mul] at e
  have := whittaker_torus_support_bound h w s.1 (x := π κ z) (fun k hk => (s.2 k hk).1) (right_ne_zero_of_mul e) i j l
  omega
theorem xi_bd (hc : Continuous ψ) (h1 : ψ ≠ 1) {x : (Fin m → Fv F v) → GG n v} (X : AdditiveUnipotentFamily π x) (z) : ∃ L : ℤ,
    ∀ (ℓ : V →ₗ[ℂ] ℂ) ξ, (∀ t, ℓ (π (x t) z) = ψ (t ⬝ᵥ ξ) * ℓ z) → ℓ z ≠ 0 → ‖ξ‖ ≤ qv v ^ L := by
  obtain ⟨c, h⟩ := exists_conductor ψ hc h1
  obtain ⟨ε, hε, e⟩ := Metric.eventually_nhds_iff.1 ((X.lc z).eventually_eq 0)
  obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := v) (half_pos hε)
  refine ⟨c - k, fun ℓ ξ q z' => not_lt.1 fun l => ?_⟩
  obtain ⟨w, w1, w2⟩ := Cond.exists_dot h l
  have := e (y := w) (by rw [dist_zero_right]; exact (w1.trans hk).trans_lt (half_lt_self hε))
  have q := q w
  rw [this, X.x0, map_one, Module.End.one_apply] at q
  exact w2 (Circle.coe_eq_one.1 ((mul_eq_right₀ z').1 q.symm))
theorem cpt_supp (L : ℕ) (M k : ℤ) : ∃ C, IsCompact C ∧ ∀ g : GG n v, vd g = k → IsAlmostDominant L g →
    ‖eA n _ ᵥ* g.val‖ ≤ qv v ^ M ∨ ‖(g⁻¹).val *ᵥ e1 n v‖ ≤ qv v ^ M → g ∈ (WhittakerFunctionals.UpperUnipotentGroup n v : Set (GG n v)) * C := by
  let R : ℤ := |k| + n * (|M| + L * n)
  refine ⟨_, (Set.finite_Icc (fun _ => -R) fun _ => R).isCompact_biUnion fun μ _ =>
    integralGLSubgroup_compact.image (continuous_const_mul (tμ n v μ)), fun g e z s => ?_⟩
  obtain ⟨u, μ, κ, hκ, hu, rfl⟩ := iwasawa_GL g
  have z := chain (z u μ κ hu hκ rfl)
  rw [valuationDet_mul, valuationDet_mul, vd_eq_zero_of_uniT hu, valuationDet_eq_zero_of_integral hκ, vd_torus_eq_sum, zero_add, add_zero] at e
  refine ⟨u, hu, _, Set.mem_biUnion (x := μ) ?_ ⟨κ, hκ, rfl⟩, (mul_assoc _ _ _).symm⟩
  have l := le_abs_self M
  have l0 := abs_nonneg M
  have k1 := le_abs_self k
  have k2 := neg_abs_le k
  have key : ∀ (ν : Fin n → ℤ) (B : ℤ), 0 ≤ B → (∀ a, -B ≤ ν a) → ∀ a, -(n * B) ≤ ν a ∧ ν a ≤ ∑ i, ν i + n * B := fun ν B b h a => by
    have p := Finset.single_le_sum (f := fun i => ν i + B) (fun i _ => by linarith [h i]) (Finset.mem_univ a)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at p
    have : (1 : ℤ) ≤ n := by exact_mod_cast a.pos
    constructor <;> nlinarith [h a]
  rcases n with _ | n
  · exact ⟨fun a => a.elim0, fun a => a.elim0⟩
  rcases s with s | s
  · rw [Units.val_mul, Units.val_mul, ← vecMul_vecMul, norm_vecMul_K hκ] at s
    have s := (norm_le_pi_norm _ (Fin.last n)).trans s
    rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, show (u.val * (tμ _ v μ).val) (Fin.last n) (Fin.last n) = (unif v ^ μ (Fin.last n)).val by
      simp [tμ, diagonalGL_val, hu _ _ le_rfl], norm_unif_zpow, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)] at s
    have := key μ (|M| + L * (n + 1 : ℕ)) (by positivity) fun a => by
      have := z (n - a) a (Fin.last n) (by have := a.2; simp; omega)
      have : (L : ℤ) * (n - a : ℕ) ≤ L * (n + 1 : ℕ) := by gcongr; omega
      omega
    exact ⟨fun a => by linarith [(this a).1, abs_nonneg k], fun a => by linarith [(this a).2]⟩
  · have u1 : (u⁻¹).val *ᵥ e1 (n + 1) v = e1 (n + 1) v := funext fun a => by
      have := (WhittakerFunctionals.UpperUnipotentGroup _ v).inv_mem hu a 0 (Fin.zero_le _)
      simp only [mulVec, dotProduct, e1, Fin.val_eq_zero_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, this, one_apply]
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, u1,
      ← vecMul_transpose, show (κ⁻¹).valᵀ = (invTranspose κ).val from rfl, norm_vecMul_K (inverseTranspose_mem_integralGL hκ)] at s
    have s := (norm_le_pi_norm _ (0 : Fin (n + 1))).trans s
    have t : (((tμ (n + 1) v μ)⁻¹).val *ᵥ e1 (n + 1) v) 0 = (unif v ^ (-μ 0)).val := by
      rw [← tμ_neg, tμ, diagonalGL_val, mulVec_diagonal]; simp [e1]
    rw [t, norm_unif_zpow, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)] at s
    have := key (-μ) (|M| + L * (n + 1 : ℕ)) (by positivity) fun a => by
      have := z a 0 a (by simp)
      have : (L : ℤ) * (a : ℕ) ≤ L * (n + 1 : ℕ) := by gcongr; exact a.2.le
      simp only [Pi.neg_apply]; omega
    simp only [Pi.neg_apply, Finset.sum_neg_distrib] at this
    exact ⟨fun a => by linarith [(this a).2], fun a => by linarith [(this a).1, abs_nonneg k]⟩
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RankinSelbergGammaFactors
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL MirabolicRankinSelberg E2 MeasureTheory.Measure
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n p q e j m : ℕ} {ψ : AddChar (Fv F v) Circle}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG n v) V} {Λ : V →ₗ[ℂ] ℂ}
def hh (a : GG p v) (b : GG q v) (x : Matrix (Fin q) (Fin p) (Fv F v)) : GG (p + q) v :=
  eb (p + q) 0 a * eb (p + q) p b * uu (p + q) p 0 x
theorem nd_eq_of_det_eq {g : GG n v} {h : GG m v} (e : g.val.det = h.val.det) (z) : nd z g = nd z h := by rw [nd, nd, e]
theorem nd_hh_eq_mul (z) (a : GG p v) (b : GG q v) (x) : nd z (hh a b x) = nd z a * nd z b := by
  rw [hh, normDetPow_mul, normDetPow_mul, nd_eq_of_det_eq (det_blockEmbed (by omega) a), nd_eq_of_det_eq (det_blockEmbed (by omega) b),
    nd_eq_of_det_eq (h := (1 : GG 0 v)) ((det_blockUnipotent₂ _).trans (by simp)), normDetPow_of_mem_integralGL _ (one_mem _), mul_one]
theorem eb_hh_eq_mul (h : p + q ≤ n) (a : GG p v) (b : GG q v) (x) : eb n 0 (hh a b x) = eb n 0 a * eb n p b * uu n p 0 x := by
  rw [hh, map_mul, map_mul, blockEmbed_blockEmbed (by omega) (by omega), blockEmbed_blockEmbed (by omega) (by omega),
    eb_uu_eq_uu_add (by omega) (by omega) (by omega) (by omega)]; simp only [zero_add]
theorem mid_id {A : Type} [CommRing A] (hn : p + q + 1 + e = n) (a : GL (Fin p) A) (b : GL (Fin q) A)
    (x' : Matrix (Fin q) (Fin e) A) (x : Matrix (Fin q) (Fin p) A) :
    om A n q * (eb n 0 b * (uu n 0 (q + 1) x' * uu n 0 (q + 1 + e) x)) * (om A n p * eb n 0 a) =
      om A n (p + q) * (eb n 0 a * eb n p b * uu n p 0 (x * a.val)) * uu n p (p + q + 1) x' := by
  rw [← cyclicShift_mul_cyclicShift (by omega), ← eb_mul_eb_comm (by omega) (by omega) (by omega) b, mul_assoc (eb n p b), ← uu_mul_eb_eq_eb_mul_uu_right (by omega) (by omega)]
  simp only [mul_assoc]
  rw [eb_mul_uu_comm (by omega) (by omega) (by omega) a, ← mul_assoc (uu n p 0 x), blockUnipotent_comm (by omega) (by omega) x]
  simp only [← mul_assoc (om A n p)]
  rw [om_mul_eb (o := p) (o' := 0) (by omega) (by omega) (by omega), mul_assoc (eb n 0 b), mul_assoc (uu _ _ _ x'), ← mul_assoc (om A n p),
    om_mul_uu (a' := 0) (b' := q + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), mul_assoc (uu _ _ _ x'),
    ← mul_assoc (om A n p), om_mul_uu (a' := 0) (b' := q + 1 + e) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [mul_assoc]
def cI (D : GG (p + q) v → ℂ) (s : GG p v × GG q v → ℂ) (k : ℤ × ℤ) (ω : (GG p v × GG q v) × LocalRectangularArray v q p) : ℂ :=
  if vd ω.1.1 = k.1 ∧ vd ω.1.2 = k.2 then D (hh ω.1.1 ω.1.2 (of ω.2)) * s ω.1 else 0
def leviBlockProductMeasure (v : Pl F) (p q : ℕ) : Measure ((GG p v × GG q v) × LocalRectangularArray v q p) := ((mN p v).prod (mN q v)).prod (mM v q p)
def D0 (W : GG n v → ℂ) (h : GG m v) : ℂ := W (eb n 0 h) * nd (-(((n : ℂ) - m) / 2)) h
def D2 (ψ : AddChar (Fv F v) Circle) (e : ℕ) (W : GG n v → ℂ) (h : GG m v) : ℂ :=
  (selfDualVolume₂ ψ ^ (e * m) : ℝ) * PartialUnipotentIntegral e W h * nd (((n : ℂ) - m) / 2 - 1) h
variable (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs : Smooth π)
include hc h1 hs
theorem eventually_mem_box_of_unipotent_ne_zero {o} (ho : m ≤ o) (hm : m ≤ n) (y) : ∀ᶠ R : ℤ in atTop, ∀ ℓ ∈ UpperBlockEquivariantFunctionals ψ π o j m, ∀ x : LocalRectangularArray v m j,
    ℓ (π (uu n 0 (o + 1) (of x)) y) ≠ 0 → x ∈ MatrixNormBall v m j R := by
  have c : Continuous fun x : LocalRectangularArray v j m => uu n 0 (o + 1) (of x)ᵀ := continuous_blockUnipotent₂.comp (eT v j m).continuous
  refine (eventually_mem_box_of_functional_ne_zero (cont_inv hc) (inv_ne_one.2 h1) hs c (fun _ _ => blockUnipotent_add₂ _ _) (fun r => additiveActionData_row hs (o + r) 0)
    (ord := fun r => j - r) (fun a b e => Fin.ext (by have := a.2; have := b.2; dsimp only at e; omega))
    (fun ℓ h r x w y hx => UpperBlockEquivariantFunctionals.eq h ho hm r x w y fun a e => hx a (by have := r.2; rw [Fin.lt_def] at e; omega)) (j + 1) y).mono
    fun R h ℓ a x z s t => h ℓ a (fun a b => x b a) (fun a e => absurd e (by omega)) z t s
theorem mid_int (w : IsWhittakerFunctionalGL π ψ Λ) (hn : p + q < n) (hp : 0 < p) (hq : 0 < q) (z) {s : GG p v × GG q v → ℂ} (cs : Continuous s)
    (is : ∀ a b u u', UniT u → UniT u' → ‖s (u * a, u' * b)‖ = ‖s (a, b)‖) (k : ℤ × ℤ) :
    Integrable (fun x : GG p v × GG q v => if vd x.1 = k.1 ∧ vd x.2 = k.2 then
      Λ (π (om _ n p * (eb n 0 x.1 * eb n p x.2)) z) * s x else 0) ((mN p v).prod (mN q v)) := by
  have r1 : ∀ (u a : GG p v) (b : GG q v), om _ n p * (eb n 0 (u * a) * eb n p b) = eb n (n - p) u * (om _ n p * (eb n 0 a * eb n p b)) :=
    fun u a b => by rw [map_mul, mul_assoc, ← mul_assoc, om_mul_eb (o' := n - p) (by omega) (by omega) (by omega), mul_assoc]
  have r2 : ∀ (a : GG p v) (u b : GG q v), om _ n p * (eb n 0 a * eb n p (u * b)) = eb n 0 u * (om _ n p * (eb n 0 a * eb n p b)) :=
    fun a u b => by
      rw [map_mul, ← mul_assoc (eb n 0 a), eb_mul_eb_comm (by omega) (by omega) (by omega) a u, mul_assoc, ← mul_assoc,
        om_mul_eb (o' := 0) (by omega) (by omega) (by omega), mul_assoc]
  obtain ⟨L1, a1⟩ := chn hc h1 (Jac.smooth_comp hs (eb n 0 : GG p v →* _) continuous_eb) z
  obtain ⟨L2, a2⟩ := chn hc h1 (Jac.smooth_comp hs (eb n p : GG q v →* _) continuous_eb) z
  obtain ⟨M1, b1⟩ := xi_bd hc h1 (additiveActionData_row (m := p) hs (n - p - 1 + p) 0) z
  obtain ⟨M2, b2⟩ := xi_bd hc h1 (additiveActionData_column (m := q) hs p (p + q)) z
  obtain ⟨C1, c1, d1⟩ := cpt_supp (n := p) (v := v) L1 M1 k.1
  obtain ⟨C2, c2, d2⟩ := cpt_supp (n := q) (v := v) L2 M2 k.2
  refine int_of (N := (WhittakerFunctionals.UpperUnipotentGroup p v : Set (GG p v)) ×ˢ (WhittakerFunctionals.UpperUnipotentGroup q v : Set (GG q v))) (c1.prod c2) ?_ ?_ ?_ fun x z' => ?_
  · rw [Set.prod_mul_prod_comm, prod_prod]; exact ENNReal.mul_lt_top (mN_NU_mul_lt_top_of_isCompact c1) (mN_NU_mul_lt_top_of_isCompact c2)
  · simp only [ite_and]
    refine cut_cont (cut_cont (Continuous.mul (((GelfandKazhdan.orb_lc hs z).comp Λ).continuous.comp ?_) cs)
      (isLocallyConstant_valuationDet.comp_continuous continuous_snd) _) (isLocallyConstant_valuationDet.comp_continuous continuous_fst) _
    exact continuous_const.mul ((continuous_eb.comp continuous_fst).mul (continuous_eb.comp continuous_snd))
  · rintro ⟨u, u'⟩ ⟨hu, hu'⟩ ⟨a, b⟩
    simp only [Prod.mk_mul_mk, valuationDet_mul, vd_eq_zero_of_uniT hu, vd_eq_zero_of_uniT hu', zero_add]
    split_ifs
    · rw [r1, r2, pi_mul, pi_mul (eb n 0 u'), w _ (uniT_eb (by omega) hu), w _ (uniT_eb (by omega) hu'), norm_mul, norm_mul, norm_mul,
        is a b u u' hu hu', Circle.norm_coe, Circle.norm_coe, one_mul, one_mul, norm_mul]
    · rfl
  obtain ⟨a, b⟩ := x
  split_ifs at z' with t
  swap; · exact (z' rfl).elim
  have z' := left_ne_zero_of_mul z'
  rw [Set.prod_mul_prod_comm]
  refine ⟨d1 a t.1 (a1 (Λ ∘ₗ π (om _ n p * eb n p b)) (fun u hu y => ?_) a ?_) (.inr (b1 (Λ ∘ₗ π _) _ (fun t => ?_) z')),
    d2 b t.2 (a2 (Λ ∘ₗ π (om _ n p * eb n 0 a)) (fun u hu y => ?_) b ?_) (.inl (b2 (Λ ∘ₗ π _) _ (fun t => ?_) z'))⟩
  · have := r1 u 1 b
    simp only [mul_one, map_one, one_mul] at this
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, ← pi_mul]
    rw [mul_assoc, ← eb_mul_eb_comm (by omega) (by omega) (by omega) u, whittaker_apply_unipotent_mul w (uniT_eb (by omega) hu) this, supA_eb (by omega)]
  · simp only [LinearMap.comp_apply, MonoidHom.comp_apply, ← pi_mul]
    rwa [mul_assoc, ← eb_mul_eb_comm (by omega) (by omega) (by omega) a]
  · simp only [LinearMap.comp_apply]
    rw [whittaker_om_levi_uu_row w a b (by omega) (by omega), superdiagonalSum_blockUnipotent (by omega), dif_pos (by omega), dotProduct_mulVec]
    congr 3
    rw [dotProduct, Finset.sum_eq_single ⟨0, hp⟩ (fun i _ e => by
      rw [e1, if_neg (fun c => e (Fin.ext c)), mul_zero]) (by simp), e1, if_pos rfl, mul_one]
    rfl
  · have := r2 a u 1
    simp only [mul_one, map_one] at this
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, ← pi_mul]
    rw [mul_assoc, whittaker_apply_unipotent_mul w (uniT_eb (by omega) hu) this, supA_eb (by omega)]
  · simpa only [LinearMap.comp_apply, MonoidHom.comp_apply, ← pi_mul, mul_assoc] using z'
  · simp only [LinearMap.comp_apply, ← pi_mul]
    obtain ⟨q, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [mul_assoc, mul_assoc, eb_mul_uu_eq_uu_mul_left (by omega) (by omega), ← mul_assoc (eb n 0 a), eb_mul_uu_comm (by omega) (by omega) (by omega),
      mul_assoc, ← mul_assoc, om_mul_uu (a' := 0) (b' := q + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      mul_assoc, pi_mul, w _ (blockUnipotent_unitriangular (by omega) _), superdiagonalSum_blockUnipotent (by omega), dif_pos (by omega)]
    congr 3
    simp only [dotProduct, MirabolicRankinSelberg.lastBasisVector_vecMul₂, mul_apply, cl, of_apply, mul_comm]; rfl
omit hs
theorem core {ρ : AutomorphicComparison.Rp (GG n v)} (hs : Smooth ρ.π) {Λ} (w : IsWhittakerFunctionalGL ρ.π ψ Λ) (hn : p + q + 1 + e = n) (hp : 0 < p) (hq : 0 < q)
    {𝒲 𝒲' A B A' B'} (f1 : FEl ψ (Wh ρ ψ) 𝒲 q e A B) (f2 : FEl ψ (Wh ρ ψ) 𝒲' 0 (e + p) A' B') {s : GG p v × GG q v → ℂ}
    (cs : Continuous s) (is : ∀ a b u u', UniT u → UniT u' → ‖s (u * a, u' * b)‖ = ‖s (a, b)‖)
    (s1 : ∀ b, (fun a => nd (q / 2) a * s (a, b)) ∈ 𝒲) (s2 : ∀ a, (fun b => nd (-(p / 2)) b * s (a, b)) ∈ 𝒲') (y)
    (i0 : ∀ k, Integrable (cI (D0 (Wf ρ.π Λ y)) s k) (leviBlockProductMeasure v p q)) (i2 : ∀ k, Integrable (cI (D2 ψ e (Wf ρ.π Λ y)) s k) (leviBlockProductMeasure v p q)) :
    aeval S1 A (aeval S2 A' fun k => ∫ ω, cI (D2 ψ e (Wf ρ.π Λ y)) s k ω ∂leviBlockProductMeasure v p q) =
      aeval S2 B' (aeval S1 B fun k => ∫ ω, cI (D0 (Wf ρ.π Λ y)) s k ω ∂leviBlockProductMeasure v p q) := by
  obtain ⟨R, R1, R2⟩ := ((eventually_mem_box_of_unipotent_ne_zero (j := e) (m := p) (o := p + q) hc h1 hs (by omega) (by omega) y).and
    (eventually_mem_box_of_unipotent_ne_zero (j := e) (m := p + q) (o := p + q) hc h1 hs (by omega) (by omega) y)).exists
  obtain ⟨z, hz⟩ := GelfandKazhdan.ex_int ((GelfandKazhdan.orb_lc hs y).comp_continuous (continuous_blockUnipotent_of (n := n) (o := 0) (o' := p + q + 1))) (mM v p e) (isCompact_matrixNormBall R)
  have hz' : ∀ ℓ : ρ.Y →ₗ[ℂ] ℂ, (∀ x : LocalRectangularArray v p e, ℓ (ρ.π (uu n 0 (p + q + 1) (of x)) y) ≠ 0 → x ∈ MatrixNormBall v p e R) →
      ∫ x, ℓ (ρ.π (uu n 0 (p + q + 1) (of x)) y) ∂mM v p e = ℓ z := fun ℓ h => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by_contra fun c => hx (h x c)]; exact (hz ℓ).symm
  let t : GG p v × GG q v → ℂ := fun x => (selfDualVolume₂ ψ ^ (e * p) : ℝ) * nd (q / 2 + ((n - p) / 2 - 1)) x.1 * nd (-((n - q) / 2) - p / 2) x.2 * s x
  let g1 : ℤ × ℤ → GG p v × GG q v → ℂ := fun k x => if vd x.1 = k.1 ∧ vd x.2 = k.2 then
    Λ (ρ.π (om _ n p * (eb n 0 x.1 * eb n p x.2)) z) * t x else 0
  have i1 : ∀ k, Integrable (g1 k) ((mN p v).prod (mN q v)) := mid_int hc h1 hs w (by omega) hp hq z
    (((continuous_const.mul ((continuous_normDetPow _).comp continuous_fst)).mul ((continuous_normDetPow _).comp continuous_snd)).mul cs)
    fun a b u u' hu hu' => by
      simp only [t, norm_mul, is a b u u' hu hu', normDetPow_mul, nd_eq_of_det_eq (h := (1 : GG 0 v)) ((WhittakerFunctionals.IsUpperUnitriangular₄.det hu).trans (by simp)),
        nd_eq_of_det_eq (h := (1 : GG 0 v)) ((WhittakerFunctionals.IsUpperUnitriangular₄.det hu').trans (by simp)), normDetPow_of_mem_integralGL _ (one_mem _), norm_one, one_mul]
  have pn : (n : ℂ) = p + q + 1 + e := by exact_mod_cast hn.symm
  apply smul_right_injective _ (Ja.selfDualVolume_pow_ne_zero hc h1 (q * p))
  simp only [← map_smul]
  refine two_step (c1 := fun k => ∫ x, g1 k x ∂(mN p v).prod (mN q v)) (fun j => ?_) fun i => ?_
  · have J := fun i => ((i0 (i, j)).integral_prod_left.const_mul ((selfDualVolume₂ ψ ^ (q * p) : ℝ) : ℂ))
    have K := fun i => (congrArg (((selfDualVolume₂ ψ ^ (q * p) : ℝ) : ℂ) * ·) (integral_prod _ (i0 (i, j)))).trans
      ((integral_const_mul _ _).symm.trans (integral_prod_symm _ (J i)))
    simp only [Pi.smul_apply, smul_eq_mul, leviBlockProductMeasure, K, fun i => integral_prod_symm _ (i1 (i, j))]
    refine aeval_integral_eq_of_aeval_eq (fun i => (i1 (i, j)).integral_prod_right) (fun i => (J i).integral_prod_right) fun b => ?_
    by_cases hb : vd b = j
    swap; · simp [g1, cI, hb, ← Pi.zero_def]
    have := congrArg (nd (-((n - q) / 2) - p / 2) b • ·) (f1 _ ⟨Λ, w, ρ.π (eb n p b) y, rfl⟩ _ (s1 b))
    simp only [← map_smul, aS, bS, ← zetaSeriesCoefficient_smul] at this
    convert this using 2 <;> funext i <;> refine integral_congr_ae (.of_forall fun a => ?_) <;> simp only [g1, cI, hb, and_true]
      <;> split_ifs with ha <;> try simp only [integral_zero, mul_zero]
    · have r := hz' (Λ ∘ₗ ρ.π (om _ n p * (eb n 0 a * eb n p b))) (R1 _ (translated_whittakerFunctional_mem w a b le_rfl (by omega)))
      simp only [LinearMap.comp_apply, ← pi_mul] at r
      simp only [PartialUnipotentIntegral, ← pi_mul, ← r, t, normDetPow_add, show n - e = p + q + 1 by omega]
      simp only [mul_assoc, ← eb_mul_uu_comm (n := n) (j := p) (o := p) (a := 0) (b := p + q + 1) (l := e) (by omega) (by omega) (by omega) b]
      ring
    · have r := int_left' (m := p) b fun x => Λ (ρ.π (eb n 0 a * uu n p 0 x * eb n p b) y)
      simp only [D0, Wf, eb_hh_eq_mul (show p + q ≤ n by omega), nd_hh_eq_mul, mul_assoc, eb_mul_uu_eq_uu_mul_left (n := n) (o := p) (o' := 0) (j := p) (by omega) (by omega) b,
        integral_mul_const, LeftSideUnipotentIntegral, ← pi_mul] at r ⊢
      rw [r, show -(((n : ℂ) - (p + q : ℕ)) / 2) = q / 2 + -((n - p) / 2) by push_cast; ring, normDetPow_add,
        show -(((n : ℂ) - q) / 2) - p / 2 = -p + (q / 2 + -((n - p) / 2)) by ring, normDetPow_add (-p)]
      ring
  · have J := fun j => ((i2 (i, j)).integral_prod_left.const_mul ((selfDualVolume₂ ψ ^ (q * p) : ℝ) : ℂ))
    have K := fun j => (congrArg (((selfDualVolume₂ ψ ^ (q * p) : ℝ) : ℂ) * ·) (integral_prod _ (i2 (i, j)))).trans
      ((integral_const_mul _ _).symm.trans (integral_prod _ (J j)))
    simp only [Pi.smul_apply, smul_eq_mul, leviBlockProductMeasure, K, fun j => integral_prod _ (i1 (i, j))]
    refine aeval_integral_eq_of_aeval_eq (fun j => (J j).integral_prod_left) (fun j => (i1 (i, j)).integral_prod_left) fun a => ?_
    by_cases ha : vd a = i
    swap; · simp [g1, cI, ha, ← Pi.zero_def]
    have := congrArg (((selfDualVolume₂ ψ ^ (e * p) : ℝ) * nd (q / 2 + ((n - p) / 2 - 1)) a) • ·)
      (f2 _ ⟨Λ, w, ρ.π (om _ n p * eb n 0 a) z, rfl⟩ _ (s2 a))
    simp only [← map_smul, aS, bS, ← zetaSeriesCoefficient_smul] at this
    convert this using 2 <;> funext j <;> refine integral_congr_ae (.of_forall fun b => ?_) <;> simp only [g1, cI, ha, true_and]
      <;> split_ifs with hb <;> try simp only [integral_zero, mul_zero]
    swap
    · rw [LJ_zero_eq_apply_eb, ← pi_mul, ← mul_assoc (eb n 0 b), ← om_mul_eb (p := p) (o := p) (by omega) (by omega) (by omega),
        mul_assoc (om _ n p), ← eb_mul_eb_comm (by omega) (by omega) (by omega) a]
      simp only [t, sub_eq_add_neg _ ((p : ℂ) / 2), normDetPow_add]; push_cast; ring
    have I := (exists_RJ_Wf_eq_and_integrable (m := q) (j := e + p) hc h1 hs w (by omega) (ρ.π (om _ n p * eb n 0 a) z)).choose_spec b |>.2
    have k : PartialUnipotentIntegral (e + p) (Wf ρ.π Λ (ρ.π (om _ n p * eb n 0 a) z)) b =
        nd (-q) a * ∫ x, PartialUnipotentIntegral e (Wf ρ.π Λ y) (hh a b (of x)) ∂mM v q p := by
      rw [← int_right' a fun x => PartialUnipotentIntegral e (Wf ρ.π Λ y) (hh a b x), PartialUnipotentIntegral, (int_C _).1, integral_prod_symm _ ((int_C _).2 I)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have I' := (exists_RJ_Wf_eq_and_integrable (m := p + q) (j := e) hc h1 hs w (by omega) y).choose_spec (hh a b (HMul.hMul (of x) a.val)) |>.2
      simp only [PartialUnipotentIntegral]
      rw [(int_R _).1, integral_prod_symm _ ((int_R _).2 I')]
      refine integral_congr_ae (.of_forall fun x' => ?_)
      have u : ∀ x'' : LocalRectangularArray v p e, uu n 0 (p + q + 1) (of (Fin.append x'' x')) = uu n p (p + q + 1) (of x') * uu n 0 (p + q + 1) (of x'') :=
        fun x'' => by
          rw [uu_eq_mul_split_rows (by omega), blockUnipotent_comm (by omega) (by omega), zero_add]; congr 2 <;> ext <;> simp
      have r := hz' (Λ ∘ₗ ρ.π (om _ n (p + q) * eb n 0 (hh a b (HMul.hMul (of x) a.val)) * uu n p (p + q + 1) (of x'))) fun x'' z' s t => by
        have := R2 _ (translated_whittakerFunctional_mem w (hh a b (HMul.hMul (of x) a.val)) (1 : GG 0 v) le_rfl (by omega)) (Fin.append x'' x') (by
          simpa only [u, ← e0, LinearMap.comp_apply, ← pi_mul, mul_assoc] using z') (Fin.castAdd q s) t
        rwa [Fin.append_left] at this
      simp only [LinearMap.comp_apply, ← pi_mul, mul_assoc] at r
      simp only [Wf, show n - e = p + q + 1 by omega, u, mul_assoc, r]
      rw [uu_eq_mul_split_cols (by omega), show (of fun a => Fin.append (x' a) (x a)).submatrix id (Fin.castAdd p) = of x' by ext; simp,
        show (of fun a => Fin.append (x' a) (x a)).submatrix id (Fin.natAdd e) = of x by ext; simp, eb_hh_eq_mul (by omega),
        show n - (e + p) = q + 1 by omega, ← pi_mul, mid_id hn]
      simp only [mul_assoc]
    have k' : ∀ W, (fun g => Λ (ρ.π g W)) = Wf ρ.π Λ W := fun _ => rfl
    simp only [k', k, D2, nd_hh_eq_mul, integral_mul_const, integral_const_mul]
    rw [show ((n : ℂ) - (p + q : ℕ)) / 2 - 1 = (q / 2 + ((n - p) / 2 - 1)) + -q by push_cast; ring, normDetPow_add _ (-q) a,
      show (q : ℂ) / 2 + ((n - p) / 2 - 1) + -q = -(p / 2) + ((n - q) / 2 - 1) by ring, normDetPow_add (-(p / 2))]
    push_cast; ring
end LocalHarmonicAnalysis.RankinSelbergGammaFactors
end
end
