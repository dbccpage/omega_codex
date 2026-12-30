import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.Nonvanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.LocalCharacters
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter SymmetricPowerDeduction.Loc Complex
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.H SymmetricPowerDeduction.AutomorphicData AutomorphicRepresentationsGL.EulerProductAnalysis AutomorphicRepresentationsGL.LandauNonvanishing
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : SymmetricPowerDeduction.TotallyRealSubfield} {ω : IdeleGroup₄ K.K →* ℂˣ} {p : Finset (RealInfinitePlace₂ K.K)} {τ : RealInfinitePlace₂ K.K → ℝ} {c : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → ℂ} {s : ℂ}
lemma one_sub_zz_ne_zero (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 ≤ s.re) (v) : 1 - eulerFactorTerm c s v ≠ 0 := fun e => by
  have := q_two v
  have := (norm_eulerTerm_le_absNorm_rpow₂ (s := s) hc v).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  rw [← sub_eq_zero.1 e] at this; simp at this
def FiniteEulerPolynomial (S : Finset (SymmetricPowerDeduction.Pl K)) (c : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → ℂ) (s : ℂ) : ℂ := ∏ v ∈ S.toLeft, (1 - eulerFactorTerm c s v)
lemma differentiable_Ef (S : Finset (SymmetricPowerDeduction.Pl K)) (c) : Differentiable ℂ (FiniteEulerPolynomial S c) := by
  refine Differentiable.fun_finsetProd fun v _ => (differentiable_const _).sub ((differentiable_const _).mul
    (differentiable_id.neg.const_cpow (.inl ?_)))
  have := q_two v
  exact_mod_cast (by linarith : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≠ 0)
lemma part (S : Finset (SymmetricPowerDeduction.Pl K)) (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 < s.re) {a}
    (h : HasProd (fun v : Out S => (1 - eulerFactorTerm c s v.1)⁻¹) a) : a = EulerProductLFunction c s * FiniteEulerPolynomial S c s := by
  have := (HasProd.mul_isCompl (f := fun v => (1 - eulerFactorTerm c s v)⁻¹) (s := S.toLeft) (t := {v | Sum.inl v ∉ S})
    (by rw [show {v | Sum.inl v ∉ S} = (↑S.toLeft : Set _)ᶜ by ext; simp]; exact isCompl_compl) (S.toLeft.hasProd _) h).unique (hasProd_eulerFactor_Lf hc hs)
  rw [← this, FiniteEulerPolynomial, mul_right_comm, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun v _ => inv_mul_cancel₀ (one_sub_zz_ne_zero hc hs.le v), one_mul]
lemma summable_term_pow (S : Finset (SymmetricPowerDeduction.Pl K)) (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 < s.re) :
    Summable (term (fun v k => c v ^ k) S s) :=
  (sumL K.K c s hc hs).of_norm.comp_injective (i := fun x : Out S × ℕ => (x.1.1, x.2))
    (Subtype.val_injective.prodMap Function.injective_id)
lemma EE_eq_Lf_mul_finiteEulerPolynomial (S : Finset (SymmetricPowerDeduction.Pl K)) (hc : ∀ v, ‖c v‖ ≤ 1) (hs : 1 < s.re) :
    EulerProductFunction (fun v k => c v ^ k) S s = EulerProductLFunction c s * FiniteEulerPolynomial S c s := by
  have lt : ∀ p, ‖eulerFactorTerm c s p‖ < 1 := fun p => (norm_eulerTerm_le_half₂ hc hs p).trans_lt (by norm_num)
  have a : ∀ p : Out S, HasSum (fun n : ℕ => term (fun v k => c v ^ k) S s (p, n)) (-Complex.log (1 - eulerFactorTerm c s p.1)) :=
    fun p => by
      have := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log (lt p))
      refine HasSum.congr_fun (by simpa using this) fun n => lt_eq (p.1, n)
  refine part S hc hs (((summable_term_pow S hc hs).hasSum.prod_fiberwise a).cexp.congr_fun fun v => ?_)
  simp only [Function.comp, Complex.exp_neg, Complex.exp_log (one_sub_zz_ne_zero hc hs.le _)]
lemma gam_diff (p : Finset (RealInfinitePlace₂ K.K)) (τ) : Differentiable ℂ fun s => (TwistedGammaFactor p τ s)⁻¹ := by
  simp only [TwistedGammaFactor, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul, ← Finset.prod_inv_distrib]
  exact Differentiable.fun_finsetProd fun w _ => differentiable_Gammaℝ_inv.comp (by fun_prop)
lemma zeta (K : SymmetricPowerDeduction.TotallyRealSubfield) : ∃ N : ℂ → ℂ, Differentiable ℂ N ∧ ∀ s : ℂ, 1 < s.re → N s = (s - 1) * EulerProductLFunction (fun _ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K => 1) s := by
  have h : IsUnitaryHeckeOfInfinityType (1 : IdeleGroup₄ K.K →* ℂˣ) ∅ 0 := ⟨continuous_const, fun _ => rfl, by simp, by simp, by simp [wf]⟩
  obtain ⟨f, g, df, -, -, h1, -⟩ := hecke_functional_equation₂ h
  have d := df.fun_mul (gam_diff (K := K) ∅ 0)
  refine ⟨fun s => -dslope (fun s => f s * (TwistedGammaFactor (∅ : Finset (RealInfinitePlace₂ K.K)) 0 s)⁻¹) 0 s, (ds d 0).neg, fun s hs => ?_⟩
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K.K) := inferInstance
  have := sub_mul_dslope_of_eq_zero (f := fun s => f s * (TwistedGammaFactor (∅ : Finset (RealInfinitePlace₂ K.K)) 0 s)⁻¹) (c := 0) (by
    rw [TwistedGammaFactor, Finset.prod_eq_zero (Finset.mem_univ (AutomorphicRepresentationsGL.rp w₀)) (by simp [Gammaℝ_def])]; simp) s
  have s0 : s ≠ 0 := by simpa using (add_mul_I_ne_zero_and_ne_one hs 0).1
  have g := twistedGammaFactor_ne_zero (t := 0) (∅ : Finset (RealInfinitePlace₂ K.K)) (one_pos.trans hs)
  rw [(h1 s hs).1, show hc (1 : IdeleGroup₄ K.K →* ℂˣ) = fun _ => 1 by ext; simp [hc, UnrAt], sub_zero] at this
  apply mul_left_cancel₀ s0
  rw [mul_neg, this]; field_simp; ring
theorem nonvan (h : IsUnitaryHeckeOfInfinityType ω p τ) : ∃ N Q : ℂ → ℂ, Differentiable ℂ N ∧ Differentiable ℂ Q ∧
    (∀ s : ℂ, 1 < s.re → N s = Q s * EulerProductLFunction (hc ω) s) ∧ ∀ s : ℂ, s.re = 1 → N s ≠ 0 := by
  obtain ⟨P, P0, hP⟩ := Ring.exists_maximal_of_not_isField (RingOfIntegers.not_isField K.K)
  let v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K := ⟨P, hP.isPrime, P0⟩
  obtain ⟨T, hT⟩ := ex_fin (eventually_conductor_eq_zero h)
  let S : Finset (SymmetricPowerDeduction.Pl K) := (insert v₀ T).disjSum ∅
  obtain ⟨Z, dZ, hZ⟩ := zeta K
  have e1 : AutomorphicRepresentationsGL.LandauNonvanishing.sq (1 : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → ℕ → ℂ) = fun v k => (fun _ => (1 : ℂ)) v ^ k := by ext; simp [AutomorphicRepresentationsGL.LandauNonvanishing.sq]
  have D : Dg 1 S 1 fun s => Z s * FiniteEulerPolynomial S (fun _ => 1) s := ⟨dZ.fun_mul (differentiable_Ef _ _),
    mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := v₀) (by simp [S]) (by simp [eulerFactorTerm])),
    fun s hs => e1 ▸ summable_term_pow S (by simp) hs, fun s hs => by rw [e1, EE_eq_Lf_mul_finiteEulerPolynomial S (by simp) hs, hZ s hs, mul_assoc]⟩
  have re1 {s : ℂ} (hs : s.re = 1) : s = 1 + s.im * I := by apply Complex.ext <;> simp [hs]
  by_cases o : ω = 1
  · refine ⟨Z, fun s => s - 1, dZ, by fun_prop, fun s hs => ?_, fun s hs => ?_⟩
    · rw [hZ s hs, o]; congr 2; ext; simp [hc, UnrAt]
    · rw [re1 hs]; exact left_ne_zero_of_mul (eq2 le_rfl D s.im)
  obtain ⟨f, g, df, -, -, h1, -, h3, -⟩ := hecke_functional_equation₂ h
  obtain ⟨f1, f0, -⟩ := h3 o
  let G : ℂ → ℂ := fun s => -dslope (dslope f 0) 1 s * (TwistedGammaFactor p τ s)⁻¹
  have dG : Differentiable ℂ G := (ds (ds df 0) 1).neg.fun_mul (gam_diff p τ)
  have hG (s : ℂ) (hs : 1 < s.re) : G s = EulerProductLFunction (hc ω) s := by
    have a := sub_mul_dslope_of_eq_zero f0
    have b := sub_mul_dslope_of_eq_zero (f := dslope f 0) (c := 1) (by simpa [f1] using a 1) s
    have n := add_mul_I_ne_zero_and_ne_one hs 0
    have g := twistedGammaFactor_ne_zero (t := τ) p (one_pos.trans hs)
    simp only [ofReal_zero, zero_mul, add_zero] at n
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero n.1 n.2) g)
    rw [← (h1 s hs).1, ← a, ← b]; simp only [G]; field_simp; ring
  refine ⟨G, 1, dG, differentiable_const _, fun s hs => by simp [hG s hs], fun s hs => ?_⟩
  let b : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → ℕ → ℂ := fun v k => if Sum.inl v ∈ S then 1 else hc ω v ^ k
  have e2 : AutomorphicRepresentationsGL.LandauNonvanishing.sq b = AutomorphicRepresentationsGL.LandauNonvanishing.sq 1 := by
    ext v k; simp only [AutomorphicRepresentationsGL.LandauNonvanishing.sq, b]; split_ifs with c
    · rfl
    · rw [hc, if_pos ((conductor_eq_zero_iff_unramifiedAt h).1 (hT v fun e => c (by simp [S, e]))), norm_pow, h.un]; simp
  have e3 (s) : term (1 * b) S s = term (fun v k => hc ω v ^ k) S s := funext fun x => by
    simp only [term, one_mul, b, if_neg x.1.2]
  rw [re1 hs]
  exact left_ne_zero_of_mul (eq1 D (b := b) ⟨D.d, D.z, e2 ▸ D.sm, e2 ▸ D.e⟩ (fun s hs => e3 s ▸ summable_term_pow S (norm_hc_le_one h) hs)
    (dG.fun_mul (differentiable_Ef S (hc ω))) (fun s hs => by rw [EulerProductFunction, e3, ← EulerProductFunction, EE_eq_Lf_mul_finiteEulerPolynomial S (norm_hc_le_one h) hs, hG s hs]) s.im)
theorem sh : ShahidiNonvanishingRank 1 := by
  intro K π S α L x₀ _ u _ H mL hL z hz
  obtain ⟨χ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke π
  rw [AutomorphicRepresentationsGL.Hecke.unitary_iff] at u
  obtain ⟨e, t, r⟩ := exists_ReD_of_unitary (IsUnitaryHeckeCharacter₈.mul u u)
  have h := isUnitaryHeckeOfInfinityType_normalise (IsUnitaryHeckeCharacter₈.mul u u) r
  set σ := mean t
  set ω := nz (χ.hmul χ) σ
  obtain ⟨N, Q, dN, dQ, h1, h2⟩ := nonvan h
  have loc (v : Out S) (s : ℂ) : SymplecticTransfer.iSym (α v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)) = 1 - eulerFactorTerm (hc ω) (s + σ * I) v.1 := by
    obtain ⟨a, b⟩ := ((BaseChangeRankOne.one_loc χ v.1).hecke (χ.loc_cont _) _).1 (H v.1 v.2)
    have e : ∀ b, (χ.hmul χ).loc v.1 b = χ.loc v.1 b * χ.loc v.1 b := fun b => by simp only [AutomorphicRepresentationsGL.Hecke.loc_apply]; rfl
    have c : cond (pt K v.1) ((χ.hmul χ).loc v.1) = 0 := (cond_zero (x := pt K v.1) ((χ.hmul χ).loc_cont v.1)).2 fun y hy =>
      (e y).trans (by rw [a y ((LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := pt K v.1) y).trans (by rw [show od y = 0 from hy]; simp)), one_mul])
    rw [← parameterLFactorInv_eq_one_sub_zz h, ← loc_nz]
    refine Eq.trans ?_ (LocalCoefficients.Loc.linv (x := pt K v.1) ((χ.hmul χ).loc_cont v.1) s).symm
    rw [LocalCoefficients.Loc.al, if_pos c]
    erw [e]
    simp [SymplecticTransfer.iSym, b]; rfl
  let F : ℂ → ℂ := fun s => N (s + σ * I) * FiniteEulerPolynomial S (hc ω) (s + σ * I)
  have aF (s) : AnalyticAt ℂ F s := (an dN _ s).mul (an (differentiable_Ef _ _) _ s)
  have m : MeromorphicOn (fun s => L s * Q (s + σ * I) - F s) Set.univ := fun s _ =>
    ((mL s trivial).mul (an dQ _ s).meromorphicAt).sub (aF s).meromorphicAt
  have top : meromorphicOrderAt (fun s => L s * Q (s + σ * I) - F s) z = ⊤ := by
    by_contra n
    refine m.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ trivial
      (y := (max 1 x₀ + 1 : ℝ)) trivial n (meromorphicOrderAt_eq_top_iff.2 (eventually_nhdsWithin_of_eventually_nhds ?_))
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show max 1 x₀ < ((max 1 x₀ + 1 : ℝ) : ℂ).re by simp)] with s hs
    have hs := max_lt_iff.1 hs
    have hs' : 1 < (s + σ * I).re := by simpa using hs.1
    have := hL s hs.2
    simp only [AutomorphicRepresentationsGL.SymAt, loc] at this
    rw [part S (norm_hc_le_one h) hs' this]; simp only [F, h1 _ hs']; ring
  have e : meromorphicOrderAt (L * fun s => Q (s + σ * I)) z = meromorphicOrderAt F z :=
    meromorphicOrderAt_congr ((meromorphicOrderAt_eq_top_iff.1 top).mono fun s hs => sub_eq_zero.1 hs)
  have hz' : (z + σ * I).re = 1 := by simpa using hz
  have F0 : F z ≠ 0 := mul_ne_zero (h2 _ hz') (Finset.prod_ne_zero_iff.2 fun v _ => one_sub_zz_ne_zero (norm_hc_le_one h) hz'.ge v)
  rw [meromorphicOrderAt_mul (mL z trivial) (an dQ _ z).meromorphicAt, (aF z).meromorphicOrderAt_eq,
    (aF z).analyticOrderAt_eq_zero.2 F0] at e
  exact le_of_le_of_eq (le_add_of_nonneg_right (an dQ _ z).meromorphicOrderAt_nonneg) (by simpa using e)
end LocalCoefficients.GlobalHeckeLFunctions
