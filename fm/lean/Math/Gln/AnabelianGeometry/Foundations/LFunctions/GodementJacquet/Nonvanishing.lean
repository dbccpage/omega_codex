import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.TwistedFormula
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.InverseRootPolynomial
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2 ConverseTheoremTwists
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ}
theorem la_lA_eq_pow_mul_zc (T : Finset (P ka K)) (sq : Om) (A : Sat ka K Om) (i : ℤ) : EulerProductCoefficient T (lA sq k A) i = sq ^ (k * i) * zc (PowerSeries.mk (PartialLSeriesCoeff T A)) i := by
  refine (eulerProduct_coefficient_eq_pow_mul_LS T sq k A i).trans ?_
  split_ifs with h
  · lift i to ℕ using h
    rw [zc_natCast_eq_coeff]; simp; norm_cast; simp
  · rw [intCoeff_of_neg₂ _ (by omega), mul_zero]
theorem zc_coe_Lp_eq_pow_mul_Lc (s : Om) (B : Multiset Om) (i : ℤ) : zc (InverseRootPolynomial s B : PowerSeries Om) i = s ^ i * EulerPolynomialCoeff B i := by
  by_cases h : 0 ≤ i
  · lift i to ℕ using h
    rw [zc_natCast_eq_coeff, Polynomial.coeff_coe, Lp_coeff, zpow_natCast]
  · rw [intCoeff_of_neg₂ _ (by omega), Lc_neg _ (by omega), mul_zero]
theorem Lv_functionalEquation_of_eulerPolynomialCoeff {B B' : Multiset Om} {c q : Om} {a : ℤ} (h : ∀ e, EulerPolynomialCoeff B e = c * (q⁻¹ ^ (a - e) * EulerPolynomialCoeff B' (a - e))) {T : Om} (hT : T ≠ 0) : InverseLocalEulerFactorValue B T = c * T ^ a * InverseLocalEulerFactorValue B' (q * T)⁻¹ := by
  obtain ⟨p, p', e1, e2, e3⟩ := le_conv (Om := Om) (InverseRootPolynomial 1 B : PowerSeries Om) ((Polynomial.C c * InverseRootPolynomial q⁻¹ B' : Polynomial Om) : PowerSeries Om) a fun j => by
    rw [Polynomial.coe_mul, Polynomial.coe_C, zc_C_mul_eq_mul, zc_coe_Lp_eq_pow_mul_Lc, zc_coe_Lp_eq_pow_mul_Lc, ← h]; simp
  have := e3 T hT
  rw [← Polynomial.coe_inj.1 e1, ← Polynomial.coe_inj.1 e2] at this
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval_mul, Polynomial.eval_C, Lp_eval, one_mul] at this
  rw [this, mul_inv]; ring
theorem heckeKernel_tw {S T R : Finset (P ka K)} {n ch sq A} (hk : IsFiniteOrderHeckeCharacter (Om := Om) S pi n ch) {φ : Fam ka K k → Om} (h : IsEigenformOrZero sq R A φ) (hS : S ⊆ T) (hR : R ⊆ T) {g} (a : IsAdelicFamily g) :
    IsRightInvariantOffPlaces T fun y => tw ch φ (g * y) := fun y u b c d => by
  simp only [tw, ← mul_assoc]
  rw [w_mul (adelic_mul a b) (ad_of_forall_mem_Kx c), w_K hk c fun z e => d z (hS e), h.kk (adelic_mul a b) c fun z e => d z (hR e), mul_one]
namespace HeckeEigenvalueFrame
variable (E : HeckeEigenvalueFrame gen K0 om ψ pi)
include E
theorem eu1 : EulerProductLogDerivative₂ := E.kf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem zc_LS_eq_Lc_of_isL {T : Finset (P ka K)} {A : Sat ka K Om} {B} (h : A.IsPartialLFunction₄ (pl T) B 0) (i : ℤ) : zc (PowerSeries.mk (PartialLSeriesCoeff T A)) i = EulerPolynomialCoeff B i := by
  by_cases a : 0 ≤ i
  · lift i to ℕ using a
    rw [zc_natCast_eq_coeff, PowerSeries.coeff_mk, LS_eq_Lc_of_isL E.eu1 E.fr h]
  · rw [intCoeff_of_neg₂ _ (by omega), Lc_neg _ (by omega)]
theorem exists_isL_of_zc_eq_zero {T : Finset (P ka K)} {A : Sat ka K Om} (a : ℤ) (h : ∀ e, a < e → zc (PowerSeries.mk (PartialLSeriesCoeff T A)) e = 0) : ∃ B, A.IsPartialLFunction₄ (pl T) B 0 := by
  have := E.fr.2.2.2.1
  obtain ⟨h0, h1⟩ := E.eu1 ka K Om gen K0 om ψ 0 E.fr T A
  obtain ⟨p, hp⟩ : ∃ p : Polynomial Om, PowerSeries.mk (PartialLSeriesCoeff T A) = p := ⟨PowerSeries.trunc (a.toNat + 1) (PowerSeries.mk (PartialLSeriesCoeff T A)), by
    ext i
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with c
    · rfl
    · rw [← zc_natCast_eq_coeff, h _ (by omega)]⟩
  have p0 : p.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_coe, ← hp, PowerSeries.coeff_mk, h0]
  have r0 : ∀ r ∈ p.roots, r ≠ 0 := fun r hr e => by
    have := Polynomial.isRoot_of_mem_roots hr
    rw [e, Polynomial.IsRoot, p0] at this; exact one_ne_zero this
  have e1 : p = Polynomial.C (p.leadingCoeff * (p.roots.map (-·)).prod) * ((p.roots.map (·⁻¹)).map fun b => 1 - Polynomial.C b * Polynomial.X).prod := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    rw [map_mul, mul_assoc, map_multiset_prod, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]
    congr 2
    refine Multiset.map_congr rfl fun r hr => ?_
    have : Polynomial.C r * Polynomial.C r⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ (r0 r hr), map_one]
    simp only [Function.comp, map_neg]
    linear_combination (-Polynomial.X) * this
  have e2 := congrArg (Polynomial.eval 0) e1
  rw [p0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at e2
  simp only [Multiset.map_map, Function.comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow, mul_one] at e2
  rw [← e2, map_one, one_mul] at e1
  have o := ode_prod (p.roots.map (·⁻¹))
  rw [← e1, ← hp, h1] at o
  have o2 := mul_left_cancel₀ (fun z => by have := congrArg (PowerSeries.coeff 0) z; simp [h0] at this) o
  refine ⟨p.roots.map (·⁻¹), fun a => by
    obtain ⟨r, b, c⟩ := Multiset.mem_map.1 a
    exact r0 r b (inv_eq_zero.1 c), fun n hn => ?_⟩
  have := congrArg (PowerSeries.coeff n) o2
  simp only [PowerSeries.coeff_mk, if_neg (show n ≠ 0 by omega)] at this
  exact this.trans (by simp [psm])
theorem sum_len (s : ℤˣ) (x : P ka K) (Λ : ℤ → Om) (hΛ : {n : ℕ | Λ (s * n * x.deg) ≠ 0}.Finite) (W : GL (Fin k) K → Om) :
    ∑ᶠ c : GL (Fin k) K ⧸ Kx k x, Λ (dg (Pi.mulSingle x c.out : Fam ka K k)) * (if Lo.Int x.1 (c.out ^ (s : ℤ)) then W c.out else 0) =
      ∑ᶠ n : ℕ, Λ (s * n * x.deg) * ∑ᶠ (c : GL (Fin k) K ⧸ Kx k x) (_ : Lo.Len x.1 (pi x) (c.out ^ (s : ℤ)) n), W c.out := by
  let p : GL (Fin k) K ⧸ Kx k x → ℕ := fun c => epsilon (Lo.Len x.1 (pi x) (c.out ^ (s : ℤ)))
  have hp : ∀ c : GL (Fin k) K ⧸ Kx k x, Lo.Int x.1 (c.out ^ (s : ℤ)) → Lo.Len x.1 (pi x) (c.out ^ (s : ℤ)) (p c) := fun c a => epsilon_spec (E.int_len a)
  rw [fib p]
  · refine finsum_congr fun n => ?_
    rw [mul_finsum]
    refine finsum_congr fun c => ?_
    by_cases a : Lo.Len x.1 (pi x) (c.out ^ (s : ℤ)) n
    · have : p c = n := by
        exact_mod_cast mul_left_cancel₀ s.ne_zero (valuation_zpow_injective₃ (E.hp x).1 ((len_val s (hp c a.1)).symm.trans (len_val s a)))
      simp only [this, a, a.1, finsum_true, if_true, E.dg_mulSingle_of_valuation_det (len_val s a)]
    · by_cases b : p c = n
      · simp [a, mt (hp c) (b ▸ a)]
      · simp [a, b]
  · refine (hΛ.biUnion fun n _ => E.len_fin s x n).subset fun c hc => ?_
    have a : Lo.Int x.1 (c.out ^ (s : ℤ)) := by_contra fun a => hc (by simp [a])
    refine Set.mem_biUnion (x := p c) ?_ (hp c a)
    have := left_ne_zero_of_mul hc
    rwa [E.dg_mulSingle_of_valuation_det (len_val s (hp c a))] at this
theorem sq_ne {sq : Om} (h : sq ^ 2 = Nat.card ka) : sq ≠ 0 := fun e => E.q_ne (by rw [← h, e]; simp)
end HeckeEigenvalueFrame
variable {F : AdditiveCharacterFrame ka K Om}
theorem mem_JF_of_cT_ne_zero (E : IsTwistedFormulaFrame F) {G : Fam ka K k → Om} {y} (h : cT E G y ≠ 0) : ∀ V ∈ F.T, y V ∈ TwistedFormulaLocalSubgroup E k V := (by_contra fun a => h (if_neg a) : _ ∧ _).2
theorem ss0 (E : IsTwistedFormulaFrame F) {G : Fam ka K k → Om} (h : IsRightInvariantOffPlaces F.T G) (Λ : ℤ → Om) : RestrictedCosetSum F.T (Subgroup.pi Set.univ (TwistedFormulaLocalSubgroup E k)) Λ (cT E G) = Λ 0 * G 1 := by
  have v : F.v ∈ F.T := by simp [AdditiveCharacterFrame.T]
  rw [SS_pi_eq_finsum_mulSingle (fun _ => twistedFormulaLocalSubgroup_eq_Kx_of_not_mem E) (twistedFormulaLocalSubgroup_le_Kx E) Λ (ri_cT_of_ki E h) v fun y a V b _ => mem_JF_of_cT_ne_zero E a V b, finsum_eq_single _ ((1 : GL (Fin k) K) : _ ⧸ TwistedFormulaLocalSubgroup E k F.v)]
  · have a := out_one.2 (rfl : ((1 : GL (Fin k) K) : _ ⧸ TwistedFormulaLocalSubgroup E k F.v) = _)
    rw [E.dg_eq_zero_of_forall_mem_Kx (single_K (twistedFormulaLocalSubgroup_le_Kx E _ a)), (ri_cT_of_ki E h).eq (b := 1) fun V => by
      by_cases e : V = F.v
      · subst e; simpa using a
      · simp [e], cT, if_pos ⟨ad_of_forall_mem_Kx fun _ => one_mem _, fun _ _ => one_mem _⟩]
    congr 2; funext V; simp [oneOnPlaces]
  · intro c hc
    exact by_contra fun a => hc (out_one.1 (by simpa using mem_JF_of_cT_ne_zero E (right_ne_zero_of_mul a) _ v))
theorem ss1 (E : IsTwistedFormulaFrame F) {G : Fam ka K k → Om} (h : IsRightInvariantOffPlaces F.T G) (Λ : ℤ → Om) {x} (hx : x ∉ F.T) : RestrictedCosetSum (F.T ∪ {x}) (Subgroup.pi Set.univ (TwistedFormulaLocalSubgroup E k)) Λ (cT E G) =
    ∑ᶠ c : GL (Fin k) K ⧸ Kx k x, Λ (dg (Pi.mulSingle x c.out : Fam ka K k)) * G (Pi.mulSingle x c.out) := by
  rw [SS_pi_eq_finsum_mulSingle (x := x) (fun _ a => twistedFormulaLocalSubgroup_eq_Kx_of_not_mem E (Finset.notMem_union.1 a).1) (twistedFormulaLocalSubgroup_le_Kx E) Λ (ri_cT_of_ki E h) (by simp) fun y a V b c => mem_JF_of_cT_ne_zero E a V (by simpa [c] using b), twistedFormulaLocalSubgroup_eq_Kx_of_not_mem E hx]
  refine finsum_congr fun c => ?_
  have : ∀ V ∈ F.T, (Pi.mulSingle x c.out : Fam ka K k) V = 1 := fun V a => Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem a hx) _
  rw [cT, if_pos ⟨ad_single _ _, fun V a => this V a ▸ one_mem _⟩]
  congr 2; funext V; unfold oneOnPlaces; split_ifs with a
  exacts [(this V a).symm, rfl]
theorem dat_ne {R A η} {φ : Fam ka K (k + 1) → Om} (h : Dat F R A η φ) (h0 : φ ≠ 0) : η ≠ 0 ∧ ∃ g, IsAdelicFamily g ∧ φ g ≠ 0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  refine ⟨fun e => hg ?_, g, by_contra fun a => hg (h.1 g a), hg⟩
  simpa [e] using h.2.2.2 _ (g * (frameMatrixFamily F k)⁻¹) isFrameShiftElement_bF
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
