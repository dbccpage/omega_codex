import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ComplexGammaQuotient
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.ComplexGammaQuotient
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions BaseChangeAndInduction BaseChangeAndInduction.Ar
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cc_norm (π : Cusp K (Fin n)) (u : π.Unitary) {ω} (h : π.IsCC ω) (x) : ‖(ω.χ x : ℂ)‖ = 1 := by
  obtain ⟨s, s0, c0⟩ := u
  obtain ⟨⟨t, ht⟩, -⟩ := (heckeAbs K).2 ω
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have a := mul_left_injective₀ q ((h φ p _ g).symm.trans (c0 φ p 1 g))
  have r0 : t = 0 := by
    have := ht (aI 1)
    rw [a, ideleNorm_archimedeanScalar, ← Real.exp_mul, Complex.norm_exp] at this
    simpa [s0, dK_pos.ne'] using this.symm
  rw [ht, r0, Real.rpow_zero]
def D (π : Cusp K (Fin 2)) (w : CP K) (a b : ℂ) : Prop :=
  Maps (jC w) (Submodule.span ℂ (principalSeriesKFinite fun i => chC 0 (![a, b] i))) π.1
theorem re_sum (π : Cusp K (Fin 2)) (u : π.Unitary) (w : CP K) {u₁ u₂ : ℂ} (h : π.parC w = Y u₁ u₂) : (u₁ + u₂).re = 0 := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨ω, hω⟩ := π.exists_cc
  have h3 := ((I K 2 π).2 w).2.2.2 ω hω (Units.mk0 2 two_ne_zero)
  have n1 := cc_norm π u hω (adelicDet (jC w (Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℂ) two_ne_zero))))
  rw [h3, h] at n1
  simp only [Y, chC, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, add_zero, zpow_zero, one_mul, Units.val_mk0, Complex.norm_ofNat] at n1
  have n2 : ‖((2 : ℝ) : ℂ) ^ (2 * (u₁ + u₂))‖ = 1 := by exact_mod_cast n1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos two_pos] at n2
  have := congrArg Real.log n2
  rw [Real.log_rpow two_pos, Real.log_one] at this
  have l2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  rcases mul_eq_zero.1 this with e | e
  · simpa using e
  · exact absurd e l2.ne'
theorem pair_eq {α : Type} {a b c d : α} (h : ({a, b} : Multiset α) = {c, d}) : a = c ∧ b = d ∨ a = d ∧ b = c := by
  have ha : a ∈ ({c, d} : Multiset α) := h ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha h
  rcases ha with rfl | rfl
  · exact .inl ⟨rfl, Multiset.singleton_inj.1 ((Multiset.cons_inj_right _).1 h)⟩
  · have h' : a ::ₘ {b} = a ::ₘ {c} := h.trans (Multiset.cons_swap c a 0)
    exact .inr ⟨rfl, Multiset.singleton_inj.1 ((Multiset.cons_inj_right _).1 h')⟩
theorem exists_ordered_complex_parameter (π : Cusp K (Fin 2)) (w : CP K) {a b : ℂ} (h : π.parC w = Y a b) :
    (D π w a b ∧ b.re ≤ a.re) ∨ (D π w b a ∧ a.re ≤ b.re) := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨A, anti, e, m⟩ := (((I K 2 π).2 w).1 _).2 rfl
  rw [h] at e
  have e' : Y a b = {A 0, A 1} := by rw [e]; simp [Fin.univ_succ]
  have an : (A 1).2.re ≤ (A 0).2.re := anti (Fin.zero_le 1)
  rcases pair_eq e' with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    have f : (fun i => chC (A i).1 (A i).2) = fun i => chC 0 (![a, b] i) :=
      funext (Fin.forall_fin_two.2 ⟨by simp [← h0], by simp [← h1]⟩)
    rw [f] at m
    exact ⟨m, by rwa [← h0, ← h1] at an⟩
  · right
    have f : (fun i => chC (A i).1 (A i).2) = fun i => chC 0 (![b, a] i) :=
      funext (Fin.forall_fin_two.2 ⟨by simp [← h1], by simp [← h0]⟩)
    rw [f] at m
    exact ⟨m, by rwa [← h0, ← h1] at an⟩
theorem swap {π : Cusp K (Fin 2)} {w : CP K} {a b : ℂ} (hab : a.re = b.re) (h : D π w a b) : D π w b a := by
  obtain ⟨M, -, -, k⟩ := LocalHarmonicAnalysis.Lr.coreC π w
  refine (k _ Loc.isGK_span_prin).2 ?_
  have m := (k _ Loc.isGK_span_prin).1 h
  rw [BadulescuRenardClassification.span_principalSeriesKFinite] at m ⊢
  have := LocalHarmonicAnalysis.Lr.swap_complex_of_ext LocalHarmonicAnalysis.Lr.ext 2 M (fun _ => 0) ![a, b] 0 1 rfl hab m
  have f : (fun x => chC 0 (![a, b] (Equiv.swap (0 : Fin 2) 1 x))) = fun i => chC 0 (![b, a] i) :=
    funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
  rw [f] at this
  exact this
theorem maass_of [IsTotallyComplex K] {π : Cusp K (Fin 2)} {a b : ℂ} (h : ∀ w, D π w a b) : RankinSelbergTheory.MaassInf π 0 a b :=
  ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)),
    fun w => ⟨_, le_rfl, Loc.isGK_span_prin, h w⟩⟩
theorem nonempty_complexPlace₂ [IsTotallyComplex K] : Nonempty (CP K) :=
  ⟨⟨InfinitePlace.mk (Classical.choice (inferInstance : Nonempty (K →+* ℂ))), IsTotallyComplex.isComplex _⟩⟩
theorem fin_arch [IsTotallyComplex K] (π : Cusp K (Fin 2)) (u : π.Unitary) {u₁ u₂ : ℂ} (h : ∀ w, π.parC w = Y u₁ u₂) :
    (u₁ + u₂).re = 0 ∧ (RankinSelbergTheory.MaassInf π 0 u₁ u₂ ∨ RankinSelbergTheory.MaassInf π 0 u₂ u₁) := by
  obtain ⟨w0⟩ := nonempty_complexPlace₂ (K := K)
  refine ⟨re_sum π u w0 (h w0), ?_⟩
  rcases lt_trichotomy u₂.re u₁.re with l | l | l
  · exact .inl (maass_of fun w => (exists_ordered_complex_parameter π w (h w)).elim (·.1) fun e => absurd e.2 (not_le.2 l))
  · exact .inl (maass_of fun w => (exists_ordered_complex_parameter π w (h w)).elim (·.1) fun e => swap l e.1)
  · exact .inr (maass_of fun w => (exists_ordered_complex_parameter π w (h w)).elim (fun e => absurd e.2 (not_le.2 l)) (·.1))
end gen
section self
variable {k : Fld} [NumberField k]
theorem archPairParam_one (π : Cusp k (Fin n)) : Xpc π (Hecke.one k).cusp = ∑ w, π.parC w := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  unfold Xpc
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Hecke.complexParam_cusp_eq I _ w 0 0 fun z => by simp [Hecke.co, Hecke.one, chC]]
  simp only [Multiset.map_singleton, add_zero, Prod.mk.eta]
  exact (Multiset.bind_singleton _ _).trans (Multiset.map_id' _)
theorem abs_re_lt_half_of_mem_sum_parameter (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (π : Cusp k (Fin n)) (hn : 0 < n) (u : π.Unitary) : ∀ x ∈ ∑ w, π.parC w, |x.2.re| < 1 / 2 := fun x hx => by
  have I := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx
  exact (MS k n π hn u).2 w _ ((((I k n π).2 w).1 _).2 rfl) x hw
theorem eq_of {a b : ℂ → ℂ} (X : Multiset (ℤ × ℂ)) (c : ℂ) (hb : IsMeromorphicNowhereLocallyZero b) (h : ∀ s, a s * F2 X s = c * b s * F1 X s) :
    MeromorphicEq (fun s => a s / b s) fun s => c * gR X s := by
  show ∀ᶠ s in codiscrete ℂ, a s / b s = c * gR X s
  filter_upwards [hb.ne, (meromorphic_gammaQuotient_denom X).ne] with s h1 h2
  rw [gammaQuotient_eq_div, div_eq_iff h1]
  field_simp
  linear_combination h s
theorem F2_Y (a b s : ℂ) : F2 (Y a b) s = RankinSelbergTheory.iC 0 (1 - s - a) * RankinSelbergTheory.iC 0 (1 - s - b) := by simp [F2, Y]
theorem F1_Y (a b s : ℂ) : F1 (Y a b) s = RankinSelbergTheory.iC 0 (s + a) * RankinSelbergTheory.iC 0 (s + b) := by simp [F1, Y]
theorem pi_self (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) [IsTotallyComplex k] (w0 : CP k) (hw : ∀ w, w = w0) (π : Cusp k (Fin 2))
    (u : π.Unitary) {e : ℕ} {u₁ u₂ : ℂ} (hM : RankinSelbergTheory.MaassInf π e u₁ u₂) (hu : |(u₁ - u₂).re| < 1) : π.parC w0 = Y u₁ u₂ := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  have : Subsingleton (CP k) := ⟨fun a b => (hw a).trans (hw b).symm⟩
  have : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨a, b, hab⟩ := FE k 2 1 π (Hecke.one k).cusp two_pos one_pos u one_unitary
  have h := hab π (Hecke.one k).cusp u one_unitary (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨C, hC, e1⟩ := gammaFactor_eq_const_mul_gammaQuotient I G π (Hecke.one k).cusp two_pos u one_unitary h
  obtain ⟨c, hc, hs⟩ := G k 2 π (Hecke.one k).cusp _ _ _ _ _ _ _ _ a b two_pos u one_unitary hM AutomorphicTensorProduct.Ar.sgn_one h
  have h2 : ∀ s, a s * F2 (Y u₁ u₂) s = c * b s * F1 (Y u₁ u₂) s := fun s => by
    have := hs s
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at this
    rw [Fintype.prod_subsingleton _ w0, Fintype.prod_subsingleton _ w0] at this
    simpa [F2_Y, F1_Y, Fin.prod_univ_two] using this
  have e2 := eq_of (Y u₁ u₂) c (meromorphic_of_gammaFactor₂ h) h2
  rw [archPairParam_one] at e1
  have e3 : MeromorphicEq (gR (∑ w, π.parC w)) fun s => (C⁻¹ * c) * gR (Y u₁ u₂) s := by
    have := (MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => C⁻¹)) (e1.symm.trans e2))
    exact (MeromorphicEq.of_eq fun s => by field_simp).trans (this.trans (MeromorphicEq.of_eq fun s => by ring))
  have := (main (abs_re_lt_half_of_mem_sum_parameter MS π two_pos u) hu (mul_ne_zero (inv_ne_zero hC) hc) e3).1
  rwa [Fintype.sum_subsingleton _ w0] at this
end self
end AutomorphicTensorProduct.ComplexGammaQuotient
