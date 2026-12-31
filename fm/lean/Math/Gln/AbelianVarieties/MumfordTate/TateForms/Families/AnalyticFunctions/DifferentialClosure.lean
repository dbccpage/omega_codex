import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.PeriodDeterminant
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.DifferentialClosureLemmas

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
theorem a_root (h : Std Φ K l) : ∃ (k C : ℕ) (A w : Polynomial (Pol Φ K)), A.Monic ∧
    Polynomial.aeval (fun τ => Φ.b ^ k * Φ.a τ : BaseFunction Φ) A = 0 ∧
    Polynomial.aeval (fun τ => Φ.b ^ k * Φ.a τ : BaseFunction Φ) (w * A.derivative) = bd Φ ^ C := by
  classical
  obtain ⟨A, u, w, hA, huw, hroot⟩ := h.fam.etale
  have hb0 : Φ.b ≠ 0 := h.fam.toBase.b_dvd.2.1
  have hcl : ∀ p : MvPolynomial (Fin n) (IntegersAwayFrom₂ K₀ Φ.b), ∃ k, ∀ k' ≥ k,
      ConstantFunctionB Φ ^ k' * PolynomialToFunctionHom₂ Φ p ∈ Pol Φ K := by
    intro p
    choose k hk using fun μ => exists_pow_mul_mem_integers₄ (K := K) hb0 h.le (p.coeff μ).2
    refine ⟨p.support.sup k, fun k' hk' => ?_⟩
    have e : ConstantFunctionB Φ ^ k' * PolynomialToFunctionHom₂ Φ p = fun τ : Φ.T => (Φ.b : ℂ) ^ k' * MvPolynomial.aeval (Φ.y τ) p := by
      funext τ; simp [ConstantFunctionB, polynomialToFunctionHom_apply₂]
    rw [e]
    refine mul_aeval_mem_polynomialSubring p _ fun μ => ?_
    by_cases hμ : μ ∈ p.support
    · exact hk μ k' (le_trans (Finset.le_sup hμ) hk')
    · rw [MvPolynomial.notMem_support_iff.1 hμ]; simp
  choose kk hkk using hcl
  obtain ⟨k0, hk0A, hk0w⟩ : ∃ k0, (∀ i, ConstantFunctionB Φ ^ k0 * PolynomialToFunctionHom₂ Φ (A.coeff i) ∈ Pol Φ K) ∧
      ∀ i, ConstantFunctionB Φ ^ k0 * PolynomialToFunctionHom₂ Φ (w.coeff i) ∈ Pol Φ K := by
    refine ⟨(A.support.sup fun i => kk (A.coeff i)) ⊔ (w.support.sup fun i => kk (w.coeff i)),
      fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ A.support
      · exact hkk _ _ (le_trans (Finset.le_sup (f := fun i => kk (A.coeff i)) hi) le_sup_left)
      · rw [Polynomial.notMem_support_iff.1 hi, map_zero, mul_zero]; exact zero_mem _
    · by_cases hi : i ∈ w.support
      · exact hkk _ _ (le_trans (Finset.le_sup (f := fun i => kk (w.coeff i)) hi) le_sup_right)
      · rw [Polynomial.notMem_support_iff.1 hi, map_zero, mul_zero]; exact zero_mem _
  obtain ⟨β, hβdef⟩ : ∃ β, β = ConstantFunctionB Φ ^ k0 := ⟨_, rfl⟩
  have hβ : β ∈ Pol Φ K := by rw [hβdef]; exact pow_mem constantFunctionB_mem_polynomialSubring _
  obtain ⟨AF, hAFdef⟩ : ∃ AF, AF = A.map (PolynomialToFunctionHom₂ Φ) := ⟨_, rfl⟩
  obtain ⟨WF, hWFdef⟩ : ∃ WF, WF = w.map (PolynomialToFunctionHom₂ Φ) := ⟨_, rfl⟩
  have hAF : AF.Monic := hAFdef ▸ hA.map _
  have hroot' : AF.eval (BaseFunctionA Φ) = 0 := by
    funext τ; rw [hAFdef, eval_map_polynomialFunction_apply]; exact hroot τ τ.2
  have hid : WF.eval (BaseFunctionA Φ) * AF.derivative.eval (BaseFunctionA Φ) = PolynomialToFunctionHom₂ Φ Φ.d := by
    have := congrArg (fun p => (p.map (PolynomialToFunctionHom₂ Φ)).eval (BaseFunctionA Φ)) huw
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.derivative_map] at this
    rw [← hAFdef, ← hWFdef, hroot', mul_zero, zero_add] at this
    exact this
  have hS : ∀ i, (Polynomial.scaleRoots AF β).coeff i ∈ Pol Φ K := by
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy i AF.natDegree with hi | hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, AF.natDegree - i = j + 1 := ⟨AF.natDegree - i - 1, by omega⟩
      have e : AF.coeff i * β ^ (AF.natDegree - i) = (ConstantFunctionB Φ ^ k0 * PolynomialToFunctionHom₂ Φ (A.coeff i)) * β ^ j := by
        rw [hj, pow_succ', hAFdef, Polynomial.coeff_map, hβdef]; ring
      rw [e]; exact mul_mem (hk0A i) (pow_mem hβ j)
    · subst hi
      rw [Nat.sub_self, pow_zero, mul_one, hAF.coeff_natDegree]; exact one_mem _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]; exact zero_mem _
  obtain ⟨E, hE⟩ : ∃ E, E = k0 * (1 + WF.natDegree + (AF.natDegree - 1)) := ⟨_, rfl⟩
  have hW : ∀ i, (Polynomial.C (DenominatorPowerFactor Φ ^ E * ConstantFunctionB Φ ^ cc Φ * β) * Polynomial.scaleRoots WF β).coeff i ∈ Pol Φ K := by
    intro i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_scaleRoots]
    have e : DenominatorPowerFactor Φ ^ E * ConstantFunctionB Φ ^ cc Φ * β * (WF.coeff i * β ^ (WF.natDegree - i)) =
        DenominatorPowerFactor Φ ^ E * ConstantFunctionB Φ ^ cc Φ * (ConstantFunctionB Φ ^ k0 * PolynomialToFunctionHom₂ Φ (w.coeff i)) * β ^ (WF.natDegree - i) := by
      rw [hWFdef, Polynomial.coeff_map, ← hβdef]; ring
    rw [e]
    exact mul_mem (mul_mem (mul_mem (pow_mem (denominatorPowerFactor_mem_polynomialSubring h) _) (pow_mem constantFunctionB_mem_polynomialSubring _)) (hk0w i)) (pow_mem hβ _)
  have hx : (fun τ => Φ.b ^ k0 * Φ.a τ : BaseFunction Φ) = β * BaseFunctionA Φ := by
    funext τ; simp [hβdef, ConstantFunctionB, BaseFunctionA]
  refine ⟨k0, E + 1, (Polynomial.scaleRoots AF β).toSubring (Pol Φ K) (coeffs_subset_subring_of_coeff_mem₂ _ _ hS),
    (Polynomial.C (DenominatorPowerFactor Φ ^ E * ConstantFunctionB Φ ^ cc Φ * β) * Polynomial.scaleRoots WF β).toSubring (Pol Φ K)
      (coeffs_subset_subring_of_coeff_mem₂ _ _ hW), ?_, ?_, ?_⟩
  · apply Polynomial.monic_of_injective (f := (Pol Φ K).subtype) Subtype.val_injective
    rw [Polynomial.map_toSubring]; exact (Polynomial.monic_scaleRoots_iff β).2 hAF
  · rw [hx, aeval_eq_eval_map_subtype, Polynomial.map_toSubring, Polynomial.scaleRoots_eval_mul, hroot', mul_zero]
  · rw [hx, map_mul, aeval_eq_eval_map_subtype, aeval_eq_eval_map_subtype, ← Polynomial.derivative_map, Polynomial.map_toSubring,
      Polynomial.map_toSubring, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.scaleRoots_eval_mul,
      eval_derivative_scaleRoots_mul]
    have hq := denominatorPowerFactor_eq_pow_mul (Φ := Φ)
    obtain ⟨c1, hc1⟩ : ∃ c1, cc Φ = c1 + 1 := ⟨cc Φ - 1, by have := (cc_spec h).1; omega⟩
    rw [hc1, Nat.add_sub_cancel] at hq
    rw [denominator_eq_mul_denominatorPowerFactor h, hq, hc1, hE, hβdef]
    linear_combination ((ConstantFunctionB Φ ^ c1 * PolynomialToFunctionHom₂ Φ Φ.d) ^ (k0 * (1 + WF.natDegree + (AF.natDegree - 1))) *
      ConstantFunctionB Φ ^ (c1 + 1) * ConstantFunctionB Φ ^ k0 * (ConstantFunctionB Φ ^ k0) ^ WF.natDegree *
      (ConstantFunctionB Φ ^ k0) ^ (AF.natDegree - 1)) * hid

theorem reg_clear (h : Std Φ K l) (k : ℕ) {f} (hf : f ∈ RegK Φ K) : ∃ (s : ℕ) (Q : Polynomial (Pol Φ K)),
    bd Φ ^ s * f = Polynomial.aeval (fun τ => Φ.b ^ k * Φ.a τ : BaseFunction Φ) Q := by
  have hbd := denominator_mem_polynomialSubring h
  have hq := denominatorPowerFactor_mem_polynomialSubring h
  induction hf using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx | hx | hx
    · exact ⟨0, Polynomial.C ⟨x, hx⟩, by rw [aeval_C_polynomialSubring, pow_zero, one_mul]⟩
    · subst hx
      refine ⟨k, Polynomial.C ⟨_, pow_mem hq k⟩ * Polynomial.X, ?_⟩
      rw [map_mul, aeval_C_polynomialSubring, Polynomial.aeval_X, denominator_eq_mul_denominatorPowerFactor h]
      funext τ; simp only [Pi.mul_apply, Pi.pow_apply, ConstantFunctionB]; ring
    · subst hx
      refine ⟨1, 1, ?_⟩; rw [map_one, pow_one, mul_comm]; exact denominator_inv_mul_cancel h.fam
    · subst hx
      refine ⟨1, Polynomial.C ⟨_, hq⟩, ?_⟩
      rw [aeval_C_polynomialSubring, pow_one, denominator_eq_mul_denominatorPowerFactor h, mul_comm (ConstantFunctionB Φ), mul_assoc, mul_comm (ConstantFunctionB Φ),
        inv_mul_constantFunctionB h.fam, mul_one]
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨s, Q, hQ⟩ := ihx
    obtain ⟨s', Q', hQ'⟩ := ihy
    refine ⟨s + s', Polynomial.C ⟨_, pow_mem hbd s'⟩ * Q + Polynomial.C ⟨_, pow_mem hbd s⟩ * Q', ?_⟩
    rw [map_add, map_mul, map_mul, aeval_C_polynomialSubring, aeval_C_polynomialSubring, ← hQ, ← hQ', pow_add]; ring
  | neg x _ ihx =>
    obtain ⟨s, Q, hQ⟩ := ihx
    exact ⟨s, -Q, by rw [map_neg, ← hQ, mul_neg]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨s, Q, hQ⟩ := ihx
    obtain ⟨s', Q', hQ'⟩ := ihy
    exact ⟨s + s', Q * Q', by rw [map_mul, ← hQ, ← hQ', pow_add]; ring⟩

theorem coordDeriv_generator_mem_regular (h : Std Φ K l) (ν : Fin n) : dy Φ (Finsupp.single ν 1) (fun τ : Φ.T => Φ.a τ) ∈ RegK Φ K := by
  obtain ⟨k, C, A, w, -, h0, h1⟩ := a_root h
  have hb : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast h.fam.toBase.b_dvd.2.1
  have hbi : (fun _ : Φ.T => (Φ.b : ℂ)⁻¹) ∈ RegK Φ K := generator_mem_regularSubring (by simp)
  have haR : (fun τ : Φ.T => Φ.a τ) ∈ RegK Φ K := generator_mem_regularSubring (by simp)
  have hdi : (bd Φ)⁻¹ ∈ RegK Φ K := generator_mem_regularSubring (by simp)
  obtain ⟨x, hxdef⟩ : ∃ x, x = (fun τ => Φ.b ^ k * Φ.a τ : BaseFunction Φ) := ⟨_, rfl⟩
  rw [← hxdef] at h0 h1
  have hxe : x = cst Φ ((Φ.b : ℂ) ^ k) * (fun τ : Φ.T => Φ.a τ) := by rw [hxdef]; rfl
  have hcR : cst Φ ((Φ.b : ℂ) ^ k) ∈ RegK Φ K := pol_le (const_mem_polynomialSubring (pow_mem (natCast_mem _ _) k))
  have hxR : x ∈ RegK Φ K := by rw [hxe]; exact mul_mem hcR haR
  have hxA := regularSubring_le_analyticSubring h.fam hxR
  have hP : ∀ i, (A.map (Pol Φ K).subtype).coeff i ∈ Pol Φ K := fun i => by
    rw [Polynomial.coeff_map]; exact (A.coeff i).2
  have e0 : (A.map (Pol Φ K).subtype).eval x = 0 := by rw [← aeval_eq_eval_map_subtype]; exact h0
  have e1 := coordDeriv_single_polynomial_eval h.fam ν (A.map (Pol Φ K).subtype) (fun i => regularSubring_le_analyticSubring h.fam (pol_le (hP i))) hxA
  rw [e0, coordDeriv_zero_fun h.fam] at e1
  have e2 : bd Φ ^ C = (w.map (Pol Φ K).subtype).eval x * (A.map (Pol Φ K).subtype).derivative.eval x := by
    rw [← h1, map_mul, aeval_eq_eval_map_subtype, aeval_eq_eval_map_subtype, Polynomial.derivative_map]
  have hinvC : (bd Φ)⁻¹ ^ C * bd Φ ^ C = 1 := by rw [← mul_pow, denominator_inv_mul_cancel h.fam, one_pow]
  have e3 : dy Φ (Finsupp.single ν 1) x = -((bd Φ)⁻¹ ^ C * (w.map (Pol Φ K).subtype).eval x *
      ∑ i ∈ Finset.range ((A.map (Pol Φ K).subtype).natDegree + 1 + 1),
        dy Φ (Finsupp.single ν 1) ((A.map (Pol Φ K).subtype).coeff i) * x ^ i) := by
    linear_combination (-((bd Φ)⁻¹ ^ C * (w.map (Pol Φ K).subtype).eval x)) * e1 +
      ((bd Φ)⁻¹ ^ C * dy Φ (Finsupp.single ν 1) x) * e2 - dy Φ (Finsupp.single ν 1) x * hinvC
  have hDx : dy Φ (Finsupp.single ν 1) x ∈ RegK Φ K := by
    rw [e3]
    refine neg_mem (mul_mem (mul_mem (pow_mem hdi C) (eval_mem_subring_of_coeff_mem₄ _ (fun i => ?_) hxR))
      (Subring.sum_mem _ fun i _ => mul_mem (coordDeriv_polynomial_mem_regular h ν (hP i)) (pow_mem hxR i)))
    rw [Polynomial.coeff_map]; exact pol_le (w.coeff i).2
  have e4 : dy Φ (Finsupp.single ν 1) x = cst Φ ((Φ.b : ℂ) ^ k) * dy Φ (Finsupp.single ν 1) (fun τ : Φ.T => Φ.a τ) := by
    rw [hxe, coordDeriv_const_mul h.fam]
  have e5 : dy Φ (Finsupp.single ν 1) (fun τ : Φ.T => Φ.a τ) =
      (fun _ : Φ.T => (Φ.b : ℂ)⁻¹) ^ k * dy Φ (Finsupp.single ν 1) x := by
    rw [e4, ← mul_assoc]
    have : (fun _ : Φ.T => (Φ.b : ℂ)⁻¹) ^ k * cst Φ ((Φ.b : ℂ) ^ k) = 1 := by
      funext τ; simp [cst, hb]
    rw [this, one_mul]
  rw [e5]; exact mul_mem (pow_mem hbi k) hDx
theorem coordDeriv_denominator_inv_mem_regular (h : Std Φ K l) (ν : Fin n) : dy Φ (Finsupp.single ν 1) (bd Φ)⁻¹ ∈ RegK Φ K := by
  have hdi : (bd Φ)⁻¹ ∈ RegK Φ K := generator_mem_regularSubring (by simp)
  have hbdR : bd Φ ∈ RegK Φ K := pol_le (denominator_mem_polynomialSubring h)
  have hinv := denominator_inv_mul_cancel h.fam
  have e0 : bd Φ * (bd Φ)⁻¹ = 1 := by rw [mul_comm]; exact hinv
  have e := coordDeriv_single_mul h.fam ν (regularSubring_le_analyticSubring h.fam hbdR) (regularSubring_le_analyticSubring h.fam hdi)
  rw [e0, coordDeriv_single_one h.fam] at e
  have e' : dy Φ (Finsupp.single ν 1) (bd Φ)⁻¹ =
      -((bd Φ)⁻¹ * (bd Φ)⁻¹ * dy Φ (Finsupp.single ν 1) (bd Φ)) := by
    linear_combination (-(bd Φ)⁻¹) * e - dy Φ (Finsupp.single ν 1) (bd Φ)⁻¹ * hinv
  rw [e']
  exact neg_mem (mul_mem (mul_mem hdi hdi) (coordDeriv_polynomial_mem_regular h ν (denominator_mem_polynomialSubring h)))
theorem coordDeriv_single_mem_regular (h : Std Φ K l) (ν : Fin n) {f} (hf : f ∈ RegK Φ K) :
    dy Φ (Finsupp.single ν 1) f ∈ RegK Φ K := by
  refine coordDeriv_mem_of_mem_closure h.fam ν (s := (↑(Pol Φ K) : Set (BaseFunction Φ)) ∪
    {fun τ : Φ.T => Φ.a τ, (bd Φ)⁻¹, fun _ : Φ.T => (Φ.b : ℂ)⁻¹}) le_rfl (regularSubring_le_analyticSubring h.fam) ?_ hf
  rintro x (hx | rfl | rfl | rfl)
  · exact coordDeriv_polynomial_mem_regular h ν hx
  · exact coordDeriv_generator_mem_regular h ν
  · exact coordDeriv_denominator_inv_mem_regular h ν
  · rw [coordDeriv_single_const h.fam]; exact zero_mem _
theorem coordDeriv_mem_regular (h : Std Φ K l) (β) {f} (hf : f ∈ RegK Φ K) : dy Φ β f ∈ RegK Φ K := by
  rw [coordDeriv_eq_foldr_single h.fam β (regularSubring_le_analyticSubring h.fam hf)]
  generalize β.toMultiset.toList = L
  induction L with
  | nil => exact hf
  | cons ν L ih => exact coordDeriv_single_mem_regular h ν ih
theorem reg_sys (h : Std Φ K l) {J : Type} [Finite J] (c : J → BaseFunction Φ) (hc : ∀ j, c j ∈ RegK Φ K) :
    ∃ (m : ℕ) (w : J ⊕ Fin m → BaseFunction Φ) (P : Fin n → J ⊕ Fin m → MvPolynomial (J ⊕ Fin m) ℤ), (∀ j, w (.inl j) = c j) ∧
      (∀ a, w a ∈ RegK Φ K) ∧ ∀ ν a, dy Φ (Finsupp.single ν 1) (w a) = MvPolynomial.aeval w (P ν a) := by
  classical
  have := Fintype.ofFinite J
  let Gs : Set (BaseFunction Φ) := {f | ∃ c ∈ IntegersAwayFrom₂ K 1, f = fun _ => c} ∪ Set.range (yy Φ) ∪
    {fun τ : Φ.T => Φ.a τ, (bd Φ)⁻¹, fun _ : Φ.T => (Φ.b : ℂ)⁻¹}
  have hGs : ∀ x ∈ Gs, x ∈ RegK Φ K := by
    rintro x ((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx)
    · exact pol_le (const_mem_polynomialSubring hc)
    · exact pol_le (coordinate_mem_polynomialFunctions i)
    · exact generator_mem_regularSubring hx
  have hle : RegK Φ K ≤ Subring.closure Gs := by
    show Subring.closure _ ≤ _
    refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
    · exact fun x hx => Subring.closure_mono Set.subset_union_left hx
    · exact fun x hx => Subring.subset_closure (Or.inr hx)
  have hfin : ∀ x, x ∈ RegK Φ K → ∃ F : Finset (BaseFunction Φ), (↑F : Set (BaseFunction Φ)) ⊆ Gs ∧
      x ∈ Subring.closure (↑F : Set (BaseFunction Φ)) := fun x hx => exists_finset_mem_subring_closure (hle hx)
  choose! F hFs hFx using hfin
  let G0 : Finset (BaseFunction Φ) := Finset.univ.image (yy Φ) ∪ {fun τ : Φ.T => Φ.a τ, (bd Φ)⁻¹, fun _ : Φ.T => (Φ.b : ℂ)⁻¹}
  let G : Finset (BaseFunction Φ) := G0 ∪ (Finset.univ : Finset (Fin n × J)).biUnion (fun p => F (dy Φ (Finsupp.single p.1 1) (c p.2))) ∪
    (Finset.univ ×ˢ G0).biUnion (fun p => F (dy Φ (Finsupp.single p.1 1) p.2))
  have hG0s : ∀ x ∈ G0, x ∈ Gs := by
    intro x hx
    simp only [G0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with ⟨i, rfl⟩ | hx
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · right; simpa using hx
  have hGs' : ∀ x ∈ G, x ∈ Gs := by
    intro x hx
    simp only [G, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with (hx | ⟨p, -, hx⟩) | ⟨p, hp, hx⟩
    · exact hG0s x hx
    · exact hFs _ (coordDeriv_mem_regular h _ (hc p.2)) (Finset.mem_coe.2 hx)
    · exact hFs _ (coordDeriv_mem_regular h _ (hGs _ (hG0s _ (Finset.mem_product.1 hp).2))) (Finset.mem_coe.2 hx)
  let e := G.equivFin
  let w : J ⊕ Fin G.card → BaseFunction Φ := Sum.elim c (fun i => (e.symm i).1)
  have hwG : ∀ x ∈ G, x ∈ Set.range w := fun x hx => ⟨.inr (e ⟨x, hx⟩), by simp [w]⟩
  have hwR : ∀ a, w a ∈ RegK Φ K := by
    rintro (j | i)
    · exact hc j
    · exact hGs _ (hGs' _ (e.symm i).2)
  have hcl : Subring.closure (Set.range w) ≤
      (MvPolynomial.aeval w : MvPolynomial (J ⊕ Fin G.card) ℤ →ₐ[ℤ] BaseFunction Φ).toRingHom.range := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨MvPolynomial.X a, by simp⟩
  have key : ∀ ν a, ∃ P : MvPolynomial (J ⊕ Fin G.card) ℤ,
      dy Φ (Finsupp.single ν 1) (w a) = MvPolynomial.aeval w P := by
    intro ν a
    suffices hs : dy Φ (Finsupp.single ν 1) (w a) ∈ Subring.closure (Set.range w) by
      obtain ⟨P, hP⟩ := hcl hs
      exact ⟨P, hP.symm⟩
    rcases a with j | i
    · have hR := coordDeriv_mem_regular h (Finsupp.single ν 1) (hc j)
      refine Subring.closure_mono (fun y hy => hwG y ?_) (hFx _ hR)
      simp only [G, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inr ⟨(ν, j), Finset.mem_univ _, hy⟩)
    · have hx : (e.symm i).1 ∈ Gs := hGs' _ (e.symm i).2
      show dy Φ _ (e.symm i).1 ∈ _
      have hx2 : (e.symm i).1 ∈ G0 ∨ ∃ c0 : ℂ, (e.symm i).1 = fun _ => c0 := by
        rcases hx with (⟨c0, -, hx⟩ | ⟨i', hx⟩) | hx
        · exact Or.inr ⟨c0, hx⟩
        · left
          simp only [G0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact Or.inl ⟨i', hx⟩
        · left
          simp only [G0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          right; simpa using hx
      rcases hx2 with hx2 | ⟨c0, hx2⟩
      · have hR := coordDeriv_mem_regular h (Finsupp.single ν 1) (hGs _ (hG0s _ hx2))
        refine Subring.closure_mono (fun y hy => hwG y ?_) (hFx _ hR)
        simp only [G, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr ⟨(ν, (e.symm i).1), Finset.mem_product.2 ⟨Finset.mem_univ _, hx2⟩, hy⟩
      · rw [hx2, coordDeriv_single_const h.fam]; exact zero_mem _
  choose P hP using key
  exact ⟨G.card, w, P, fun j => rfl, hwR, hP⟩

end MumfordTateTateForms.LG
