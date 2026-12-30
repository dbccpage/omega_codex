import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteFourierExpansion
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.AdditiveCharacterInduction
open UnitaryTraceFormula.Fl

def eQ : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp (Rat.castHom ℝ).toAddMonoidHom) (by
    intro x hx
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    change ((((n • (1 : ℚ) : ℚ)) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp⟩)

theorem eQ_inj {x : AddCircle (1 : ℚ)} (h : eQ x = 0) : x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    have h' : ((r : ℝ) : AddCircle (1 : ℝ)) = 0 := h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h'
    have e : r = n := by
      have : ((r : ℝ)) = ((n : ℚ) : ℝ) := by
        rw [← hn]; simp
      exact_mod_cast this
    rw [QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp [e]⟩

def psiOf {G : Type} [AddCommGroup G] (χ : G →+ AddCircle (1 : ℚ)) : AddChar G ℂ where
  toFun x := (AddCircle.toCircle (eQ (χ x)) : ℂ)
  map_zero_eq_one' := by simp [AddCircle.toCircle_zero]
  map_add_eq_mul' x y := by simp [AddCircle.toCircle_add]

theorem psiOf_apply {G : Type} [AddCommGroup G] (χ : G →+ AddCircle (1 : ℚ)) (x : G) :
    psiOf χ x = (AddCircle.toCircle (eQ (χ x)) : ℂ) := rfl

theorem psiOf_ne {G : Type} [AddCommGroup G] (χ : G →+ AddCircle (1 : ℚ)) {x : G} (h : χ x ≠ 0) : psiOf χ x ≠ 1 := by
  intro e
  rw [psiOf_apply] at e
  have e1 : AddCircle.toCircle (eQ (χ x)) = AddCircle.toCircle (0 : AddCircle (1 : ℝ)) := by
    rw [AddCircle.toCircle_zero]; exact Circle.ext (by simpa using e)
  exact h (eQ_inj (AddCircle.injective_toCircle one_ne_zero e1))

end UnitaryTraceFormula.AdditiveCharacterInduction

namespace UnitaryTraceFormula.Fl

theorem exists_character_conductor_integers : ExistsUnitConductorCharacter := by
  intro F _ q ϖ hF
  haveI := hF.ultra
  let S : AddSubgroup F := (oF F).toAddSubgroup
  have hm : (QuotientAddGroup.mk ϖ⁻¹ : F ⧸ S) ≠ 0 := by
    intro e
    rw [QuotientAddGroup.eq_zero_iff] at e
    have h1 : ‖ϖ⁻¹‖ ≤ 1 := LatticeVolumeRatio.mem_integerRing_iff_norm_le_one₂.1 e
    rw [norm_inv] at h1
    have := (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt
    linarith
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hm
  let χ' : F →+ AddCircle (1 : ℚ) := (χ : (F ⧸ S) →+ AddCircle (1 : ℚ)).comp (QuotientAddGroup.mk' S)
  refine ⟨UnitaryTraceFormula.AdditiveCharacterInduction.psiOf χ', fun x hx => ?_, ϖ⁻¹, by rw [norm_inv], UnitaryTraceFormula.AdditiveCharacterInduction.psiOf_ne χ' hχ⟩
  have h0 : (QuotientAddGroup.mk x : F ⧸ S) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact LatticeVolumeRatio.mem_integerRing_iff_norm_le_one₂.2 hx
  have h1 : χ' x = 0 := by
    change χ (QuotientAddGroup.mk x) = 0
    rw [h0]; exact map_zero _
  rw [UnitaryTraceFormula.AdditiveCharacterInduction.psiOf_apply, h1]
  simp [AddCircle.toCircle_zero, map_zero]

theorem jr0 : JRn 0 Set.univ := by
  intro F _ q ϖ a b A _ _ X lam hD hf c _
  obtain ⟨hF, hq, hfd, -⟩ := hD
  haveI : Subsingleton A := Module.finrank_zero_iff.1 hf
  haveI : Subsingleton (QuadraticBaseChange₂ a b A) := ⟨fun x y => QuadraticAlgebra.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have e : ∀ z : A, lam z = 0 := fun z => by rw [Subsingleton.elim z 0, map_zero]
  have h1 : LinearLatticeCount q lam X c = 1 := by
    unfold LinearLatticeCount
    have : {Λ : Submodule (oF F) A | MonogenicOrder X ≤ Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ ∀ y ∈ Λ, ‖lam ((c : A) * y)‖ ≤ 1} = {⊤} := by
      ext Λ
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro _; exact Subsingleton.elim _ _
      · rintro rfl
        exact ⟨le_top, fun _ _ => trivial, fun y _ => by simp [e]⟩
    rw [this, finsum_mem_singleton]
    simp [len]
  have h2 : UnitaryLatticeCount (a := a) (b := b) lam X c = 1 := by
    unfold UnitaryLatticeCount
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨⊤, ?_, trivial, ?_⟩⟩⟩
    · exact fun _ _ => ⟨trivial, trivial⟩
    · intro y
      simp [IsIntegralQuadraticElement, baseChangeFunctional, e]
  rw [h1, h2]; rfl

theorem jacquetRallis_reduced_of {n : ℕ} {S : Set ℝ} (h : JRn n S) : JRr n S := by
  intro F _ q ϖ a b A _ _ X lam hD hf hr c hc
  exact h F q ϖ a b A X lam hD hf c hc

theorem jacquetRallisAssembly_holds : JacquetRallisAssembly := by
  intro h1 h2 h3 n
  induction n with
  | zero => exact jr0
  | succ n ih =>
    have hge := h1 n ih
    have hlt := h3 (n + 1) (jacquetRallis_reduced_of (fun F _ q ϖ a b A _ _ X lam hD hf c hc =>
      hge F q ϖ a b A X lam hD hf c (by rw [Set.mem_singleton_iff.1 hc]; exact Set.mem_Ici.2 le_rfl)))
    refine h2 (n + 1) ?_
    intro F _ q ϖ a b A _ _ X lam hD hf hr c _
    rcases lt_or_ge ‖lam c‖ 1 with hc | hc
    · exact hlt F q ϖ a b A X lam hD hf hr c hc
    · exact hge F q ϖ a b A X lam hD hf c hc

end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.OrbitalIntegralFormula
open UnitaryTraceFormula.Fl

lemma int_le {K R : Type*} [NormedField K] [IsUltrametricDist K] [CommRing R] [Algebra R K]
    (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) {x : K} (hx : IsIntegral R x) : ‖x‖ ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨P, hm, hP⟩ := hx
  set n := P.natDegree with hn
  have e : x ^ n = -∑ i ∈ Finset.range n, algebraMap R K (P.coeff i) * x ^ i := by
    have h1 := hm.as_sum
    rw [h1] at hP
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C] at hP
    exact eq_neg_of_add_eq_zero_left hP
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0] at e; simp at e
  have h1 : ‖x ^ n‖ ≤ ‖x‖ ^ (n - 1) := by
    rw [e, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have h2 : ‖x‖ ^ i ≤ ‖x‖ ^ (n - 1) := pow_le_pow_right₀ h.le (by have := Finset.mem_range.1 hi; omega)
    have h3 := hR (P.coeff i)
    nlinarith [norm_nonneg (algebraMap R K (P.coeff i)), pow_nonneg (norm_nonneg x) i]
  rw [norm_pow] at h1
  have h2 : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ h (by omega)
  linarith

section
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

lemma norm_le_one_of_mem_integers {x : F} (hx : x ∈ oF F) : ‖x‖ ≤ 1 := by
  induction hx using Subring.closure_induction with
  | mem x h => exact h
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  | neg x _ hx => simpa using hx
  | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

lemma mem_integers_of_norm_le_one₆ {x : F} (hx : ‖x‖ ≤ 1) : x ∈ oF F := Subring.subset_closure hx

variable [CompleteSpace F] {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] [CharZero F]

lemma spec_pow (x : A) : spectralNorm F A x ^ Module.finrank F A = ‖Algebra.norm F x‖ := by
  have h := Algebra.norm_eq_prod_embeddings F (AlgebraicClosure F) x
  have h2 := congrArg (spectralMulAlgNorm F (AlgebraicClosure F)) h
  rw [spectralMulAlgNorm_def, spectralNorm_extends, map_prod] at h2
  rw [h2]
  have h3 : ∀ σ : A →ₐ[F] AlgebraicClosure F, spectralMulAlgNorm F (AlgebraicClosure F) (σ x) = spectralNorm F A x := by
    intro σ
    simp only [spectralMulAlgNorm_def, spectralNorm]
    rw [minpoly.algHom_eq σ σ.injective]
  simp only [h3, Finset.prod_const, Finset.card_univ]
  rw [AlgHom.card]

lemma int_spec {x : A} (hx : IsIntegral (oF F) x) : spectralNorm F A x ≤ 1 := by
  letI := spectralNorm.normedField F A
  haveI : IsUltrametricDist A := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  refine int_le (R := oF F) (K := A) (fun r => ?_) hx
  have : ‖algebraMap (oF F) A r‖ = ‖(r : F)‖ := spectralNorm_extends (r : F)
  rw [this]; exact norm_le_one_of_mem_integers r.2

lemma spec_int {x : A} (hx : spectralNorm F A x ≤ 1) : IsIntegral (oF F) x := by
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hm := minpoly.monic hi
  have hc : ∀ n, ‖(minpoly F x).coeff n‖ ≤ 1 := by
    intro n
    rcases lt_trichotomy n (minpoly F x).natDegree with h | h | h
    · have h1 : spectralValueTerms (minpoly F x) n ≤ spectralValue (minpoly F x) :=
        le_ciSup (spectralValueTerms_bddAbove _) n
      rw [spectralValueTerms_of_lt_natDegree _ h] at h1
      have h2 : ‖(minpoly F x).coeff n‖ ^ (1 / ((minpoly F x).natDegree - n : ℝ)) ≤ 1 := h1.trans hx
      by_contra h3
      push Not at h3
      have h4 : (0 : ℝ) < 1 / ((minpoly F x).natDegree - n : ℝ) := by
        have : (n : ℝ) < (minpoly F x).natDegree := by exact_mod_cast h
        exact one_div_pos.2 (by linarith)
      linarith [Real.one_lt_rpow h3 h4]
    · rw [h, hm.coeff_natDegree]; simp
    · rw [coeff_eq_zero_of_natDegree_lt h]; simp
  have hl : minpoly F x ∈ lifts (algebraMap (oF F) F) := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, mem_integers_of_norm_le_one₆ (hc n)⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨Q, hQm, ?_⟩
  have := minpoly.aeval F x
  rw [← hQ, aeval_map_algebraMap] at this
  exact this

variable {ϖ : F}

lemma F_disc (hne : ϖ ≠ 0) (hlt : ‖ϖ‖ < 1) (hd : ∀ x : F, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖) {y : F} (hy : y ≠ 0) :
    ∃ m : ℤ, ‖y‖ = ‖ϖ‖ ^ m := by
  have h0 : 0 < ‖ϖ‖ := norm_pos_iff.2 hne
  have hq : 1 < ‖ϖ‖⁻¹ := (one_lt_inv₀ h0).2 hlt
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 hy) hq
  refine ⟨-(m + 1), ?_⟩
  have e : ‖ϖ‖ ^ (-(m + 1)) = ‖ϖ‖⁻¹ ^ (m + 1) := by rw [zpow_neg, inv_zpow]
  rw [e]
  by_contra hne2
  have hlt2 : ‖y‖ < ‖ϖ‖⁻¹ ^ (m + 1) := lt_of_le_of_ne hm2 hne2
  have hz := hd (y * ϖ ^ (m + 1)) (by
    rw [norm_mul, norm_zpow]
    have : ‖ϖ‖ ^ (m + 1) = (‖ϖ‖⁻¹ ^ (m + 1))⁻¹ := by rw [inv_zpow, inv_inv]
    rw [this, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact hlt2)
  rw [norm_mul, norm_zpow] at hz
  have e2 : ‖ϖ‖ ^ (m + 1) = ‖ϖ‖ * ‖ϖ‖ ^ m := by rw [zpow_add_one₀ h0.ne']; ring
  have e3 : ‖ϖ‖⁻¹ ^ m * ‖ϖ‖ ^ m = 1 := by
    rw [inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ h0.ne')]
  rw [e2] at hz
  have h5 : ‖y‖ * ‖ϖ‖ ^ m ≤ 1 := by
    refine le_of_mul_le_mul_left (a := ‖ϖ‖) ?_ h0
    have : ‖ϖ‖ * (‖y‖ * ‖ϖ‖ ^ m) = ‖y‖ * (‖ϖ‖ * ‖ϖ‖ ^ m) := by ring
    rw [this, mul_one]; exact hz
  have h6 : 1 < ‖y‖ * ‖ϖ‖ ^ m := by
    rw [← e3]; exact mul_lt_mul_of_pos_right hm1 (zpow_pos h0 _)
  linarith

structure IsNormUniformizer (ϖ : F) : Prop where
  ne : ϖ ≠ 0
  lt : ‖ϖ‖ < 1
  disc : ∀ x : F, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖

lemma norm_algebraNorm_eq_zpow_normValuation₂ (h : IsNormUniformizer ϖ) (t : Aˣ) : ‖Algebra.norm F (t : A)‖ = ‖ϖ‖ ^ (algebraNormValuation ϖ t) := by
  have hne : Algebra.norm F (t : A) ≠ 0 := (t.isUnit.map (Algebra.norm F)).ne_zero
  obtain ⟨m, hm⟩ := F_disc h.ne h.lt h.disc hne
  exact Classical.epsilon_spec (p := fun m : ℤ => ‖Algebra.norm F (t : A)‖ = ‖ϖ‖ ^ m) ⟨m, hm⟩

lemma zpow_injective_of_isNormUniformizer (h : IsNormUniformizer ϖ) {a b : ℤ} (e : ‖ϖ‖ ^ a = ‖ϖ‖ ^ b) : a = b :=
  zpow_right_injective₀ (norm_pos_iff.2 h.ne) h.lt.ne e

lemma normValuation_eq_of_isNormUniformizer (h : IsNormUniformizer ϖ) (t : Aˣ) (m : ℤ) (e : ‖Algebra.norm F (t : A)‖ = ‖ϖ‖ ^ m) : algebraNormValuation ϖ t = m :=
  zpow_injective_of_isNormUniformizer h ((norm_algebraNorm_eq_zpow_normValuation₂ h t).symm.trans e)

lemma normValuation_mul₂ (h : IsNormUniformizer ϖ) (t u : Aˣ) : algebraNormValuation ϖ (t * u) = algebraNormValuation ϖ t + algebraNormValuation ϖ u :=
  normValuation_eq_of_isNormUniformizer h _ _ (by rw [Units.val_mul, map_mul, norm_mul, norm_algebraNorm_eq_zpow_normValuation₂ h, norm_algebraNorm_eq_zpow_normValuation₂ h,
    zpow_add₀ (norm_pos_iff.2 h.ne).ne'])

lemma vN_one_of_Ub (h : IsNormUniformizer ϖ) : algebraNormValuation ϖ (1 : Aˣ) = 0 :=
  normValuation_eq_of_isNormUniformizer h _ _ (by simp)

def vH (h : IsNormUniformizer ϖ) : Aˣ →* Multiplicative ℤ where
  toFun t := Multiplicative.ofAdd (algebraNormValuation ϖ t)
  map_one' := by rw [vN_one_of_Ub h]; rfl
  map_mul' t u := by rw [normValuation_mul₂ h]; rfl

lemma vN_zpow_of_Ub (h : IsNormUniformizer ϖ) (t : Aˣ) (j : ℤ) : algebraNormValuation ϖ (t ^ j) = j * algebraNormValuation ϖ t := by
  have := map_zpow (vH (A := A) h) t j
  have e := congrArg Multiplicative.toAdd this
  simpa [vH] using e

lemma vN_inv_of_Ub (h : IsNormUniformizer ϖ) (t : Aˣ) : algebraNormValuation ϖ t⁻¹ = - algebraNormValuation ϖ t := by
  have := normValuation_mul₂ h t t⁻¹
  rw [mul_inv_cancel, vN_one_of_Ub h] at this
  omega

lemma spec_eq (h : IsNormUniformizer ϖ) (t : Aˣ) : spectralNorm F A t ^ Module.finrank F A = ‖ϖ‖ ^ (algebraNormValuation ϖ t) := by
  rw [spec_pow, norm_algebraNorm_eq_zpow_normValuation₂ h]

lemma spec_one_iff (h : IsNormUniformizer ϖ) (t : Aˣ) : spectralNorm F A t = 1 ↔ algebraNormValuation ϖ t = 0 := by
  have hn : Module.finrank F A ≠ 0 := Module.finrank_pos.ne'
  constructor
  · intro e
    have := spec_eq h t
    rw [e, one_pow] at this
    exact zpow_injective_of_isNormUniformizer h (this.symm.trans (zpow_zero _).symm)
  · intro e
    have := spec_eq h t
    rw [e, zpow_zero] at this
    exact (pow_eq_one_iff_of_nonneg (spectralNorm_nonneg _) hn).1 this

lemma mem_integralUnits_iff (h : IsNormUniformizer ϖ) (t : Aˣ) : t ∈ OAu (F := F) A ↔ algebraNormValuation ϖ t = 0 := by
  constructor
  · intro ht
    induction ht using Subgroup.closure_induction with
    | mem t ht =>
      have s1 := int_spec ht.1
      have s2 := int_spec ht.2
      have e : spectralMulAlgNorm F A ((t : A) * ((t⁻¹ : Aˣ) : A)) = 1 := by
        rw [Units.mul_inv]; exact spectralNorm_one
      rw [map_mul, spectralMulAlgNorm_def, spectralMulAlgNorm_def] at e
      refine (spec_one_iff h t).1 (le_antisymm s1 ?_)
      nlinarith [spectralNorm_nonneg (K := F) (t : A), spectralNorm_nonneg (K := F) ((t⁻¹ : Aˣ) : A)]
    | one => exact vN_one_of_Ub h
    | mul x y _ _ hx hy => rw [normValuation_mul₂ h, hx, hy, add_zero]
    | inv x _ hx => rw [vN_inv_of_Ub h, hx, neg_zero]
  · intro e
    refine Subgroup.subset_closure ⟨spec_int ((spec_one_iff h t).2 e).le, spec_int ((spec_one_iff h _).2 ?_).le⟩
    rw [vN_inv_of_Ub h, e, neg_zero]

theorem unif (h : IsNormUniformizer ϖ) : ∃ p : Aˣ, 0 < algebraNormValuation ϖ p ∧ ∀ t : Aˣ, ∃ j : ℤ, algebraNormValuation ϖ t = j * algebraNormValuation ϖ p := by
  classical
  have hn : 0 < Module.finrank F A := Module.finrank_pos
  let w : Aˣ := Units.mk0 (algebraMap F A ϖ) (by simpa using h.ne)
  have hw : algebraNormValuation ϖ w = (Module.finrank F A : ℤ) :=
    normValuation_eq_of_isNormUniformizer h _ _ (by simp [w, Algebra.norm_algebraMap])
  have ex : ∃ m : ℕ, 0 < m ∧ ∃ t : Aˣ, algebraNormValuation ϖ t = m := ⟨_, hn, w, hw⟩
  obtain ⟨hf, p, hp⟩ := Nat.find_spec ex
  set f := Nat.find ex with hfdef
  have hf' : (0 : ℤ) < f := by exact_mod_cast hf
  refine ⟨p, by rw [hp]; exact hf', fun t => ⟨algebraNormValuation ϖ t / f, ?_⟩⟩
  rw [hp]
  have e1 : algebraNormValuation ϖ (t * p ^ (-(algebraNormValuation ϖ t / f))) = algebraNormValuation ϖ t % f := by
    rw [normValuation_mul₂ h, vN_zpow_of_Ub h, hp, Int.emod_def]; ring
  have e2 : algebraNormValuation ϖ t % f = 0 := by
    by_contra hne
    have h0 : 0 ≤ algebraNormValuation ϖ t % f := Int.emod_nonneg _ hf'.ne'
    have h1 : algebraNormValuation ϖ t % f < f := Int.emod_lt_of_pos _ hf'
    have h2 : (algebraNormValuation ϖ t % f).toNat < f := by omega
    refine Nat.find_min ex h2 ⟨by omega, t * p ^ (-(algebraNormValuation ϖ t / f)), ?_⟩
    rw [e1]; omega
  have := Int.emod_add_mul_ediv (algebraNormValuation ϖ t) f
  rw [e2] at this
  linarith

end
end UnitaryTraceFormula.OrbitalIntegralFormula
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.OrbitalIntegralFormula
open UnitaryTraceFormula.Fl
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] [CharZero F] {ϖ : F}

theorem orb_formula (h : IsNormUniformizer ϖ) {p : Aˣ} (hp0 : 0 < algebraNormValuation ϖ p) (hp : ∀ t : Aˣ, ∃ j : ℤ, algebraNormValuation ϖ t = j * algebraNormValuation ϖ p)
    {G : A × A → ℂ} (hG : IsIntegralUnitInvariant (F := F) G) (c : A) :
    GeneralLinearOrbitalIntegral ϖ G c = ∑ᶠ j : ℤ, ((-1 : ℂ) ^ algebraNormValuation ϖ p) ^ j * G ((p : A) ^ j, c * (p : A) ^ (-j)) := by
  let e : ℤ → Aˣ ⧸ OAu (F := F) A := fun j => ((p ^ j : Aˣ) : Aˣ ⧸ OAu (F := F) A)
  have he : Function.Bijective e := by
    constructor
    · intro i j hij
      have h1 := QuotientGroup.eq.1 hij
      rw [mem_integralUnits_iff h, normValuation_mul₂ h, vN_inv_of_Ub h, vN_zpow_of_Ub h, vN_zpow_of_Ub h] at h1
      have : (j - i) * algebraNormValuation ϖ p = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · omega
      · omega
    · intro x
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨j, hj⟩ := hp t
      refine ⟨j, QuotientGroup.eq.2 ?_⟩
      rw [mem_integralUnits_iff h, normValuation_mul₂ h, vN_inv_of_Ub h, vN_zpow_of_Ub h, hj]; ring
  unfold GeneralLinearOrbitalIntegral
  symm
  refine finsum_eq_of_bijective e he fun j => ?_
  obtain ⟨⟨u, hu⟩, hout⟩ := QuotientGroup.mk_out_eq_mul (OAu (F := F) A) (p ^ j)
  have hv : algebraNormValuation ϖ u = 0 := (mem_integralUnits_iff h u).1 hu
  have e1 : Quotient.out (s := QuotientGroup.leftRel (OAu (F := F) A)) (e j) = p ^ j * u := hout
  rw [e1, normValuation_mul₂ h, vN_zpow_of_Ub h, hv, add_zero, mul_comm j, zpow_mul]
  congr 1
  have h2 := hG u hu ((p : A) ^ j) (c * (p : A) ^ (-j))
  rw [← h2]
  congr 1
  ext
  · simp [mul_comm]
  · simp only [mul_inv_rev, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, inv_zpow, zpow_neg]
    ring

end UnitaryTraceFormula.OrbitalIntegralFormula
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.AdditiveCharacterInduction
open UnitaryTraceFormula.Fl UnitaryTraceFormula.OrbitalIntegralFormula

section box
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
variable {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] {ϖ : F}

lemma fg_bdd {E : Type} [AddCommGroup E] [Module F E] (f : E →ₗ[F] K) {M : Submodule (oF F) E} (hM : M.FG) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ M, spectralNorm F K (f z) ≤ C := by
  obtain ⟨s, rfl⟩ := hM
  letI nf : NormedField K := spectralNorm.normedField F K
  haveI um : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  letI ns : NormedSpace F K := spectralNorm.normedSpace F K
  have hpos : 0 < 1 + ∑ g ∈ s, ‖f g‖ := by positivity
  refine ⟨1 + ∑ g ∈ s, ‖f g‖, hpos, fun z hz => ?_⟩
  change ‖f z‖ ≤ _
  induction hz using Submodule.span_induction with
  | mem x hx =>
    have := Finset.single_le_sum (f := fun g => ‖f g‖) (fun _ _ => norm_nonneg _) (Finset.mem_coe.1 hx)
    have h2 : ‖f x‖ ≤ ∑ g ∈ s, ‖f g‖ := this
    linarith
  | zero => rw [map_zero, norm_zero]; exact hpos.le
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    have e : a • x = (a : F) • x := rfl
    rw [e, map_smul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_mem_integers a.2)).trans hx

lemma lo_of (h : IsNormUniformizer ϖ) {U : ℝ} : ∃ lo : ℤ, ∀ m : ℤ, ‖ϖ‖ ^ m ≤ U → lo ≤ m := by
  have h0 : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt U ((one_lt_inv₀ h0).2 h.lt)
  refine ⟨-n, fun m hm => ?_⟩
  by_contra hc
  have h1 : m ≤ -(n : ℤ) := by omega
  have h2 : ‖ϖ‖ ^ (-(n : ℤ)) ≤ ‖ϖ‖ ^ m := zpow_le_zpow_right_of_le_one₀ h0 h.lt.le h1
  rw [zpow_neg, zpow_natCast, ← inv_pow] at h2
  linarith

lemma box (h : IsNormUniformizer ϖ) {E : Type} [AddCommGroup E] [Module F E] (f g : E →ₗ[F] K) {M : Submodule (oF F) E} (hM : M.FG)
    (c : Kˣ) : ∃ lo hi : ℤ, ∀ t : Kˣ, ∀ z ∈ M, f z = t → g z = c * ((t⁻¹ : Kˣ) : K) → lo ≤ algebraNormValuation ϖ t ∧ algebraNormValuation ϖ t ≤ hi := by
  obtain ⟨C, hC, h1⟩ := fg_bdd f hM
  obtain ⟨C', hC', h2⟩ := fg_bdd g hM
  obtain ⟨lo, hlo⟩ := lo_of h (U := C ^ Module.finrank F K)
  obtain ⟨lo', hlo'⟩ := lo_of h (U := C' ^ Module.finrank F K)
  refine ⟨lo, algebraNormValuation ϖ c - lo', fun t z hz e1 e2 => ⟨hlo _ ?_, ?_⟩⟩
  · rw [← spec_eq h t, ← e1]
    exact pow_le_pow_left₀ (spectralNorm_nonneg _) (h1 z hz) _
  · have e3 : algebraNormValuation ϖ (c * t⁻¹) = algebraNormValuation ϖ c - algebraNormValuation ϖ t := by rw [normValuation_mul₂ h, vN_inv_of_Ub h]; ring
    have := hlo' (algebraNormValuation ϖ (c * t⁻¹)) (by
      rw [← spec_eq h (c * t⁻¹), Units.val_mul, ← e2]
      exact pow_le_pow_left₀ (spectralNorm_nonneg _) (h2 z hz) _)
    omega

lemma int_of_v0 (h : IsNormUniformizer ϖ) {t : Kˣ} (hv : algebraNormValuation ϖ t = 0) : IsIntegral (oF F) (t : K) :=
  spec_int ((spec_one_iff h t).2 hv).le

variable {A : Type} [CommRing A] [Algebra F A]
variable {ι : Type} [Finite ι] {L : ι → Type} [∀ i, Field (L i)] [∀ i, Algebra F (L i)] [∀ i, FiniteDimensional F (L i)]

lemma global_int (π : ∀ i, A →ₐ[F] L i) (hinj : ∀ x : A, (∀ i, π i x = 0) → x = 0) {x : A}
    (hx : ∀ i, IsIntegral (oF F) (π i x)) : IsIntegral (oF F) x := by
  cases nonempty_fintype ι
  choose p hm hp using hx
  refine ⟨∏ i, p i, monic_prod_of_monic _ _ fun i _ => hm i, ?_⟩
  change aeval x (∏ i, p i) = 0
  refine hinj _ fun i => ?_
  have e := Polynomial.aeval_algHom_apply ((π i).restrictScalars (oF F)) x (∏ j, p j)
  have e' : π i (aeval x (∏ j, p j)) = aeval (π i x) (∏ j, p j) := e.symm
  rw [e', map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hp i)

def FactorValuation (ϖ : F) (π : ∀ i, A →ₐ[F] L i) (t : Aˣ) (i : ι) : ℤ := algebraNormValuation ϖ (Units.map ((π i : A →+* L i) : A →* L i) t)

theorem fin_classes (π : ∀ i, A →ₐ[F] L i) (hinj : ∀ x : A, (∀ i, π i x = 0) → x = 0) (h : IsNormUniformizer ϖ)
    {M : Submodule (oF F) (A × A)} (hM : M.FG) (c : Aˣ) :
    {s : Aˣ ⧸ OAu (F := F) A | (((Quotient.out (s := QuotientGroup.leftRel _) s : Aˣ) : A),
      (c : A) * (((Quotient.out (s := QuotientGroup.leftRel _) s)⁻¹ : Aˣ) : A)) ∈ M}.Finite := by
  have hb : ∀ i, ∃ lo hi : ℤ, ∀ t : (L i)ˣ, ∀ z ∈ M, ((π i).toLinearMap ∘ₗ LinearMap.fst F A A) z = t →
      ((π i).toLinearMap ∘ₗ LinearMap.snd F A A) z = (Units.map ((π i : A →+* L i) : A →* L i) c : (L i)ˣ) * ((t⁻¹ : (L i)ˣ) : L i) →
      lo ≤ algebraNormValuation ϖ t ∧ algebraNormValuation ϖ t ≤ hi := fun i => box h _ _ hM _
  choose lo hi hb using hb
  have hT : (Set.pi Set.univ fun i => Set.Icc (lo i) (hi i)).Finite := Set.Finite.pi fun i => Set.finite_Icc _ _
  refine Set.Finite.of_injOn (f := fun s => FactorValuation ϖ π (Quotient.out (s := QuotientGroup.leftRel _) s)) ?_ ?_ hT
  · intro s hs i _
    refine hb i _ _ hs rfl ?_
    simp [map_mul]
  · intro s hs s' hs' e
    set u := (Quotient.out (s := QuotientGroup.leftRel _) s)⁻¹ * Quotient.out (s := QuotientGroup.leftRel _) s' with hu
    have hv : ∀ i, algebraNormValuation ϖ (Units.map ((π i : A →+* L i) : A →* L i) u) = 0 := fun i => by
      have := congrFun e i
      simp only [FactorValuation] at this
      rw [hu, map_mul, map_inv, normValuation_mul₂ h, vN_inv_of_Ub h, this]; ring
    have hv' : ∀ i, algebraNormValuation ϖ (Units.map ((π i : A →+* L i) : A →* L i) u⁻¹) = 0 := fun i => by
      rw [map_inv, vN_inv_of_Ub h, hv i, neg_zero]
    have hm : u ∈ OAu (F := F) A := Subgroup.subset_closure
      ⟨global_int π hinj fun i => int_of_v0 h (hv i), global_int π hinj fun i => int_of_v0 h (hv' i)⟩
    have e1 : (QuotientGroup.mk (Quotient.out (s := QuotientGroup.leftRel _) s) : Aˣ ⧸ OAu (F := F) A) =
        QuotientGroup.mk (Quotient.out (s := QuotientGroup.leftRel _) s') := QuotientGroup.eq.2 hm
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at e1

end box

section main
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F} {A : Type} [CommRing A] [Algebra F A]

theorem orb_support (hF : LF F q ϖ) [FiniteDimensional F A] [IsReduced A] {G : A × A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) G) (c : Aˣ) (s : Aˣ ⧸ OAu (F := F) A → ℂ) :
    (Function.support fun t : Aˣ ⧸ OAu (F := F) A => s t *
      G (((Quotient.out (s := QuotientGroup.leftRel _) t : Aˣ) : A),
        (c : A) * (((Quotient.out (s := QuotientGroup.leftRel _) t)⁻¹ : Aˣ) : A))).Finite := by
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  haveI : IsArtinianRing A := IsArtinianRing.of_finite F A
  obtain ⟨M, M', hM, hM', -, -, hs⟩ := hS
  letI : ∀ I : MaximalSpectrum A, Field (A ⧸ I.asIdeal) := fun I =>
    haveI := I.isMaximal
    Ideal.Quotient.field I.asIdeal
  let π : ∀ I : MaximalSpectrum A, A →ₐ[F] A ⧸ I.asIdeal := fun I => Ideal.Quotient.mkₐ F I.asIdeal
  have hinj : ∀ x : A, (∀ I, π I x = 0) → x = 0 := fun x hx =>
    (IsArtinianRing.equivPi A).injective (by rw [map_zero]; exact funext hx)
  refine (fin_classes π hinj ⟨hF.ne, hF.lt, hF.disc⟩ hM'.1 c).subset fun t ht => ?_
  by_contra hc
  exact ht (by simp only [hs _ hc, mul_zero])

end main
end UnitaryTraceFormula.AdditiveCharacterInduction
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.AdditiveCharacterInduction
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.LatticeVolumeRatio

section nd
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F} {A : Type} [CommRing A] [Algebra F A]

lemma exists_norm_bound_of_fg [IsUltrametricDist F] {E : Type} [AddCommGroup E] [Module F E] (f : E →ₗ[F] F) {M : Submodule (oF F) E}
    (hM : M.FG) : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ M, ‖f z‖ ≤ C := by
  obtain ⟨s, rfl⟩ := hM
  have hpos : 0 < 1 + ∑ g ∈ s, ‖f g‖ := by positivity
  refine ⟨1 + ∑ g ∈ s, ‖f g‖, hpos, fun z hz => ?_⟩
  induction hz using Submodule.span_induction with
  | mem x hx =>
    have := Finset.single_le_sum (f := fun g => ‖f g‖) (fun _ _ => norm_nonneg _) (Finset.mem_coe.1 hx)
    have h2 : ‖f x‖ ≤ ∑ g ∈ s, ‖f g‖ := this
    linarith
  | zero => rw [map_zero, norm_zero]; exact hpos.le
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_integerRing_iff_norm_le_one₂.1 c.2)).trans hx

theorem of_dat {X : A} {lam : A →ₗ[F] F} (hD : Dat F q ϖ a b A X lam) : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0 := by
  obtain ⟨hF, -, hfd, -, hint, hsd⟩ := hD
  haveI := hF.ultra
  intro y hy
  by_contra hc
  push Not at hc
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual F A, f y ≠ 0 := by
    by_contra h
    push Not at h
    exact hy ((Module.forall_dual_apply_eq_zero_iff F y).1 h)
  obtain ⟨C, hC, hb⟩ := exists_norm_bound_of_fg f hint.fg_adjoin_singleton
  have hle : MonogenicOrder (F := F) X ≤ (Algebra.adjoin (oF F) {X}).toSubmodule := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) i
  have h0 : 0 < ‖ϖ‖ := norm_pos_iff.2 hF.ne
  have hfy : 0 < ‖f y‖ := norm_pos_iff.2 hf
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖f y‖) ((one_lt_inv₀ h0).2 hF.lt)
  have hm : (ϖ⁻¹ ^ n) • y ∈ MonogenicOrder (F := F) X := (hsd _).1 fun x _ => by
    rw [mul_smul_comm, map_smul, hc x]; simp
  have := hb _ (hle hm)
  rw [map_smul, smul_eq_mul, norm_mul, norm_pow, norm_inv] at this
  rw [div_lt_iff₀ hfy] at hn
  linarith

theorem linearCount_zero (q : ℕ) (lam : A →ₗ[F] F) (X c : A) (h : 1 < ‖lam c‖) : LinearLatticeCount q lam X c = 0 := by
  unfold LinearLatticeCount
  have : {Λ : Submodule (oF F) A | MonogenicOrder X ≤ Λ ∧ (∀ y ∈ Λ, X * y ∈ Λ) ∧ ∀ y ∈ Λ, ‖lam (c * y)‖ ≤ 1} = ∅ := by
    ext Λ
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hR _ hb
    have := hb 1 (hR (Submodule.subset_span ⟨0, pow_zero X⟩))
    rw [mul_one] at this
    linarith
  rw [this, finsum_mem_empty]

theorem latticeCount_eq_zero_of_one_lt_norm (lam : A →ₗ[F] F) (X c : A) (h : 1 < ‖lam c‖) : UnitaryLatticeCount (a := a) (b := b) lam X c = 0 := by
  unfold UnitaryLatticeCount
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨L, _, h1, hd⟩ => ?_⟩
  have := ((hd 1).1 h1) 1 h1
  simp only [IsIntegralQuadraticElement, baseChangeFunctional, star_one, mul_one] at this
  linarith [this.1]

end nd

section orb
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F} {A : Type} [CommRing A] [Algebra F A]
variable [FiniteDimensional F A] [IsReduced A]

theorem orb_add (hF : LF F q ϖ) {G G' : A × A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) G) (hT : IsSchwartzBruhat₄ (F := F) G') (c : Aˣ) :
    GeneralLinearOrbitalIntegral ϖ (fun x => G x + G' x) (c : A) = GeneralLinearOrbitalIntegral ϖ G c + GeneralLinearOrbitalIntegral ϖ G' c := by
  unfold GeneralLinearOrbitalIntegral
  simp only [mul_add]
  exact finsum_add_distrib (orb_support hF hS c _) (orb_support hF hT c _)

theorem orb_smul (hF : LF F q ϖ) (k : ℂ) {G : A × A → ℂ} (hS : IsSchwartzBruhat₄ (F := F) G) (c : Aˣ) :
    GeneralLinearOrbitalIntegral ϖ (fun x => k * G x) (c : A) = k * GeneralLinearOrbitalIntegral ϖ G c := by
  unfold GeneralLinearOrbitalIntegral
  rw [mul_finsum]
  exact finsum_congr fun t => by ring

theorem schwartz_sum_on_prod (hF : LF F q ϖ) {G : A × A → ℂ} (hG : IsSchwartzBruhat₄ (F := F) G) {ι : Type} (H : Finset ι) {Q : ι → A × A → ℂ}
    (hQ : ∀ h, IsSchwartzBruhat₄ (F := F) (Q h)) : IsSchwartzBruhat₄ (F := F) (fun x => ∑ h ∈ H, Q h x) := by
  haveI := hF.ultra
  induction H using Finset.induction_on with
  | empty => simpa using isSchwartzBruhat_smul 0 hG
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact isSchwartzBruhat_add (hQ i) ih hF

theorem orb_sum (hF : LF F q ϖ) {G : A × A → ℂ} (hG : IsSchwartzBruhat₄ (F := F) G) {ι : Type} (H : Finset ι) {Q : ι → A × A → ℂ}
    (hQ : ∀ h, IsSchwartzBruhat₄ (F := F) (Q h)) (c : Aˣ) :
    GeneralLinearOrbitalIntegral ϖ (fun x => ∑ h ∈ H, Q h x) (c : A) = ∑ h ∈ H, GeneralLinearOrbitalIntegral ϖ (Q h) c := by
  induction H using Finset.induction_on with
  | empty => simp [GeneralLinearOrbitalIntegral]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [orb_add hF (hQ i) (schwartz_sum_on_prod hF hG s hQ), ih]

end orb

section four
variable {F : Type} [NormedField F] [IsUltrametricDist F] {q : ℕ} {ϖ : F} {V : Type} [AddCommGroup V] [Module F V]
variable {β : V → V → F} {ψ : AddChar F ℂ} [FiniteDimensional F V]

theorem four_sum (h : LF F q ϖ) (hb : Good β) (hψ : HasUnitConductor₂ ϖ ψ) {G : V → ℂ} (hG : IsSchwartzBruhat₄ (F := F) G) {ι : Type} (H : Finset ι)
    {Q : ι → V → ℂ} (hQ : ∀ i, IsSchwartzBruhat₄ (F := F) (Q i)) (y : V) :
    four β ψ (fun x => ∑ i ∈ H, Q i x) y = ∑ i ∈ H, four β ψ (Q i) y := by
  have hs : ∀ s : Finset ι, IsSchwartzBruhat₄ (F := F) (fun x => ∑ i ∈ s, Q i x) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using isSchwartzBruhat_smul 0 hG
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact isSchwartzBruhat_add (hQ i) ih h
  induction H using Finset.induction_on with
  | empty =>
    have := four_smul h hb hψ 0 hG y
    simpa using this
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [four_add h hb hψ (hQ i) (hs s), ih]

end four
end UnitaryTraceFormula.AdditiveCharacterInduction

namespace UnitaryTraceFormula.Fl
open UnitaryTraceFormula.AdditiveCharacterInduction UnitaryTraceFormula.Fl.LatticeVolumeRatio

theorem w6core : W6 := by
  intro hP h0 h1 h2 h4 h5 n hn F _ q ϖ a b A _ _ X lam hD hf hr c hc
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact jr0 F q ϖ a b A X lam hD Module.finrank_zero_of_subsingleton c trivial
  obtain ⟨ψ, hψ⟩ := hP F q ϖ hD.1
  have hW : WeilRepresentationData F q ϖ a b A X lam ψ := ⟨hD, hr, hψ⟩
  have hF := hD.1
  haveI := hF.ultra
  haveI : FiniteDimensional F A := hD.2.2.1
  haveI : IsReduced A := hr
  have hb : Good (splitPairing lam) := good_splitPairing (of_dat hD)
  obtain ⟨⟨Φ, hΦS, hΦI, hΦ4, hΦO⟩, hU, H, hH⟩ := h5 F q ϖ a b A X lam ψ hW h0
  choose φ hφS hφI hφ4 hφO using hU
  have h2' := fun h => h2 F q ϖ a b A X lam ψ hW h (φ h) (hφS h) (hφI h)
  choose P hPS hPI hPM hPM' using h2'
  have hPM2 : ∀ h : Aˣ, OrbitalIntegralsMatch₂ ϖ lam (h : A) (four (splitPairing lam) ψ (P h)) (φ h) := fun h => by
    have := hPM' h
    rwa [hφ4 h] at this
  have h4S : ∀ h : Aˣ, IsSchwartzBruhat₄ (F := F) (four (splitPairing lam) ψ (P h)) := fun h => schwartz_fourier hF hb hψ (hPS h)
  have key : ∀ Q : Aˣ → A × A → ℂ, (∀ h : Aˣ, OrbitalIntegralsMatch₂ ϖ lam (h : A) (Q h) (φ h)) → ∀ c : Aˣ,
      ∑ h ∈ H, GeneralLinearOrbitalIntegral ϖ (Q h) (c : A) = (UnitaryLatticeCount (a := a) (b := b) lam X c : ℂ) := by
    intro Q hQ c
    obtain ⟨h₀, ⟨hh₀, w, hw⟩, hu⟩ := hH c
    rw [Finset.sum_eq_single_of_mem h₀ hh₀ fun h hh hne =>
      (hQ h).2 c fun ⟨w', hw'⟩ => hne (hu h ⟨hh, w', hw'⟩)]
    rw [hw, (hQ h₀).1 w, hφO h₀ w]
  set Ψ : A × A → ℂ := fun x => Φ x + (-1) * ∑ h ∈ H, P h x with hΨ
  have hSg : IsSchwartzBruhat₄ (F := F) (fun x => ∑ h ∈ H, P h x) := schwartz_sum_on_prod hF hΦS H hPS
  have hΨS : IsSchwartzBruhat₄ (F := F) Ψ := isSchwartzBruhat_add hΦS (isSchwartzBruhat_smul (-1) hSg) hF
  have hΨI : IsIntegralUnitInvariant (F := F) Ψ := by
    intro t ht x y
    simp only [hΨ, hΦI t ht x y, fun h => hPI h t ht x y]
  have e1 : ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ Ψ (c : A) = (LinearLatticeCount q lam X c : ℂ) - (UnitaryLatticeCount (a := a) (b := b) lam X c : ℂ) := by
    intro c
    rw [hΨ, orb_add hF hΦS (isSchwartzBruhat_smul (-1) hSg), orb_smul hF _ hSg, orb_sum hF hΦS H hPS, key P hPM c, hΦO c]
    ring
  have e4 : four (splitPairing lam) ψ Ψ = fun x => Φ x + (-1) * ∑ h ∈ H, four (splitPairing lam) ψ (P h) x := by
    funext y
    rw [hΨ, four_add hF hb hψ hΦS (isSchwartzBruhat_smul (-1) hSg), four_smul hF hb hψ _ hSg, four_sum hF hb hψ hΦS H hPS, hΦ4]
  have hSg4 : IsSchwartzBruhat₄ (F := F) (fun x => ∑ h ∈ H, four (splitPairing lam) ψ (P h) x) := schwartz_sum_on_prod hF hΦS H h4S
  have e2 : ∀ c : Aˣ, GeneralLinearOrbitalIntegral ϖ (four (splitPairing lam) ψ Ψ) (c : A) = (LinearLatticeCount q lam X c : ℂ) - (UnitaryLatticeCount (a := a) (b := b) lam X c : ℂ) := by
    intro c
    rw [e4, orb_add hF hΦS (isSchwartzBruhat_smul (-1) hSg4), orb_smul hF _ hSg4, orb_sum hF hΦS H h4S, key _ hPM2 c, hΦO c]
    ring
  have hvan : ∀ c : Aˣ, 1 ≤ ‖lam c‖ → GeneralLinearOrbitalIntegral ϖ Ψ (c : A) = 0 := by
    intro c h
    rw [e1 c]
    rcases h.eq_or_lt with h | h
    · have := hn F q ϖ a b A X lam hD hf hr c (Set.mem_singleton_iff.2 h.symm)
      rw [this]; simp
    · rw [linearCount_zero q lam X c h, latticeCount_eq_zero_of_one_lt_norm (a := a) (b := b) lam X c h]; simp
  have hz := h4 F q ϖ a b A X lam ψ hW h1 hA Ψ hΨS hΨI (fun c => by rw [e1, e2]) hvan c
  rw [e1 c, sub_eq_zero] at hz
  exact_mod_cast hz

end UnitaryTraceFormula.Fl
end
end
section
namespace UnitaryTraceFormula.Fl

theorem wPsi : ExistsUnitConductorCharacter := exists_character_conductor_integers

theorem jacquetRallisAssembly_holds₂ : JacquetRallisAssembly := jacquetRallisAssembly_holds

theorem w6 : W6 := w6core

end UnitaryTraceFormula.Fl
end
section
open Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.QuadraticNormArithmetic
open UnitaryTraceFormula.Fl UnitaryTraceFormula.OrbitalIntegralFormula

section hq
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A]

def conj (c d : A) [Fact (∀ r : A, r ^ 2 ≠ d + c * r)] :
    QuadraticAlgebra A d c ≃ₐ[F] QuadraticAlgebra A d c where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := by rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' r := by
    show star (⟨algebraMap F A r, 0⟩ : QuadraticAlgebra A d c) = ⟨algebraMap F A r, 0⟩
    simp

lemma two_mul_sub_eq_add_star (x c d : A) : (⟨2 * x - c, 0⟩ : QuadraticAlgebra A d c) = ⟨x, -1⟩ + star ⟨x, -1⟩ := by
  apply QuadraticAlgebra.ext
  · simp; ring
  · simp

theorem hq {c d : A} (hn : ∀ r : A, r ^ 2 ≠ d + c * r) (x : A) :
    spectralNorm F A (2 * x - c) ^ 2 ≤ spectralNorm F A (x ^ 2 - c * x - d) := by
  haveI : Fact (∀ r : A, r ^ 2 ≠ d + c * r) := ⟨hn⟩
  let B := QuadraticAlgebra A d c
  haveI : FiniteDimensional F B := Module.Finite.trans A B
  have ta : ∀ y : A, spectralNorm F A y = spectralNorm F B (algebraMap A B y) :=
    fun y => spectralNorm.eq_of_tower y
  let z : B := ⟨x, -1⟩
  have e1 : spectralNorm F B z = spectralNorm F B (star z) := spectralNorm_eq_of_equiv (conj c d) z
  have e2 : algebraMap A B (x ^ 2 - c * x - d) = z * star z := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    congr 1
    simp only [QuadraticAlgebra.norm_def, z]
    ring
  have e3 : algebraMap A B (2 * x - c) = z + star z := by
    show (⟨2 * x - c, 0⟩ : B) = z + star z
    exact two_mul_sub_eq_add_star x c d
  have hm : spectralNorm F A (x ^ 2 - c * x - d) = spectralNorm F B z ^ 2 := by
    rw [ta, e2, ← spectralMulAlgNorm_def, map_mul, spectralMulAlgNorm_def, spectralMulAlgNorm_def, ← e1, sq]
  have hl : spectralNorm F A (2 * x - c) ≤ spectralNorm F B z := by
    rw [ta, e3]
    have := isNonarchimedean_spectralNorm (K := F) (L := B) z (star z)
    rwa [← e1, max_self] at this
  rw [hm]
  exact pow_le_pow_left₀ (spectralNorm_nonneg _) hl 2

end hq

section qe
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F] {q : ℕ} {ϖ a b : F}

lemma hadd {E : Type*} [NormedField E] [IsUltrametricDist E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ < 1) :
    ‖u + v‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hu]; exact hv.ne'), hu]
  exact max_eq_left hv.le

lemma norm_add_le_one {E : Type*} [NormedField E] [IsUltrametricDist E] {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u + v‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max u v).trans (max_le hu hv)

lemma norm_sub_le_one₂ {E : Type*} [NormedField E] [IsUltrametricDist E] {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u - v‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact norm_add_le_one hu (by simpa using hv)

lemma lsub {E : Type*} [NormedField E] [IsUltrametricDist E] {u v : E} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖u - v‖ < 1 := by
  rw [sub_eq_add_neg]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hu (by simpa using hv))

lemma nmul {E : Type*} [NormedField E] {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u * v‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hu (norm_nonneg _) hv

lemma lmul {E : Type*} [NormedField E] {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ < 1) : ‖u * v‖ < 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg v]

lemma norm_const_eq_one_of_isUnramifiedQuadratic (h : IsUnramifiedQuadratic F a b) : ‖a‖ = 1 := by
  simpa using h.2.2 0 (by simp)

lemma sq_ne_of_isUnramifiedQuadratic (h : IsUnramifiedQuadratic F a b) (r : F) : r ^ 2 ≠ a + b * r := by
  intro e
  by_cases hr : ‖r‖ ≤ 1
  · have := h.2.2 r hr
    rw [show r ^ 2 - b * r - a = 0 by rw [e]; ring, norm_zero] at this
    norm_num at this
  · push Not at hr
    have h1 : ‖r‖ ^ 2 ≤ ‖r‖ := by
      rw [← norm_pow, e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · linarith [h.1]
      · rw [norm_mul]; nlinarith [h.2.1, norm_nonneg r]
    nlinarith

lemma exists_pair_of_isUnramifiedQuadratic (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) :
    ∃ x y : F, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖x - y‖ = 1 ∧ ‖(x ^ 2 - b * x) - (y ^ 2 - b * y)‖ < 1 := by
  obtain ⟨s, -, hs1, hs2, hs3⟩ := hl.card
  have hb : ∀ x : s, ‖(x : F) ^ 2 - b * x‖ ≤ 1 := fun x => by
    have := hs1 x x.2
    exact norm_sub_le_one₂ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) this) (nmul h.2.1 this)
  choose ρ hρ1 hρ2 using fun x : s => hs3 _ (hb x)
  let g : s → s := fun x => ⟨ρ x, hρ1 x⟩
  by_contra hc
  push Not at hc
  have gi : Function.Injective g := by
    intro x y e
    have e' : ρ x = ρ y := congrArg Subtype.val e
    by_contra hne
    have hne' : (x : F) ≠ y := fun e => hne (Subtype.ext e)
    have h1 : ‖(x : F) - y‖ = 1 := by
      refine le_antisymm (norm_sub_le_one₂ (hs1 x x.2) (hs1 y y.2)) ?_
      by_contra h2
      exact hne' (hs2 x x.2 y y.2 (not_le.1 h2))
    have h2 := lsub (hρ2 x) (hρ2 y)
    rw [e', sub_sub_sub_cancel_right] at h2
    exact absurd h2 (not_lt.2 (hc x y (hs1 x x.2) (hs1 y y.2) h1))
  obtain ⟨y0, hy0, hy1⟩ := hs3 a h.1
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 gi) ⟨y0, hy0⟩
  have e' : ρ x = y0 := congrArg Subtype.val hx
  have h2 := lsub (hρ2 x) hy1
  rw [e', sub_sub_sub_cancel_right] at h2
  have := h.2.2 x (hs1 x x.2)
  rw [show (x : F) ^ 2 - b * x - a = ((x : F) ^ 2 - b * x) - a from rfl] at this
  linarith

lemma norm_discr_eq_one_of_isUnramifiedQuadratic (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) : ‖b ^ 2 + 4 * a‖ = 1 := by
  have h2 : ‖(2 : F)‖ ≤ 1 := by
    rw [show (2 : F) = 1 + 1 by norm_num]; exact norm_add_le_one (by simp) (by simp)
  have h4 : ‖(4 : F)‖ = ‖(2 : F)‖ ^ 2 := by rw [← norm_pow]; norm_num
  rcases h2.lt_or_eq with h2 | h2
  · obtain ⟨x, y, hx, hy, hxy, hd⟩ := exists_pair_of_isUnramifiedQuadratic hl h
    have h3 : ‖x + y - b‖ < 1 := by
      rw [show (x ^ 2 - b * x) - (y ^ 2 - b * y) = (x - y) * (x + y - b) by ring, norm_mul, hxy, one_mul] at hd
      exact hd
    have h5 : ‖2 * x - b‖ = 1 := by
      rw [show 2 * x - b = (x - y) + (x + y - b) by ring]; exact hadd hxy h3
    have h6 : ‖(4 : F) * (x ^ 2 - b * x - a)‖ < 1 := by
      rw [norm_mul, h.2.2 x hx, mul_one, h4]; nlinarith [norm_nonneg (2 : F)]
    rw [show b ^ 2 + 4 * a = (2 * x - b) ^ 2 + -(4 * (x ^ 2 - b * x - a)) by ring]
    exact hadd (by rw [norm_pow, h5, one_pow]) (by simpa using h6)
  · have h3 : (2 : F) ≠ 0 := fun e => by rw [e, norm_zero] at h2; norm_num at h2
    have h5 := h.2.2 (b / 2) (by rw [norm_div, h2, div_one]; exact h.2.1)
    rw [show b ^ 2 + 4 * a = -(4 * ((b / 2) ^ 2 - b * (b / 2) - a)) by field_simp; ring, norm_neg, norm_mul, h5, h4, h2]
    norm_num

lemma k_norm (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) {x y : F} (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ m : ℤ, ‖x * x + b * x * y - a * y * y‖ = ‖ϖ‖ ^ (2 * m) := by
  have hz : ∀ {w : F}, w ≠ 0 → ∃ m : ℤ, ‖w‖ ^ 2 = ‖ϖ‖ ^ (2 * m) := fun {w} hw => by
    obtain ⟨m, hm⟩ := F_disc hl.ne hl.lt hl.disc hw
    refine ⟨m, ?_⟩
    rw [hm, two_mul, zpow_add₀ (norm_ne_zero_iff.2 hl.ne), sq]
  rcases le_or_gt ‖x‖ ‖y‖ with hxy | hxy
  · have hy : y ≠ 0 := by
      rintro rfl
      simp only [norm_zero, norm_le_zero_iff] at hxy
      simp [hxy] at hne
    have hw : ‖-(x / y)‖ ≤ 1 := by
      rw [norm_neg, norm_div]; exact div_le_one_of_le₀ hxy (norm_nonneg _)
    obtain ⟨m, hm⟩ := hz hy
    refine ⟨m, ?_⟩
    rw [show x * x + b * x * y - a * y * y = y ^ 2 * ((-(x / y)) ^ 2 - b * (-(x / y)) - a) by field_simp; ring,
      norm_mul, h.2.2 _ hw, mul_one, norm_pow, hm]
  · have hx : x ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hxy
      exact absurd hxy (not_lt.2 (norm_nonneg _))
    have hw : ‖y / x‖ < 1 := by
      rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hx)).2 hxy
    obtain ⟨m, hm⟩ := hz hx
    refine ⟨m, ?_⟩
    have h1 : ‖1 + (b * (y / x) - a * (y / x) * (y / x))‖ = 1 :=
      hadd (by simp) (lsub (lmul h.2.1 hw) (lmul (nmul h.1 hw.le) hw))
    rw [show x * x + b * x * y - a * y * y = x ^ 2 * (1 + (b * (y / x) - a * (y / x) * (y / x))) by field_simp; ring,
      norm_mul, h1, mul_one, norm_pow, hm]

end qe

section split
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F}

theorem even_val_norm_of_root (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) {r : A}
    (hr : r ^ 2 = algebraMap F A a + algebraMap F A b * r) (t : Aˣ) : Even (algebraNormValuation ϖ t) := by
  haveI : Fact (∀ r : F, r ^ 2 ≠ a + b * r) := ⟨sq_ne_of_isUnramifiedQuadratic h⟩
  let K := QuadraticAlgebra F a b
  let f : K →ₐ[F] A := QuadraticAlgebra.lift ⟨r, by
    rw [← sq, hr, Algebra.smul_def, Algebra.smul_def]; simp⟩
  letI : Algebra K A := f.toRingHom.toAlgebra
  haveI : IsScalarTower F K A := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  haveI : FiniteDimensional K A := Module.Finite.of_restrictScalars_finite F K A
  have ub : IsNormUniformizer ϖ := ⟨hl.ne, hl.lt, hl.disc⟩
  have hs : Algebra.norm K (t : A) ≠ 0 := (t.isUnit.map (Algebra.norm K)).ne_zero
  have e : Algebra.norm F (t : A) = QuadraticAlgebra.norm (Algebra.norm K (t : A)) := by
    refine (Algebra.norm_norm (R := F) (S := K) (A := A) (a := (t : A))).symm.trans ?_
    rw [Algebra.norm_apply]
    exact QuadraticAlgebra.det_toLinearMap_eq_norm _
  have hne : (Algebra.norm K (t : A)).re ≠ 0 ∨ (Algebra.norm K (t : A)).im ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hs (QuadraticAlgebra.ext hc.1 hc.2)
  obtain ⟨m, hm⟩ := k_norm hl h hne
  have e2 := normValuation_eq_of_isNormUniformizer ub t (2 * m) (by rw [e, QuadraticAlgebra.norm_def]; exact hm)
  rw [e2]
  exact even_two_mul m

end split
end UnitaryTraceFormula.Fl.QuadraticNormArithmetic
end
end
section
open Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.QuadraticNormArithmetic
open UnitaryTraceFormula.Fl UnitaryTraceFormula.OrbitalIntegralFormula

lemma normForm_represents_of_finiteField {k : Type} [Field k] [Finite k] {a b u : k} (hD : b ^ 2 + 4 * a ≠ 0) :
    ∃ x y : k, x * x + b * x * y - a * y * y = u := by
  classical
  haveI := Fintype.ofFinite k
  by_cases h2 : ringChar k = 2
  · obtain ⟨x, hx⟩ := FiniteField.isSquare_of_char_two h2 u
    exact ⟨x, 0, by simp [hx]⟩
  · have hc := FiniteField.odd_card_of_char_ne_two h2
    have t2 : (2 : k) ≠ 0 := Ring.two_ne_zero h2
    obtain ⟨c, hc2⟩ : ∃ c : k, 2 * c = 1 := ⟨2⁻¹, mul_inv_cancel₀ t2⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc2
    have hm : -(b ^ 2 + 4 * a) * c * c ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) hc0) hc0
    obtain ⟨s, y, h⟩ := FiniteField.exists_root_sum_quadratic
      (f := X ^ 2 - C u) (g := C (-(b ^ 2 + 4 * a) * c * c) * X ^ 2)
      (degree_X_pow_sub_C (by norm_num) u) (degree_C_mul_X_pow 2 hm) hc
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul] at h
    refine ⟨s - b * y * c, y, ?_⟩
    linear_combination h + (-b * s * y + b ^ 2 * y ^ 2 * c + a * y ^ 2 * (2 * c + 1)) * hc2

section res
variable (E : Type) [NormedField E] [IsUltrametricDist E]

def RR : Subring E where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' hx hy := nmul hx hy
  one_mem' := by simp
  add_mem' hx hy := norm_add_le_one hx hy
  zero_mem' := by simp
  neg_mem' hx := by simpa using hx

def NormMaximalIdeal : Ideal (RR E) where
  carrier := {x | ‖(x : E)‖ < 1}
  add_mem' {x y} hx hy := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (x : E) y) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := lmul c.2 hx

lemma II_isMaximal : (NormMaximalIdeal E).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hI hJ hx => ?_⟩
  · have : ‖((1 : RR E) : E)‖ < 1 := h
    simp at this
  · have h1 : ‖(x : E)‖ = 1 := le_antisymm x.2 (not_lt.1 hJ)
    have h0 : (x : E) ≠ 0 := by
      intro e
      rw [e, norm_zero] at h1
      norm_num at h1
    let y : RR E := ⟨(x : E)⁻¹, by
      show ‖(x : E)⁻¹‖ ≤ 1
      rw [norm_inv, h1, inv_one]⟩
    have e : y * x = 1 := Subtype.ext (inv_mul_cancel₀ h0)
    rw [← e]
    exact J.mul_mem_left y hx

variable {E}

theorem res_rep {T : Finset E} (hT1 : ∀ t ∈ T, ‖t‖ ≤ 1) (hT2 : ∀ x : E, ‖x‖ ≤ 1 → ∃ t ∈ T, ‖x - t‖ < 1)
    {a b u : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hD : ‖b ^ 2 + 4 * a‖ = 1) (hu : ‖u‖ ≤ 1) :
    ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ‖x * x + b * x * y - a * y * y - u‖ < 1 := by
  haveI := II_isMaximal E
  letI : Field (RR E ⧸ NormMaximalIdeal E) := Ideal.Quotient.field (NormMaximalIdeal E)
  let π := Ideal.Quotient.mk (NormMaximalIdeal E)
  haveI : Finite (RR E ⧸ NormMaximalIdeal E) := by
    haveI : Finite T := inferInstance
    refine Finite.of_surjective (fun t : T => π ⟨t, hT1 t t.2⟩) fun z => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨t, ht, hxt⟩ := hT2 x x.2
    refine ⟨⟨t, ht⟩, ?_⟩
    refine (Ideal.Quotient.eq.2 ?_)
    show ‖(t : E) - x‖ < 1
    rwa [norm_sub_rev]
  let a' : RR E := ⟨a, ha⟩
  let b' : RR E := ⟨b, hb⟩
  let u' : RR E := ⟨u, hu⟩
  have hD' : (π b') ^ 2 + 4 * π a' ≠ 0 := by
    have e : (π b') ^ 2 + 4 * π a' = π (b' ^ 2 + 4 * a') := by
      rw [map_add, map_mul, map_pow, map_ofNat π 4]
    rw [e]
    intro h0
    have : ‖((b' ^ 2 + 4 * a' : RR E) : E)‖ < 1 := Ideal.Quotient.eq_zero_iff_mem.1 h0
    have e2 : ((b' ^ 2 + 4 * a' : RR E) : E) = b ^ 2 + 4 * a := by
      have e4 : ((4 : RR E) : E) = 4 := map_ofNat (RR E).subtype 4
      rw [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, e4]
    rw [e2, hD] at this
    exact lt_irrefl _ this
  obtain ⟨x, y, hxy⟩ := normForm_represents_of_finiteField (u := π u') hD'
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨x, y, x.2, y.2, ?_⟩
  have e : π (x * x + b' * x * y - a' * y * y - u') = 0 := by
    simp only [map_sub, map_add, map_mul]
    exact sub_eq_zero.2 hxy
  exact Ideal.Quotient.eq_zero_iff_mem.1 e

end res

section arith
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A] {q : ℕ} {ϖ a b : F}

lemma spectralNorm_map_mul (x y : A) : spectralNorm F A (x * y) = spectralNorm F A x * spectralNorm F A y := by
  rw [← spectralMulAlgNorm_def, map_mul, spectralMulAlgNorm_def, spectralMulAlgNorm_def]

lemma spectralNorm_of_mem_OAu [ProperSpace F] {u : Aˣ} (hu : u ∈ OAu (F := F) A) : spectralNorm F A (u : A) = 1 := by
  have key : ∀ t : Aˣ, spectralNorm F A (t : A) * spectralNorm F A ((t⁻¹ : Aˣ) : A) = 1 := fun t => by
    rw [← spectralNorm_map_mul, Units.mul_inv]; exact spectralNorm_one
  induction hu using Subgroup.closure_induction with
  | mem t ht =>
    have h1 := int_spec ht.1
    have h2 := int_spec ht.2
    have h3 := key t
    have h4 := spectralNorm_nonneg (K := F) (t : A)
    have h5 := spectralNorm_nonneg (K := F) ((t⁻¹ : Aˣ) : A)
    nlinarith
  | one => exact spectralNorm_one
  | mul x y _ _ hx hy => rw [Units.val_mul, spectralNorm_map_mul, hx, hy, one_mul]
  | inv x _ hx =>
    have h3 := key x
    rwa [hx, one_mul] at h3

lemma fin_rep [ProperSpace F] : ∃ T : Finset A, (∀ t ∈ T, spectralNorm F A t ≤ 1) ∧
    ∀ x : A, spectralNorm F A x ≤ 1 → ∃ t ∈ T, spectralNorm F A (x - t) < 1 := by
  letI nf : NormedField A := spectralNorm.normedField F A
  letI ns : NormedSpace F A := spectralNorm.normedSpace F A
  haveI : ProperSpace A := FiniteDimensional.proper F A
  obtain ⟨T, h1, h2⟩ := (isCompact_closedBall (0 : A) 1).elim_nhds_subcover (fun x => Metric.ball x 1)
    fun x _ => Metric.ball_mem_nhds x one_pos
  refine ⟨T, fun t ht => mem_closedBall_zero_iff.1 (h1 t ht), fun x hx => ?_⟩
  have hx' : x ∈ Metric.closedBall (0 : A) 1 := mem_closedBall_zero_iff.2 hx
  obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (h2 hx')
  refine ⟨t, ht, ?_⟩
  have := Metric.mem_ball.1 hxt
  rwa [dist_eq_norm] at this

lemma spectralNorm_discriminant_eq_one (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) :
    spectralNorm F A ((algebraMap F A b) ^ 2 + 4 * algebraMap F A a) = 1 := by
  have e : (algebraMap F A b) ^ 2 + 4 * algebraMap F A a = algebraMap F A (b ^ 2 + 4 * a) := by
    rw [map_add, map_mul, map_pow, map_ofNat (algebraMap F A) 4]
  rw [e, spectralNorm_extends, norm_discr_eq_one_of_isUnramifiedQuadratic hl h]

theorem quadratic_value_isUnit (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b)
    (hn : ∀ r : A, r ^ 2 ≠ algebraMap F A a + algebraMap F A b * r) {x : A} (hx : IsIntegral (oF F) x) :
    ∃ u : A, IsIntegral (oF F) u ∧ u * (x ^ 2 - algebraMap F A b * x - algebraMap F A a) = 1 := by
  have hq1 := hq (F := F) hn x
  have hD := spectralNorm_discriminant_eq_one (A := A) hl h
  have hx1 := int_spec hx
  letI nf : NormedField A := spectralNorm.normedField F A
  haveI um : IsUltrametricDist A :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  have ext : ∀ y : F, ‖algebraMap F A y‖ = ‖y‖ := fun y => spectralNorm_extends y
  change ‖2 * x - algebraMap F A b‖ ^ 2 ≤ ‖x ^ 2 - algebraMap F A b * x - algebraMap F A a‖ at hq1
  change ‖(algebraMap F A b) ^ 2 + 4 * algebraMap F A a‖ = 1 at hD
  change ‖x‖ ≤ 1 at hx1
  set P := x ^ 2 - algebraMap F A b * x - algebraMap F A a with hP
  have hb : ‖algebraMap F A b‖ ≤ 1 := by rw [ext]; exact h.2.1
  have ha : ‖algebraMap F A a‖ ≤ 1 := by rw [ext]; exact h.1
  have hP1 : ‖P‖ ≤ 1 := norm_sub_le_one₂ (norm_sub_le_one₂ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1) (nmul hb hx1)) ha
  have h4 : ‖(4 : A)‖ ≤ 1 := by
    rw [show (4 : A) = algebraMap F A 4 from (map_ofNat _ 4).symm, ext]
    rw [show (4 : F) = 1 + 1 + (1 + 1) by norm_num]
    exact norm_add_le_one (norm_add_le_one (by simp) (by simp)) (norm_add_le_one (by simp) (by simp))
  have hP2 : ‖P‖ = 1 := by
    refine le_antisymm hP1 (not_lt.1 fun hlt => ?_)
    have e : (2 * x - algebraMap F A b) ^ 2 = ((algebraMap F A b) ^ 2 + 4 * algebraMap F A a) + 4 * P := by
      rw [hP]; ring
    have h5 : ‖(2 * x - algebraMap F A b) ^ 2‖ = 1 := by rw [e]; exact hadd hD (lmul h4 hlt)
    rw [norm_pow] at h5
    linarith
  have hP0 : P ≠ 0 := by
    intro e
    rw [e, norm_zero] at hP2
    norm_num at hP2
  refine ⟨P⁻¹, spec_int ?_, inv_mul_cancel₀ hP0⟩
  show ‖P⁻¹‖ ≤ 1
  rw [norm_inv, hP2, inv_one]

theorem exists_norm_eq_of_spectralNorm [ProperSpace F] (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) {u : A} (hu : spectralNorm F A u = 1) :
    ∃ w : QuadraticBaseChange₂ a b A, QuadraticAlgebra.norm w = u := by
  obtain ⟨T, hT1, hT2⟩ := fin_rep (F := F) (A := A)
  have hD := spectralNorm_discriminant_eq_one (A := A) hl h
  have hqq := fun {c d : A} (hn : ∀ r : A, r ^ 2 ≠ d + c * r) (x : A) => hq (F := F) hn x
  letI nf : NormedField A := spectralNorm.normedField F A
  haveI um : IsUltrametricDist A :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  have ext : ∀ y : F, ‖algebraMap F A y‖ = ‖y‖ := fun y => spectralNorm_extends y
  change ‖(algebraMap F A b) ^ 2 + 4 * algebraMap F A a‖ = 1 at hD
  change ‖u‖ = 1 at hu
  have hqq' : ∀ {c d : A} (hn : ∀ r : A, r ^ 2 ≠ d + c * r) (x : A), ‖2 * x - c‖ ^ 2 ≤ ‖x ^ 2 - c * x - d‖ := hqq
  set a' := algebraMap F A a with ha'
  set b' := algebraMap F A b with hb'
  have hb : ‖b'‖ ≤ 1 := by rw [hb', ext]; exact h.2.1
  have ha : ‖a'‖ = 1 := by rw [ha', ext]; exact norm_const_eq_one_of_isUnramifiedQuadratic h
  have ha0 : a' ≠ 0 := by
    intro e
    rw [e, norm_zero] at ha
    norm_num at ha
  obtain ⟨x, y, hx, hy, hxy⟩ := res_rep (E := A) hT1 hT2 ha.le hb hD hu.le
  have h2 : ‖(2 : A)‖ ≤ 1 := by
    rw [show (2 : A) = 1 + 1 by norm_num]; exact norm_add_le_one (by simp) (by simp)
  by_contra hc
  have mkw : ∀ r s : A, r * r + b' * r * s - a' * s * s ≠ u := fun r s e =>
    hc ⟨⟨r, s⟩, by rw [QuadraticAlgebra.norm_def]; exact e⟩
  by_cases h1 : ‖2 * x + b' * y‖ < 1
  · by_cases h3 : ‖b' * x - 2 * a' * y‖ < 1
    · have hy1 : ‖y‖ < 1 := by
        have e : ((b' ^ 2 + 4 * a') * y) = b' * (2 * x + b' * y) - 2 * (b' * x - 2 * a' * y) := by ring
        have := lsub (lmul hb h1) (lmul h2 h3)
        rwa [← e, norm_mul, hD, one_mul] at this
      have hx1 : ‖x‖ < 1 := by
        have e : ((b' ^ 2 + 4 * a') * x) = (2 * a') * (2 * x + b' * y) + b' * (b' * x - 2 * a' * y) := by ring
        have := lsub (lmul (nmul h2 ha.le) h1) (lmul (by simpa using hb : ‖-b'‖ ≤ 1) h3)
        rw [show 2 * a' * (2 * x + b' * y) - -b' * (b' * x - 2 * a' * y) = (b' ^ 2 + 4 * a') * x by ring,
          norm_mul, hD, one_mul] at this
        exact this
      have hN : ‖x * x + b' * x * y - a' * y * y‖ < 1 :=
        lsub (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
          (max_lt (lmul hx hx1) (lmul (nmul hb hx) hy1))) (lmul (nmul ha.le hy) hy1)
      have := lsub hN hxy
      rw [sub_sub_cancel, hu] at this
      exact lt_irrefl _ this
    · have hn : ∀ r : A, r ^ 2 ≠ (x ^ 2 - u) / a' + (b' * x / a') * r := by
        intro r e
        apply mkw x r
        field_simp at e
        linear_combination -e
      have h5 := hqq' hn y
      have e1 : 2 * y - b' * x / a' = -(b' * x - 2 * a' * y) / a' := by field_simp; ring
      have e2 : y ^ 2 - b' * x / a' * y - (x ^ 2 - u) / a' = -(x * x + b' * x * y - a' * y * y - u) / a' := by
        field_simp; ring
      rw [e1, e2, norm_div, norm_div, ha, div_one, div_one, norm_neg, norm_neg] at h5
      have h6 : 1 ≤ ‖b' * x - 2 * a' * y‖ := not_lt.1 h3
      nlinarith
  · have hn : ∀ r : A, r ^ 2 ≠ (a' * y ^ 2 + u) + (-(b' * y)) * r := by
      intro r e
      apply mkw r y
      linear_combination e
    have h5 := hqq' hn x
    have e1 : 2 * x - -(b' * y) = 2 * x + b' * y := by ring
    have e2 : x ^ 2 - -(b' * y) * x - (a' * y ^ 2 + u) = x * x + b' * x * y - a' * y * y - u := by ring
    rw [e1, e2] at h5
    have h6 : 1 ≤ ‖2 * x + b' * y‖ := not_lt.1 h1
    nlinarith

end arith
end UnitaryTraceFormula.Fl.QuadraticNormArithmetic
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.NormClassesAtFactor
open UnitaryTraceFormula.Fl UnitaryTraceFormula.OrbitalIntegralFormula UnitaryTraceFormula.Fl.QuadraticNormArithmetic

section abs
variable {E : Type} [NormedField E] [IsUltrametricDist E] {A' B' : E}

lemma nrm_sq_abs (ha : ‖A'‖ ≤ 1) (hb : ‖B'‖ ≤ 1) (key : ∀ r : E, ‖r‖ ≤ 1 → ‖r ^ 2 - B' * r - A'‖ = 1) (x y : E)
    (hne : x * x + B' * x * y - A' * y * y ≠ 0) :
    ∃ c : E, c ≠ 0 ∧ ‖x * x + B' * x * y - A' * y * y‖ = ‖c‖ ^ 2 := by
  rcases le_or_gt ‖x‖ ‖y‖ with hxy | hxy
  · have hy : y ≠ 0 := by
      rintro rfl
      simp only [norm_zero, norm_le_zero_iff] at hxy
      simp [hxy] at hne
    have hw : ‖-(x / y)‖ ≤ 1 := by
      rw [norm_neg, norm_div]; exact div_le_one_of_le₀ hxy (norm_nonneg _)
    refine ⟨y, hy, ?_⟩
    rw [show x * x + B' * x * y - A' * y * y = y ^ 2 * ((-(x / y)) ^ 2 - B' * (-(x / y)) - A') by field_simp; ring,
      norm_mul, key _ hw, mul_one, norm_pow]
  · have hx : x ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hxy
      exact absurd hxy (not_lt.2 (norm_nonneg _))
    have hw : ‖y / x‖ < 1 := by
      rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hx)).2 hxy
    have h1 : ‖1 + (B' * (y / x) - A' * (y / x) * (y / x))‖ = 1 :=
      hadd (by simp) (lsub (lmul hb hw) (lmul (nmul ha hw.le) hw))
    refine ⟨x, hx, ?_⟩
    rw [show x * x + B' * x * y - A' * y * y = x ^ 2 * (1 + (B' * (y / x) - A' * (y / x) * (y / x))) by field_simp; ring,
      norm_mul, h1, mul_one, norm_pow]

lemma no_sq_abs {t : E} (h0 : 0 < ‖t‖) (h1 : ‖t‖ < 1) {c c' : E} {m m' : ℤ} (hc : ‖c‖ = ‖t‖ ^ m)
    (hc' : ‖c'‖ = ‖t‖ ^ m') : ‖t‖ * ‖c‖ ^ 2 ≠ ‖c'‖ ^ 2 := by
  intro e
  rw [hc, hc'] at e
  have h2 : ‖t‖ ^ (1 + 2 * m) = ‖t‖ ^ (2 * m') := by
    rw [zpow_add₀ h0.ne', zpow_one, two_mul, two_mul, zpow_add₀ h0.ne', zpow_add₀ h0.ne']
    rw [sq, sq] at e
    exact e
  have h3 := zpow_right_injective₀ h0 h1.ne h2
  omega
end abs

section fld
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] {q : ℕ} {ϖ a b : F}

def IsAlgebraUniformizer (F : Type) [NormedField F] {K : Type} [CommRing K] [Algebra F K] (t : K) : Prop :=
  ∀ x : K, x ≠ 0 → ∃ (n : ℕ) (u v : K), IsIntegral (oF F) u ∧ IsIntegral (oF F) v ∧ u * v = 1 ∧
    (x = t ^ n * u ∨ x * t ^ n = u)

lemma spectralNorm_eq_one_of_integral_unit {u v : K} (hu : IsIntegral (oF F) u) (hv : IsIntegral (oF F) v) (huv : u * v = 1) :
    spectralNorm F K u = 1 := by
  have h1 := int_spec hu
  have h2 := int_spec hv
  have h3 := spectralNorm_map_mul (F := F) u v
  rw [huv, spectralNorm_one] at h3
  have h4 := spectralNorm_nonneg (K := F) u
  have h5 := spectralNorm_nonneg (K := F) v
  nlinarith [mul_nonneg h4 (sub_nonneg.2 h2)]

lemma fac_z {t : K} (ht0 : t ≠ 0) (hU : IsAlgebraUniformizer F t) {x : K} (hx : x ≠ 0) :
    ∃ (z : ℤ) (u : K), spectralNorm F K u = 1 ∧ x = t ^ z * u := by
  obtain ⟨n, u, v, hu, hv, huv, h⟩ := hU x hx
  rcases h with h | h
  · exact ⟨n, u, spectralNorm_eq_one_of_integral_unit hu hv huv, by rw [zpow_natCast]; exact h⟩
  · refine ⟨-n, u, spectralNorm_eq_one_of_integral_unit hu hv huv, ?_⟩
    rw [← h, zpow_neg, zpow_natCast]
    field_simp

lemma nC (r : K) : QuadraticAlgebra.norm (⟨r, 0⟩ : QuadraticBaseChange₂ a b K) = r * r := by
  simp [QuadraticAlgebra.norm_def]

theorem ex_cls [ProperSpace F] (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) {t : K} (ht0 : t ≠ 0) (hU : IsAlgebraUniformizer F t) {x : K} (hx : x ≠ 0) :
    ∃ w : QuadraticBaseChange₂ a b K, x = QuadraticAlgebra.norm w ∨ x = t * QuadraticAlgebra.norm w := by
  obtain ⟨z, u, hu, rfl⟩ := fac_z ht0 hU hx
  obtain ⟨w, rfl⟩ := exists_norm_eq_of_spectralNorm hl h hu
  rcases Int.even_or_odd' z with ⟨m, rfl | rfl⟩
  · refine ⟨⟨t ^ m, 0⟩ * w, Or.inl ?_⟩
    rw [map_mul, nC, two_mul, zpow_add₀ ht0]
  · refine ⟨⟨t ^ m, 0⟩ * w, Or.inr ?_⟩
    rw [map_mul, nC, two_mul, zpow_add₀ ht0, zpow_add₀ ht0, zpow_one]
    ring

theorem no_cls (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (hn : ∀ r : K, r ^ 2 ≠ algebraMap F K a + algebraMap F K b * r)
    {t : K} (ht0 : t ≠ 0) (hti : IsIntegral (oF F) t) (hU : IsAlgebraUniformizer F t) (w w' : QuadraticBaseChange₂ a b K)
    (hw : QuadraticAlgebra.norm w ≠ 0) : t * QuadraticAlgebra.norm w ≠ QuadraticAlgebra.norm w' := by
  intro e
  have hw' : QuadraticAlgebra.norm w' ≠ 0 := e ▸ mul_ne_zero ht0 hw
  have hz : ∀ x : K, x ≠ 0 → ∃ (z : ℤ) (u : K), spectralNorm F K u = 1 ∧ x = t ^ z * u := fun x hx => fac_z ht0 hU hx
  have k1 : ∀ r : K, spectralNorm F K r ≤ 1 → ∃ u : K, spectralNorm F K u ≤ 1 ∧
      u * (r ^ 2 - algebraMap F K b * r - algebraMap F K a) = 1 := fun r hr => by
    obtain ⟨u, hu, e⟩ := quadratic_value_isUnit hl h hn (spec_int hr)
    exact ⟨u, int_spec hu, e⟩
  have ht1 := int_spec hti
  letI nf : NormedField K := spectralNorm.normedField F K
  haveI um : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  have ext : ∀ y : F, ‖algebraMap F K y‖ = ‖y‖ := fun y => spectralNorm_extends y
  change ‖t‖ ≤ 1 at ht1
  change ∀ x : K, x ≠ 0 → ∃ (z : ℤ) (u : K), ‖u‖ = 1 ∧ x = t ^ z * u at hz
  change ∀ r : K, ‖r‖ ≤ 1 → ∃ u : K, ‖u‖ ≤ 1 ∧
      u * (r ^ 2 - algebraMap F K b * r - algebraMap F K a) = 1 at k1
  have hb : ‖algebraMap F K b‖ ≤ 1 := by rw [ext]; exact h.2.1
  have ha : ‖algebraMap F K a‖ ≤ 1 := by rw [ext]; exact h.1
  have key : ∀ r : K, ‖r‖ ≤ 1 → ‖r ^ 2 - algebraMap F K b * r - algebraMap F K a‖ = 1 := fun r hr => by
    obtain ⟨u, hu, e⟩ := k1 r hr
    have hP1 : ‖r ^ 2 - algebraMap F K b * r - algebraMap F K a‖ ≤ 1 :=
      norm_sub_le_one₂ (norm_sub_le_one₂ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr) (nmul hb hr)) ha
    have h3 := congrArg norm e
    rw [norm_mul, norm_one] at h3
    nlinarith [norm_nonneg u, norm_nonneg (r ^ 2 - algebraMap F K b * r - algebraMap F K a),
      mul_nonneg (sub_nonneg.2 hu) (norm_nonneg (r ^ 2 - algebraMap F K b * r - algebraMap F K a))]
  have hval : ∀ x : K, x ≠ 0 → ∃ z : ℤ, ‖x‖ = ‖t‖ ^ z := fun x hx => by
    obtain ⟨z, u, hu, rfl⟩ := hz x hx
    exact ⟨z, by rw [norm_mul, hu, mul_one, norm_zpow]⟩
  have h0 : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have h1 : ‖t‖ < 1 := by
    refine lt_of_le_of_ne ht1 fun e1 => ?_
    have hp : algebraMap F K ϖ ≠ 0 := fun e2 => hl.ne ((map_eq_zero _).1 e2)
    obtain ⟨z, hz'⟩ := hval _ hp
    rw [ext, e1, one_zpow] at hz'
    exact absurd hz' hl.lt.ne
  rw [QuadraticAlgebra.norm_def] at hw hw'
  obtain ⟨c, hc0, hc⟩ := nrm_sq_abs ha hb key _ _ hw
  obtain ⟨c', hc0', hc'⟩ := nrm_sq_abs ha hb key _ _ hw'
  obtain ⟨m, hm⟩ := hval c hc0
  obtain ⟨m', hm'⟩ := hval c' hc0'
  apply no_sq_abs h0 h1 hm hm'
  rw [← hc, ← hc', ← norm_mul, ← QuadraticAlgebra.norm_def, ← QuadraticAlgebra.norm_def, e]
end fld
end UnitaryTraceFormula.Fl.NormClassesAtFactor
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl

theorem arS : ArS := by
  intro F _ q ϖ a b A _ _ lam ψ hW hA hr t
  obtain ⟨hF, hq, hfd, hred, hnd, hψ⟩ := hW
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field A := hA.toField
  obtain ⟨r, hr⟩ := hr
  exact UnitaryTraceFormula.Fl.QuadraticNormArithmetic.even_val_norm_of_root hF hq hr t

theorem quadraticValueIsUnit_holds : QuadraticValueIsUnit := by
  intro F _ q ϖ a b A _ _ lam ψ hW hA hr x hx
  obtain ⟨hF, hq, hfd, hred, hnd, hψ⟩ := hW
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field A := hA.toField
  exact UnitaryTraceFormula.Fl.QuadraticNormArithmetic.quadratic_value_isUnit hF hq (fun r e => hr ⟨r, e⟩) hx

theorem unitIsNorm_holds : UnitIsNorm := by
  intro F _ q ϖ a b A _ _ lam ψ hW hA hr u hu
  obtain ⟨hF, hq, hfd, hred, hnd, hψ⟩ := hW
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field A := hA.toField
  exact UnitaryTraceFormula.Fl.QuadraticNormArithmetic.exists_norm_eq_of_spectralNorm hF hq (UnitaryTraceFormula.Fl.QuadraticNormArithmetic.spectralNorm_of_mem_OAu hu)

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
