import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.CharacterDataExistence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SwanRationality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Frobenius
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

open Filter Complex DirichletCharacter
open Automorphic (IsChar)
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.Local
namespace DirichletCharacterData
variable {M : ℕ} [NeZero M] {ψ : DirichletCharacter ℂ M}

theorem gamma (ψ : DirichletCharacter ℂ M) (s : ℂ) : ψ.gammaFactor s = Gammaℝ (s + (1 - ψ (-1)) / 2) := by
  rcases ψ.even_or_odd with h | h
  · rw [h.gammaFactor_def, show ψ (-1) = 1 from h]; simp
  · rw [h.gammaFactor_def, show ψ (-1) = -1 from h]; norm_num

theorem shift (ψ : DirichletCharacter ℂ M) : (1 - ψ (-1)) / 2 = 0 ∨ (1 - ψ (-1)) / 2 = 1 := by
  rcases ψ.even_or_odd with h | h
  · left; rw [show ψ (-1) = 1 from h]; simp
  · right; rw [show ψ (-1) = -1 from h]; norm_num

theorem gamma_ne (ψ : DirichletCharacter ℂ M) {s : ℂ} (h : 1 < s.re) : ψ.gammaFactor s ≠ 0 := by
  rw [gamma]
  refine Gammaℝ_ne_zero_of_re_pos ?_
  rcases shift ψ with e | e <;> rw [e] <;> simp <;> linarith

theorem euler (ψ : DirichletCharacter ℂ M) {s : ℂ} (h : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - ψ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹) (ψ.completedLFunction s / ψ.gammaFactor s) := by
  rw [← LFunction_eq_completed_div_gammaFactor ψ s (.inl fun e => by simp [e] at h; linarith), LFunction_eq_LSeries ψ h]
  exact ψ.LSeries_eulerProduct_hasProd h

theorem conj_nat (n : ℕ) (s : ℂ) : conj ((n : ℂ) ^ s) = (n : ℂ) ^ conj s := by
  rw [cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_pos.ne)]; simp

theorem conj_eq (h : ψ ≠ 1) (s : ℂ) : ψ⁻¹.completedLFunction s = conj (ψ.completedLFunction (conj s)) := by
  have c (x : ℂ) : conj (Gammaℝ x) = Gammaℝ (conj x) := by
    rw [Gammaℝ, Gammaℝ, map_mul, ← Gamma_conj, cpow_def_of_ne_zero (by simp), cpow_def_of_ne_zero (by simp), ← ofReal_log Real.pi_pos.le, ← exp_conj]; simp [map_ofNat]
  have st (a : ZMod M) : conj (ψ a) = ψ⁻¹ a := MulChar.star_apply' ψ a
  have d : Differentiable ℂ (conj ∘ ψ.completedLFunction ∘ conj) := fun z => by
    simpa using (differentiable_completedLFunction h (conj z)).conj_conj
  have e : ψ⁻¹.completedLFunction =ᶠ[𝓝 2] conj ∘ ψ.completedLFunction ∘ conj := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show (1 : ℝ) < re 2 by simp)] with z (hz : 1 < z.re)
    have u := (euler ψ (s := conj z) (by simpa)).map (starRingEnd ℂ) continuous_conj
    have g : conj (ψ.gammaFactor (conj z)) = ψ⁻¹.gammaFactor z := by rw [gamma, gamma, c, ← st]; simp [map_ofNat]
    have := (euler ψ⁻¹ hz).unique (by convert u using 1; funext p; simp [st, conj_nat])
    rw [map_div₀, g] at this
    exact (div_left_inj' (gamma_ne _ hz)).1 this
  exact congrFun (((differentiable_completedLFunction (inv_ne_one.2 h)).differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (d.differentiableOn.analyticOnNhd isOpen_univ) e) s

theorem eqn (hM : 1 < M) (h : ψ.IsPrimitive) : HasRationalFunctionalEquation (fun l => if (l : ℕ) ∣ M then 0 else {ψ (l : ℕ)}) {(1 - ψ (-1)) / 2} M ψ.rootNumber := by
  have n1 : ψ ≠ 1 := by rintro rfl; rw [isPrimitive_def, conductor_one] at h; omega
  have M0 : (M : ℂ) ≠ 0 := NeZero.ne _
  let Λ (s : ℂ) := (M : ℂ) ^ (s / 2) * ψ.completedLFunction s
  have f (s : ℂ) : Λ s = ψ.rootNumber * conj (Λ (1 - conj s)) := by
    have := h.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel, conj_eq n1] at this
    simp only [Λ, map_mul, conj_nat]
    rw [this, ← mul_assoc, ← mul_assoc, ← cpow_add _ _ M0, show s / 2 + (1 - s - 1 / 2) = conj ((1 - conj s) / 2) by simp [map_ofNat]; ring]
    simp only [map_sub, map_one]; ring
  refine ⟨⟨1, fun l => ?_⟩, ?_, by positivity, ?_, 0, Λ, (by fun_prop (disch := simp [M0]) : Differentiable ℂ fun s : ℂ => (M : ℂ) ^ (s / 2)).mul (differentiable_completedLFunction n1), f, fun s hs => ?_⟩
  · split_ifs with d
    · simp
    · have := (ψ.unit_norm_eq_one (ZMod.unitOfCoprime l (l.2.coprime_iff_not_dvd.2 d)))
      rw [ZMod.coe_unitOfCoprime] at this
      simpa [this] using fun e => by simp [e] at this
  · rcases shift ψ with e | e <;> simp [e]
  · have t : 1 < re 2 := by simp
    have z : ‖Λ 2‖ ≠ 0 := norm_ne_zero_iff.2 (mul_ne_zero (by simp [M0]) fun e => by
      have := LFunction_eq_completed_div_gammaFactor ψ 2 (.inl two_ne_zero)
      rw [e, zero_div, LFunction_eq_LSeries ψ t] at this
      exact ψ.LSeries_ne_zero_of_one_lt_re t this)
    have x := congrArg norm (f 2)
    rw [f (1 - conj 2)] at x
    simp only [norm_mul, norm_conj, map_sub, map_one, conj_conj, sub_sub_cancel, ← mul_assoc] at x
    nlinarith [mul_right_cancel₀ z ((one_mul _).trans x), norm_nonneg ψ.rootNumber]
  · convert euler ψ (one_lt_two.trans hs) using 1
    · funext l
      split_ifs with d
      · have : ψ (l : ℕ) = 0 := ψ.map_nonunit fun u => l.2.coprime_iff_not_dvd.1 ((ZMod.isUnit_iff_coprime _ _).1 u) d
        simp [SatakeSystemBackground.eulerFactorPolynomial, this]
      · simp [SatakeSystemBackground.eulerFactorPolynomial]
    · have : (M : ℂ) ^ (s / 2) ≠ 0 := by simp [M0]
      simp only [Λ, gamma, SelbergMembership.ig]
      simp
      field_simp

end DirichletCharacterData

theorem s_dir (B : Base) : St_semi → St_dir B := fun semi M ψ hM h => by
  have : NeZero M := ⟨by omega⟩
  have deg := fun (p : Nat.Primes) (n : ℕ) => QuaternionForms.Weil.Numbers.hasDegree_weilElementsOfDegree (j := n) (B.e p) M
  have op := (GaussianFoundations.Motives.Conductors.exists_cyclotomic M).choose_spec.1
  generalize (GaussianFoundations.Motives.Conductors.exists_cyclotomic M).choose = c at deg op
  have lc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq _).2 fun σ => by
    filter_upwards [(op.preimage (continuous_const_mul σ⁻¹)).mem_nhds (show σ⁻¹ * σ ∈ c.ker by simp)] with τ (hτ : c (σ⁻¹ * τ) = 1)
    rw [map_mul, map_inv, inv_mul_eq_one] at hτ
    exact hτ.symm
  let φ (z : B.Z) : ℂ := ψ (c (B.gal z))
  have hφ : IsChar 1 φ := Automorphic.isChar_one_iff.2 ⟨(lc.comp fun u : (ZMod M)ˣ => ψ u).continuous.comp B.gal.continuous, fun z => ψ.unit_norm_eq_one _, fun a b => by simp [φ]⟩
  have loc (p) : IsChar 1 (φ ∘ B.j p) := hφ.comp (B.j p).toMonoidHom (B.j p).continuous
  obtain ⟨β, μ, a, ε, D⟩ := B.exists_data hφ
  have E := DirichletCharacterData.eqn hM h
  obtain ⟨e1, rfl, e3, -⟩ := eqnApi.uniq D.2.1 E (by
    have : ∀ᶠ p : Nat.Primes in cofinite, ¬(p : ℕ) ∣ M :=
      ((Set.finite_le_nat M).preimage Subtype.val_injective.injOn).subset fun p hp => Nat.le_of_dvd (by omega) (not_not.1 hp)
    filter_upwards [this] with p d
    have cop := p.2.coprime_iff_not_dvd.2 d
    have n := ψ.unit_norm_eq_one (ZMod.unitOfCoprime p cop)
    rw [ZMod.coe_unitOfCoprime] at n
    rw [if_neg d]
    refine ((s_mass s_codim p 1 _ _ (loc p) (D.2.2.2 p).1).1 _ ((semi p 1 _ _ (loc p)).1.1 ⟨fun z hz => ⟨0, by simp [Multiset.mem_singleton.1 hz, n]⟩, fun g k hg => ?_⟩).1).symm
    have := deg p k cop _ (Group.subset_conjugatesOfSet ⟨g.1, hg, rfl⟩)
    simp [φ, B.usual, this, sp, n, QuaternionForms.spinChar_zero])
  have e4 (p : Nat.Primes) : a p = M.factorization p := seven B hφ D e3 p p.2
  have e5 (p : Nat.Primes) : β p = _ := congrFun e1 p
  refine ⟨φ, ε, hφ, fun t => ?_, ?_⟩
  · have k : (Nat.card (ZMod M)ˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    simp only [φ]
    rw [← mul_div_cancel₀ t k, B.Z.real_nat_mul, map_pow, map_pow, pow_card_eq_one', map_one, map_one]
  · simpa only [Base.Data, e4, e5] using D

end GeneralLinearForms.ClassicalNewforms
