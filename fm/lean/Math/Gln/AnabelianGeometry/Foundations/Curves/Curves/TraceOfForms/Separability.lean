import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.RegularAtZero

namespace PadicSections
namespace V

open B Polynomial

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_derivation_of_differential_ne_zero (h1 : Module.finrank F (KaehlerDifferential k F) = 1) {x : F}
    (hx : O.dd (k := k) x ≠ 0) :
    ∃ D : Derivation k F F, D x = 1 ∧ ∀ y : F, O.dd (k := k) y = D y • O.dd (k := k) x := by
  have hall : ∀ w : KaehlerDifferential k F, ∃ c : F, c • O.dd (k := k) x = w :=
    (finrank_eq_one_iff_of_nonzero' _ hx).1 h1
  have huniq : ∀ c c' : F, c • O.dd (k := k) x = c' • O.dd (k := k) x → c = c' :=
    fun c c' h => smul_left_injective F hx h
  choose L hL using hall
  let Lm : KaehlerDifferential k F →ₗ[F] F :=
    { toFun := L
      map_add' := fun w w' => huniq _ _ (by rw [add_smul, hL, hL, hL])
      map_smul' := fun c w => huniq _ _ (by rw [hL, smul_eq_mul, mul_smul, hL]; rfl) }
  refine ⟨Lm.compDer (KaehlerDifferential.D k F), ?_, fun y => ?_⟩
  · show L (KaehlerDifferential.D k F x) = 1
    exact huniq _ _ (by rw [hL, one_smul])
  · show KaehlerDifferential.D k F y = L (KaehlerDifferential.D k F y) • O.dd (k := k) x
    rw [hL]

theorem derivation_regular_at_zero {x : F} (D : Derivation k F F) (hD : D x = 1) {a : F}
    (ha : IsRegularFunctionAtZero (k := k) x a) : IsRegularFunctionAtZero (k := k) x (D a) := by
  obtain ⟨p, q, hq, h⟩ := ha
  refine ⟨q * derivative p - derivative q * p, q ^ 2, by simp [hq], ?_⟩
  have h1 := congrArg D h
  rw [Derivation.leibniz, Derivation.map_aeval, Derivation.map_aeval, hD] at h1
  simp only [smul_eq_mul, mul_one] at h1
  simp only [map_sub, map_mul, map_pow]
  rw [← h]
  linear_combination (aeval x q) * h1

theorem separable_of_differential_ne_zero (h1 : Module.finrank F (KaehlerDifferential k F) = 1) {x : F}
    (hx : O.dd (k := k) x ≠ 0) [FiniteDimensional (IntermediateField.adjoin k {x}) F] :
    Algebra.IsSeparable (IntermediateField.adjoin k {x}) F := by
  set K := IntermediateField.adjoin k {x}
  have hall : ∀ w : KaehlerDifferential k F, ∃ c : F, c • O.dd (k := k) x = w :=
    (finrank_eq_one_iff_of_nonzero' _ hx).1 h1
  have : Algebra.FormallyUnramified K F := by
    refine ⟨⟨fun w w' => ?_⟩⟩
    suffices h : ∀ w : KaehlerDifferential K F, w = 0 by rw [h w, h w']
    intro w
    obtain ⟨w0, rfl⟩ := KaehlerDifferential.map_surjective k K F w
    obtain ⟨c, rfl⟩ := hall w0
    rw [map_smul]
    have : KaehlerDifferential.map k K F F (O.dd (k := k) x) = 0 := by
      show KaehlerDifferential.map k K F F (KaehlerDifferential.D k F x) = 0
      rw [KaehlerDifferential.map_D]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      exact (KaehlerDifferential.D K F).map_algebraMap (⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ : K)
    rw [this, smul_zero]
  exact Algebra.FormallyUnramified.isSeparable K F

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem algebraAdjoin_eq_top_of_fieldAdjoin_eq_top {θ : F} (hint : IsIntegral K θ) (hθ : IntermediateField.adjoin K {θ} = ⊤) :
    Algebra.adjoin K {θ} = ⊤ := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hθ,
    IntermediateField.top_toSubalgebra]

theorem powerBasis_repr_sum_mul_pow [FiniteDimensional K F] (pb : PowerBasis K F) {θ : F} (hg : pb.gen = θ)
    (a : ℕ → K) (i : Fin pb.dim) :
    pb.basis.repr (∑ j ∈ Finset.range (Module.finrank K F), algebraMap K F (a j) * θ ^ j) i =
      a i := by
  have : ∑ j ∈ Finset.range (Module.finrank K F), algebraMap K F (a j) * θ ^ j =
      pb.basis.equivFun.symm (fun i => a i) := by
    rw [Module.Basis.equivFun_symm_apply, pb.finrank, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.coe_basis, hg, Algebra.smul_def]
  rw [this, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem coeff_eq_of_sum_mul_pow_eq [FiniteDimensional K F] {θ : F} (hθ : IntermediateField.adjoin K {θ} = ⊤)
    (a b : ℕ → K)
    (h : ∑ j ∈ Finset.range (Module.finrank K F), algebraMap K F (a j) * θ ^ j =
      ∑ j ∈ Finset.range (Module.finrank K F), algebraMap K F (b j) * θ ^ j) :
    ∀ j < Module.finrank K F, a j = b j := by
  intro j hj
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  set pb := PowerBasis.ofAdjoinEqTop hint (algebraAdjoin_eq_top_of_fieldAdjoin_eq_top hint hθ)
  have hg : pb.gen = θ := PowerBasis.ofAdjoinEqTop_gen _ _
  have hj' : j < pb.dim := by rw [← pb.finrank]; exact hj
  have ha := powerBasis_repr_sum_mul_pow pb hg a ⟨j, hj'⟩
  have hb := powerBasis_repr_sum_mul_pow pb hg b ⟨j, hj'⟩
  rw [h] at ha
  exact ha.symm.trans hb

theorem euler_trace_div_derivative_eq_coeff [FiniteDimensional K F] [Algebra.IsSeparable K F] {θ : F}
    (hθ : IntermediateField.adjoin K {θ} = ⊤) (a : ℕ → K) :
    Algebra.trace K F ((∑ j ∈ Finset.range (Module.finrank K F), algebraMap K F (a j) * θ ^ j) /
      aeval θ (derivative (minpoly K θ))) = a (Module.finrank K F - 1) := by
  classical
  have hint : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  set pb := PowerBasis.ofAdjoinEqTop hint (algebraAdjoin_eq_top_of_fieldAdjoin_eq_top hint hθ)
  have hg : pb.gen = θ := PowerBasis.ofAdjoinEqTop_gen _ _
  have hd : 0 < pb.dim := pb.dim_pos
  set i : Fin pb.dim := ⟨pb.dim - 1, by omega⟩
  have hdual : pb.basis.traceDual i = 1 / aeval θ (derivative (minpoly K θ)) := by
    rw [Module.Basis.traceDual_powerBasis_eq, hg]
    congr 1
    have hdeg : (minpolyDiv K θ).natDegree = pb.dim - 1 := by
      rw [natDegree_minpolyDiv, ← hg, pb.natDegree_minpoly]
    rw [show ((i : ℕ)) = (minpolyDiv K θ).natDegree from hdeg.symm]
    exact (minpolyDiv_monic hint).coeff_natDegree
  set y := ∑ j ∈ Finset.range (Module.finrank K F), algebraMap K F (a j) * θ ^ j
  have key : Algebra.trace K F (y * pb.basis.traceDual i) = pb.basis.repr y i := by
    conv_rhs => rw [← Module.Basis.traceDual_traceDual pb.basis]
    rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  rw [div_eq_mul_one_div, ← hdual, key, powerBasis_repr_sum_mul_pow pb hg a i, pb.finrank]

end

end V
end PadicSections
