import Gln.ForMathlib.Modular.Forms.Family
import Gln.ForMathlib.PowerSeries.PolarProduct
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Finset PowerSeries LaurentSeries Function.Periodic
open ZMod (stdAddChar)
open scoped MatrixGroups Manifold Real

namespace Modular

variable {N : ℕ} [NeZero N]

theorem orderAt_mul_of_ne_zero {u f : ℍ → ℂ} (hu : MDiff u) (hf : MDiff f) (ne_zero : ∀ τ, u τ ≠ 0)
    (τ : ℍ) : orderAt (u * f) τ = orderAt f τ := by
  rw [orderAt_mul hu hf, (orderAt_eq_zero_iff hu τ).2 (ne_zero τ), zero_add]

open Derivative Classical in
theorem add_one_le_orderAt {f : QSeriesFunction N} {τ : ℍ} (zero : f τ = 0) {μ : ℕ}
    (le_deriv : μ ≤ orderAt f.deriv τ) : μ + 1 ≤ orderAt f τ := by
  have analytic : AnalyticAt ℂ (f ∘ ofComplex) τ := analyticAt_ofComplex f.mdifferentiable τ
  let c : ℂ := N * (2 * π * Complex.I)⁻¹
  have deriv_eq : f.deriv ∘ ofComplex =ᶠ[nhds (τ : ℂ)] (fun _ => c) * deriv (f ∘ ofComplex) := by
    filter_upwards [eventuallyEq_coe_comp_ofComplex τ.im_pos] with z (hz : (ofComplex z : ℂ) = z)
    simp [c, QSeriesFunction.deriv, normalizedDerivOfComplex, hz, mul_assoc]
  have same_order : orderAt f.deriv τ = analyticOrderAt (deriv (f ∘ ofComplex)) τ :=
    (analyticOrderAt_congr deriv_eq).trans
      (by rw [analyticOrderAt_mul analyticAt_const analytic.deriv, analyticOrderAt_eq_zero.2 (.inr (by simp [c, NeZero.ne N])), zero_add])
  exact (analyticOrderAt_deriv_ge_iff analytic (by simpa)).1 (le_deriv.trans_eq same_order)

variable {ι : Type*} [Fintype ι] (M : ℕ) [NeZero M] (P : ℍ)

open Matrix QSeriesFunction in
omit [NeZero M] in
theorem exists_specialization_linear_relations {c : ι → ℂ⸨X⸩} (hc : c ≠ 0) : ∃ v : ι → ℂ, v ≠ 0 ∧
    ∀ h : ι → QSeriesFunction M, ∑ i, c i * (h i).series = 0 → ∑ i, v i * h i P = 0 := by
  classical
  let W : Submodule ℂ (ι → ℂ) :=
    { carrier := {w | ∃ h : ι → QSeriesFunction M, ∑ i, c i * (h i).series = 0 ∧ (h · P) = w}
      add_mem' := fun ⟨h, zero, eq⟩ ⟨h', zero', eq'⟩ =>
        ⟨h + h', by simp [mul_add, sum_add_distrib, *], congr($eq + $eq')⟩
      zero_mem' := ⟨0, by simp, rfl⟩
      smul_mem' := fun z _ ⟨h, zero, eq⟩ =>
        ⟨z • h, by simp [mul_smul_comm, ← smul_sum, zero], congr(z • $eq)⟩ }
  have proper : W ≠ ⊤ := fun top => by
    choose h relation value_eq using fun j : ι => W.eq_top_iff'.1 top (col 1 j)
    let H := (of h)ᵀ
    have det_H : H.det = 0 := by
      rw [← series_eq_zero, RingHom.map_det, ← exists_vecMul_eq_zero_iff]
      exact ⟨c, hc, funext relation⟩
    have one : (value P).mapMatrix H = 1 := ext_col value_eq
    simpa [det_H, one] using (value P).map_det H
  obtain ⟨φ, φ_ne, vanishes⟩ := W.exists_le_ker_of_lt_top proper.lt_top
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℂ ι).surjective φ
  exact ⟨v, by simpa using φ_ne, fun h relation => vanishes ⟨h, relation, rfl⟩⟩

theorem exists_le_orderAt_sum_of_binomial_dvd {c : ι → ℂ⟦X⟧} (hc : c ≠ 0) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ (a d μ : ℕ) (b : ℤ), 0 < a → d ∣ M → ∀ (γ : ι → ℂ⟦X⟧)
    (h : ι → QSeriesFunction N),
      (∀ i, (h i).series = γ i) → (C X ^ d - C (C (stdAddChar (b : ZMod N))) * X ^ a) ^ μ ∣
        ∑ i, map C (c i) * C (γ i) → μ ≤ orderAt (∑ i, v i • h i :)
        (moebiusAct !![a, b; 0, d] P) := by
  let c' (i) : ℂ⸨X⸩ := substXPow M (c i)
  obtain ⟨v, v_ne, solves⟩ := exists_specialization_linear_relations (N * M) P (c := c')
    (by simpa [c', funext_iff, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective] using hc)
  refine ⟨v, v_ne, fun a d μ b ha d_dvd γ h hγ dvd => ?_⟩
  obtain ⟨r, rfl⟩ := exists_eq_mul_left_of_dvd d_dvd
  let z : ℂ := stdAddChar (r * b : ZMod (N * (r * d)))
  have root : stdAddChar (b : ZMod N) = z ^ d := by
    rw [← stdAddChar_natCast_mul (r * d), ← AddChar.map_nsmul_eq_pow]
    exact congrArg _ (by push_cast; ring)
  have ne : r * a ≠ 0 := mul_ne_zero (left_ne_zero_of_mul (NeZero.ne (r * d))) ha.ne'
  rw [root] at dvd
  induction μ generalizing h γ with
  | zero => simp
  | succ μ ih =>
    refine add_one_le_orderAt ?value ?derivative
    case value =>
      let δ (i) : ℂ⟦X⟧ := expand _ ne (rescale z (γ i))
      have expansion (i) :
          HasQExpansion (N * (r * d)) (fun τ => h i (moebiusAct !![a, b; 0, d] τ)) (δ i) :=
        .comp_moebiusAct_upperTriangular (hγ i ▸ (h i).hasQExpansion) ne rfl b
      have formal : ∑ i, expand _ (NeZero.ne (r * d)) (c i) * δ i = 0 :=
        sum_expand_mul_eq_zero_of_binomial_dvd ne _ (dvd_of_mul_left_dvd dvd)
      have relation : ∑ i, c' i * δ i = 0 := by
        simp only [c', substXPow_coe, ← map_mul, ← map_sum, formal, map_zero]
      have vanishes : ∑ i, v i * h i (moebiusAct !![a, b; 0, d] P) = 0 :=
        solves (fun i => (expansion i).toQSeriesFunction) relation
      simpa using vanishes
    case derivative =>
      let θ : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧ := (X : ℂ⟦X⟧) • (d⁄dX : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧)
      have series_eq (i) : (h i).deriv.series = θ (γ i) := by
        simp [θ, hγ, eulerDerivative, LaurentSeries.derivative_coe, -derivative_apply]
      simpa only [map_sum QSeriesFunction.deriv, map_smul QSeriesFunction.deriv] using
        ih _ _ series_eq (pow_dvd_sum_derivation θ dvd)

theorem exists_le_orderAt_of_formal_solution {A : SL(2, ZMod N) → ℤ} {T : SL(2, ZMod N) → ℂ⟦X⟧⟦X⟧}
    (hT : T ≠ 0)
    (mem : ∀ k, ∃ t ∈ regularFunctions N, ∀ g, (t g).series = .single (-A g) 1 * ↑(coeff k (T g))) :
    ∃ f ∈ riemannRochSpace N A, f ≠ 0 ∧ ∀ g (a d μ : ℕ) (b : ℤ),
      0 < a → d ∣ M → (C X ^ d - C (C (stdAddChar (b : ZMod N))) * X ^ a) ^ μ ∣ T g →
        μ ≤ orderAt (f g) (moebiusAct !![a, b; 0, d] P) := by
  let e := Module.finBasis ℂ (riemannRochSpace N A)
  choose γ hγ using fun i g => exists_eq_single_mul_coe ((e i).2.2 g)
  choose t mem t_eq using mem
  let row (k : ℕ) : riemannRochSpace N A := ⟨t k, mem k, fun g =>
    t_eq k g ▸ ((startsWith_single (-A g) 1).mul (startsWith_ofPowerSeries _)).poleOrderLE⟩
  let c (i) : ℂ⟦X⟧ := mk fun k => e.repr (row k) i
  have T_eq (g) : T g = ∑ i, map C (c i) * C (γ i g) := by
    ext k l
    simpa [row, c, hγ, t_eq, HahnSeries.coeff_sum, HahnSeries.coeff_single_mul,
      -Module.Basis.sum_repr]
      using congr((Subtype.val $(e.sum_repr (row k)) g).series.coeff (l - A g)).symm
  obtain ⟨v, v_ne, le_order⟩ := exists_le_orderAt_sum_of_binomial_dvd (N := N) M P (c := c)
    fun zero => hT (funext fun g => by simp [T_eq, zero])
  let f := e.equivFun.symm v
  refine ⟨f, f.2, by simpa [f, -Module.Basis.equivFun_symm_apply], fun g a d μ b ha d_dvd dvd => ?_⟩
  obtain ⟨w, w_ne, hw⟩ : ∃ w : QSeriesFunction N, (∀ τ, w τ ≠ 0) ∧ w.series = .single (A g) 1 :=
    ⟨(hasQExpansion_single _ _).toQSeriesFunction, by simp [zpow_ne_zero, qParam_ne_zero], rfl⟩
  have total : w * f.1 g = ∑ i, v i • (w * (e i).1 g) := by simp [f, mul_sum]
  rw [← orderAt_mul_of_ne_zero w.mdifferentiable (f.1 g).mdifferentiable w_ne, ← map_mul, total]
  have series_eq (i) : (w * (e i).1 g).series = γ i g := by simp [hw, hγ, ← mul_assoc]
  exact le_order a d μ b ha d_dvd _ _ series_eq (T_eq g ▸ dvd)

end Modular
