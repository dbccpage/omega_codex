import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.ShintaniRecursion

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.BorelVectorSpherical₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.SpinorDefinitions

theorem prod_zpow' {ι : Type} (s : Finset ι) {Q : ℂ} (hQ : Q ≠ 0) (f : ι → ℤ) :
    ∏ j ∈ s, Q ^ f j = Q ^ ∑ j ∈ s, f j := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hQ]

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def wt (v : Pl k) (z : Fin n → ℂ) (l : Fin n → ℤ) : ℂ :=
  ∏ i, (z i * (√(q v) : ℂ) ^ (2 * (i.val : ℤ) + 1 - n)) ^ l i

theorem wt_add {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) (hq : 0 < q v) (l m : Fin n → ℤ) :
    wt v z (l + m) = wt v z l * wt v z m := by
  simp only [wt, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => zpow_add₀ (mul_ne_zero (hz i) (zpow_ne_zero _ ?_)) _ _
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'

theorem wt_one (z : Fin n → ℂ) (hq : 0 < q v) (I : Finset (Fin n)) :
    wt v z (fun j => if j ∈ I then 1 else 0) =
      (∏ j ∈ I, z j) * (√(q v) : ℂ) ^ (-twoRhoPairing (fun j : Fin n => if j ∈ I then (1 : ℤ) else 0)) := by
  have hQ : ((√(q v) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
  have e1 : wt v z (fun j => if j ∈ I then 1 else 0) =
      ∏ j ∈ I, (z j * (√(q v) : ℂ) ^ (2 * (j.val : ℤ) + 1 - n)) := by
    rw [wt]
    trans ∏ j, if j ∈ I then (z j * (√(q v) : ℂ) ^ (2 * (j.val : ℤ) + 1 - n)) else 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [e1, Finset.prod_mul_distrib, prod_zpow' _ hQ]
  congr 2
  simp only [twoRhoPairing, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem valuation_eq_exp_neg_order₃ (t : (kv v)ˣ) : Valued.v t.val = WithZero.exp (-od t.val) := by
  rw [od, neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).2 t.ne_zero

theorem diagonal_mem_integralGL_of_valuation_eq_one {u : Fin n → (kv v)ˣ} (h : ∀ i, Valued.v (u i).val = 1) : dg u ∈ KO v n :=
  ShintaniRecursionProof.mem_integralGL_iff_valuation_le.2 fun a b => by
    show Valued.v (diagonal (fun i => ((u i : (kv v)ˣ) : kv v)) a b) ≤ 1 ∧
      Valued.v (diagonal (fun i => (((u i)⁻¹ : (kv v)ˣ) : kv v)) a b) ≤ 1
    by_cases e : a = b
    · subst e
      simp only [diagonal_apply_eq]
      refine ⟨(h a).le, ?_⟩
      rw [Units.val_inv_eq_inv_val, map_inv₀, h a, inv_one]
    · simp [diagonal_apply_ne _ e]

theorem exists_diagonal_eq_uniformiser_zpow_mul_integral {ϖ : (kv v)ˣ} (hϖ : Unif v ϖ) (t : Fin n → (kv v)ˣ) :
    ∃ u : Fin n → (kv v)ˣ, dg u ∈ KO v n ∧ dg t = dg (fun j => ϖ ^ od (t j).val) * dg u := by
  refine ⟨fun j => ϖ ^ (-od (t j).val) * t j, diagonal_mem_integralGL_of_valuation_eq_one fun j => ?_, ?_⟩
  · rw [Units.val_mul, map_mul, ShintaniRecursionProof.v_zpow hϖ, valuation_eq_exp_neg_order₃, ← WithZero.exp_add, neg_neg, add_neg_cancel,
      WithZero.exp_zero]
  · rw [← ShintaniRecursionProof.diagonalUnits_mul₆]
    congr 1
    funext j
    simp [_root_.zpow_neg]

def om (hiwa : LocalIwasawaDecomposition₃) {ϖ : (kv v)ˣ} (hϖ : Unif v ϖ) (z : Fin n → ℂ) (g : GL (Fin n) (kv v)) : ℂ :=
  wt v z (hiwa k v n ϖ hϖ g).exists.choose

theorem borelVector_iwasawa_eq_weight (hiwa : LocalIwasawaDecomposition₃) {ϖ : (kv v)ˣ} (hϖ : Unif v ϖ) (z : Fin n → ℂ) {y x : GL (Fin n) (kv v)}
    (l : Fin n → ℤ) (hy : Uni y) (hx : x ∈ KO v n) : om hiwa hϖ z (y * dg (fun j => ϖ ^ l j) * x) = wt v z l := by
  have h := hiwa k v n ϖ hϖ (y * dg (fun j => ϖ ^ l j) * x)
  unfold om
  rw [h.unique h.exists.choose_spec ⟨y, x, hy, hx, rfl⟩]

theorem Bor_om (hiwa : LocalIwasawaDecomposition₃) {ϖ : (kv v)ˣ} (hϖ : Unif v ϖ) (z : Fin n → ℂ) : IsBorelSphericalVector z (om hiwa hϖ z) := by
  intro y t x hy hx
  obtain ⟨u, hu, e⟩ := exists_diagonal_eq_uniformiser_zpow_mul_integral hϖ t
  have : y * dg t * x = y * dg (fun j => ϖ ^ od (t j).val) * (dg u * x) := by
    rw [e]; simp only [mul_assoc]
  rw [this, borelVector_iwasawa_eq_weight hiwa hϖ z _ hy (mul_mem hu hx)]
  rfl

theorem borelVector_mul_integralGL (hiwa : LocalIwasawaDecomposition₃) {ϖ : (kv v)ˣ} (hϖ : Unif v ϖ) (z : Fin n → ℂ) :
    ∀ x ∈ KO v n, ∀ g, om hiwa hϖ z (g * x) = om hiwa hϖ z g := by
  intro x hx g
  obtain ⟨l, ⟨y, x', hy, hx', rfl⟩, -⟩ := hiwa k v n ϖ hϖ g
  rw [mul_assoc _ x', borelVector_iwasawa_eq_weight hiwa hϖ z l hy (mul_mem hx' hx), borelVector_iwasawa_eq_weight hiwa hϖ z l hy hx']

theorem borelVector_mul_quotient_out (hiwa : LocalIwasawaDecomposition₃) {ϖ : (kv v)ˣ} (hϖ : Unif v ϖ) (z : Fin n → ℂ) (g a : GL (Fin n) (kv v)) :
    om hiwa hϖ z (g * ((a : GL (Fin n) (kv v)) : GL (Fin n) (kv v) ⧸ KO v n).out) = om hiwa hϖ z (g * a) := by
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO v n) a
  rw [hκ, ← mul_assoc, borelVector_mul_integralGL hiwa hϖ z _ κ.2]

end GeneralLinearForms.Proofs₂.BorelVectorSpherical₂
