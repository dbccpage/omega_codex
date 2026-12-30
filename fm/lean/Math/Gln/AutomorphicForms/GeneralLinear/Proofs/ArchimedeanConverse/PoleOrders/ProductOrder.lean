import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.UnramifiedAdditiveCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.VanishingOrderOfProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

theorem tensor_add_right₂ (a x y : Multiset ℂ) : ten a (x + y) = ten a x + ten a y := by
  unfold ten; simp only [Multiset.map_add, Multiset.bind_add]
theorem multisetTensor_zero_right (a : Multiset ℂ) : ten a 0 = 0 := by
  unfold ten; simp
theorem multisetTensor_finset_sum {ι : Type} (s : Finset ι) (a : Multiset ℂ) (b : ι → Multiset ℂ) : ten a (∑ i ∈ s, b i) = ∑ i ∈ s, ten a (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [multisetTensor_zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tensor_add_right₂, ih]
theorem tensor_assoc₄ (a b c : Multiset ℂ) : ten (ten a b) c = ten a (ten b c) := by
  unfold ten
  simp only [Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_assoc]
theorem multisetTensor_add_left (a a' b : Multiset ℂ) : ten (a + a') b = ten a b + ten a' b := by
  simp [ten, Multiset.add_bind]
theorem multisetTensor_map_mul_left (a b : Multiset ℂ) (s : ℂ) : ten (a.map (· * s)) b = (ten a b).map (· * s) := by
  simp only [ten, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  congr 1; funext z; congr 1; funext y; ring
theorem eul_sum {ι : Type} (s : Finset ι) (m : ι → Multiset ℂ) (x : ℂ) : eulerFactorPolynomial (∑ i ∈ s, m i) x = ∏ i ∈ s, eulerFactorPolynomial (m i) x := by
  induction s using Finset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    simp [eulerFactorPolynomial, Multiset.map_add, Multiset.prod_add]

theorem ten_add_map_mul_eq_sum {ι : Type} [Fintype ι] (a d e : Multiset ℂ) (t : ℂ) (b : ι → Multiset ℂ) (h : ten d e = ∑ i, b i) :
    ten (ten a d + (ten a d).map (· * t)) e = ∑ i, ten (a + a.map (· * t)) (b i) := by
  rw [← multisetTensor_finset_sum, ← h, ← multisetTensor_map_mul_left, ← multisetTensor_add_left, tensor_assoc₄]

theorem tR_add_left (a a' b : Multiset (ℤ × ℂ)) : tR (a + a') b = tR a b + tR a' b := by
  simp [tR, Multiset.add_bind]
theorem tR_add_right (a x y : Multiset (ℤ × ℂ)) : tR a (x + y) = tR a x + tR a y := by
  unfold tR; simp only [Multiset.map_add, Multiset.bind_add]
theorem tR_sum_left {ι : Type} (s : Finset ι) (a : ι → Multiset (ℤ × ℂ)) (b : Multiset (ℤ × ℂ)) : tR (∑ i ∈ s, a i) b = ∑ i ∈ s, tR (a i) b := by
  induction s using Finset.induction_on with
  | empty => simp [tR]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tR_add_left, ih]
theorem tR_sum_right {ι : Type} (s : Finset ι) (a : Multiset (ℤ × ℂ)) (b : ι → Multiset (ℤ × ℂ)) : tR a (∑ i ∈ s, b i) = ∑ i ∈ s, tR a (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [tR]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tR_add_right, ih]
theorem mem_tR {a b : Multiset (ℤ × ℂ)} {x : ℤ × ℂ} : x ∈ tR a b ↔ ∃ y ∈ a, ∃ z ∈ b, y + z = x := by
  simp [tR]

theorem euler_prod {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) {ι : Type} [Fintype ι] (γ : ι → Sys k) (L : ι → ℂ → ℂ)
    (h : ∀ i, IsEuler S (fun w => eulerFactorPolynomial (γ i w)) (L i)) : IsEuler S (fun w => eulerFactorPolynomial (∑ i, γ i w)) fun z => ∏ i, L i z := by
  intro s hs
  have := hasProd_prod (s := Finset.univ) fun i _ => h i s hs
  simpa only [eul_sum, Finset.prod_inv_distrib] using this

theorem order_prod {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ) (h : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w => ∏ i ∈ s, f i w) z ∧ analyticOrderAt (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, analyticOrderAt (f i) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact ⟨analyticAt_const, (analyticAt_const.analyticOrderAt_eq_zero).2 one_ne_zero⟩
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hi' := h i (Finset.mem_insert_self _ _)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    refine ⟨hi'.mul h1, ?_⟩
    rw [← h2]
    exact analyticOrderAt_mul hi' h1

end GeneralLinearForms.Proofs₂.VanishingOrderOfProducts
