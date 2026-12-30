import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OriginValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Derivations

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable {R S I : Type} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I] {h : ℕ}
theorem mem_of_map_dotProduct_eq_zero (f : R →+* S) {ρ : I → R} {i} (u : IsUnit (f (ρ i))) (N : Submodule S (I → S)) (H : ∀ y, ρ ⬝ᵥ y = 0 → f ∘ y ∈ N) {z} (o : (f ∘ ρ) ⬝ᵥ z = 0) : z ∈ N := by
  refine (N.smul_mem_iff_of_isUnit u).1 (Set.mem_of_eq_of_mem (funext fun a => ?_) (N.sum_mem (t := .univ) fun b _ => N.smul_mem (z b) (H (Pi.single b (ρ i) - Pi.single i (ρ b)) (by simp [mul_comm]))))
  have : ∑ b, z b * f (ρ b) = 0 := (dotProduct_comm _ _).trans o
  by_cases e : a = i <;> simp [Pi.single_apply, apply_ite f, mul_sub, e, this, mul_comm]
def mv (ξ : Fin h ⊕ Fin h → R) : Fin h ⊕ Fin h → R := Sum.elim (-ξ ∘ .inr) (ξ ∘ .inl)
theorem mu_eq_dotProduct (ξ z : Fin h ⊕ Fin h → R) : mu ξ z = mv ξ ⬝ᵥ z := by simp [mu, mv, dotProduct, sub_eq_neg_add, Finset.sum_add_distrib]
theorem map_comp_mv (f : R →+* S) (ξ : Fin h ⊕ Fin h → R) : f ∘ mv ξ = mv (f ∘ ξ) := funext fun a => by cases a <;> simp [mv]
theorem mem_of_mu_map_eq_zero_of_isUnit (f : R →+* S) {ξ : Fin h ⊕ Fin h → R} {i} (u : IsUnit (f (ξ i))) (N : Submodule S _) (H : ∀ y, mu ξ y = 0 → f ∘ y ∈ N) {z} (o : mu (f ∘ ξ) z = 0) : z ∈ N :=
  mem_of_map_dotProduct_eq_zero f (ρ := mv ξ) (i := i.swap) (by cases i <;> simpa [mv] using u) N (fun y a => H y ((mu_eq_dotProduct ..).trans a)) (by rwa [map_comp_mv, ← mu_eq_dotProduct])
def MultiplesModulo (x : S) (ξ : I → S) : Submodule S (I → S) := ⟨⟨⟨{e | ∃ c, ∀ a, x ∣ e a - c * ξ a}, fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun i => by convert (a i).add (b i) using 1; simp; ring⟩⟩, 0, by simp⟩,
  fun t _ ⟨c, a⟩ => ⟨t * c, fun i => by convert (a i).mul_left t using 1; simp; ring⟩⟩
omit [Fintype I] [DecidableEq I] in
theorem mem_multiplesModulo_of_dvd_minors {x : S} {ξ e : I → S} {i} (u : IsUnit (ξ i)) (H : ∀ a, x ∣ e a * ξ i - e i * ξ a) : e ∈ MultiplesModulo x ξ := u.exists_right_inv.elim fun c o => ⟨e i * c, fun a => by
  convert (H a).mul_right c using 1; linear_combination (-e a) * o⟩
omit [DecidableEq I] in
theorem mulVec_mem_Nx {J : Type} {x : S} {ξ e : I → S} (T : Matrix J I S) (H : e ∈ MultiplesModulo x ξ) : T *ᵥ e ∈ MultiplesModulo x (T *ᵥ ξ) := H.imp fun c o a => by
  convert Finset.dvd_sum (s := .univ) fun b _ => (o b).mul_left (T a b) using 1
  simp [mulVec, dotProduct, mul_sub, Finset.mul_sum, mul_left_comm]
theorem mp_Dv_zero (j : R →+* S) (f : PolynomialPowerSeries R) : mp j (WeightedDerivative 0 f) = WeightedDerivative 0 (mp j f) := by ext1 n; simp [mp, WeightedDerivative, Polynomial.derivative_map]
def dv (R : Type) [CommRing R] : PolynomialPowerSeries R →+ PolynomialPowerSeries R := .mk' (X * WeightedDerivative 0 ·) fun a b => by rw [← mul_add]; congr 1; ext1; simp [WeightedDerivative]
omit [DecidableEq I] in
theorem dv_comp_mulVec {J : Type} (T : Matrix J I (PolynomialPowerSeries R)) (y) : dv R ∘ (T *ᵥ y) = T.map (dv R) *ᵥ y + T *ᵥ (dv R ∘ y) := funext fun a => by
  simp only [Function.comp, mulVec, dotProduct, map_sum, Pi.add_apply, ← Finset.sum_add_distrib, map_apply]
  exact Finset.sum_congr rfl fun b _ => by simp only [dv, AddMonoidHom.mk'_apply, Dv_mul₂]; ring
end
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {h r : ℕ}
abbrev ww (k : Type) [Field k] : PolynomialPowerSeries k⟦X⟧ := C (.C X)
theorem X_smul_add_smul_derivation_eq_sub_mulVec (P : GeneratorValueData k h) (z) : (X : PolynomialPowerSeries k⟦X⟧) • P.th 0 z + ww k • P.de 0 z = dv _ ∘ z - ((X : PolynomialPowerSeries k⟦X⟧) • P.A + ww k • P.B) *ᵥ z := funext fun a => by
  simp [GeneratorValueData.th, GeneratorValueData.de, D0, dv, add_mulVec, smul_mulVec]; ring
theorem isUnit_of_cf_ne_zero_of_cf_succ_eq_zero {f : PolynomialPowerSeries k⟦X⟧} (a : cf 0 0 0 f ≠ 0) (b : ∀ i m, cf i (m + 1) 0 f = 0) : IsUnit f := by
  rw [isUnit_iff_constantCoeff, Polynomial.eq_C_of_natDegree_eq_zero (p := constantCoeff f) (Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 ((Polynomial.degree_le_iff_coeff_zero _ _).2 fun m o => ?_)), Polynomial.isUnit_C, isUnit_iff_constantCoeff]
  · simpa [cf] using a
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.cast_pos.1 o).ne'
  exact PowerSeries.ext fun i => by simpa [cf] using b i m
theorem weight_eq_of_D0_eigenvector [CharZero k] {β c : k} {f : PolynomialPowerSeries k⟦X⟧} {j} (e : ∀ i m, cf i m j (D0 (-1) β f) = c * cf i m j f) {i m} (n : cf i m j f ≠ 0) : j * β - i = c ∧ m = 0 := by
  have a : j * β - i = c := by_contra fun a => n (Nat.decreasingInduction' (P := fun m => cf i m j f = 0) (n := m + (coeff j f).natDegree + 1) (fun m _ _ z => by
    have := e i m
    rw [cf_D0₂, z] at this
    exact (mul_eq_zero.1 (show (j * β - i - c) * _ = 0 by linear_combination this)).resolve_left (sub_ne_zero.2 a)) (by omega) (by rw [cf, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]))
  refine ⟨a, by_contra fun b => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b
  have := e i m
  rw [cf_D0₂, ← a] at this
  exact mul_ne_zero (Nat.cast_add_one_ne_zero m) n (by linear_combination this)
theorem operator_mulVec_eigenbasis_eq (P : GeneratorValueData k h) (β : k) {g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)} {μ : _ → k} (H : ∀ b, P.th β (g · b) = μ b • (g · b)) (y) : P.th β (g *ᵥ y) = g *ᵥ fun b => D0 (-1) β (y b) + μ b • y b := funext fun a => by
  have : ∀ b, a0 (-1) β (g a b) = μ b • g a b + (P.A * g) a b := fun b => eq_add_of_sub_eq (congrFun (H b) a)
  show a0 (-1) β _ - _ = _
  simp only [mulVec_mulVec]
  simp only [mulVec, dotProduct, map_sum, a0_mul₂, this, ← Finset.sum_sub_distrib, ← a0_eq_D0, Algebra.smul_def]
  exact Finset.sum_congr rfl fun b _ => by ring
theorem exists_weight_eq_add_succ_of_entry_ne_zero {I : Type} {μ : I → k} {B : Matrix I I (PolynomialPowerSeries k⟦X⟧)} (H : IsMatrixOfWeight 0 1 μ μ B) {a b} (n : B a b ≠ 0) : ∃ i : ℕ, μ a = μ b + 1 + i := by_contra fun c => n (polynomialPowerSeries_ext_cf fun i m j => by_contra fun d =>
  c ⟨i, by linear_combination H a b i m j (by simpa [cf] using d)⟩)
end ProPGrothendieck.SO.F
