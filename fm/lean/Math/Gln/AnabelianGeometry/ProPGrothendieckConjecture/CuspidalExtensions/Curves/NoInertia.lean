import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
section
variable {F : Type} [Field F] (w : ValuationSubring F)
def valuationPrincipalUnits : Submonoid F where
  carrier := {x | w.valuation (x - 1) < 1}
  one_mem' := by simp
  mul_mem' {x y} a b := by
    rw [Set.mem_ofPred_eq, show x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) by ring]
    exact w.valuation.map_add_lt (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le a (le_of_lt b)) (w.valuation.map_add_lt a b)
variable {w}
theorem valuation_eq_one_of_mem_principalUnits {x} (h : x ∈ valuationPrincipalUnits w) : w.valuation x = 1 := by simpa using w.valuation.map_one_add_of_lt h
theorem div_mem_valuationPrincipalUnits_iff {x y : F} (h : w.valuation y = 1) : x / y ∈ valuationPrincipalUnits w ↔ w.valuation (x - y) < 1 := by
  show w.valuation _ < 1 ↔ _
  rw [div_sub_one fun e => by simp [e] at h, map_div₀, h, div_one]
theorem zpow_mem_valuationPrincipalUnits {x} (h : x ∈ valuationPrincipalUnits w) (n : ℤ) : x ^ n ∈ valuationPrincipalUnits w := by
  have : x⁻¹ ∈ valuationPrincipalUnits w := one_div x ▸ (div_mem_valuationPrincipalUnits_iff (valuation_eq_one_of_mem_principalUnits h)).2 (w.valuation.map_sub_swap _ _ ▸ h)
  rcases n with n | n
  exacts [by simpa using pow_mem h n, by simpa using pow_mem this (n + 1)]
theorem valuation_map_eq_one_of_ne_zero {B : Type} [Field B] (v : B →+* F) (h : ∀ g, v g ∈ w) {g : B} (n : g ≠ 0) : w.valuation (v g) = 1 :=
  (w.valuation_le_one ⟨_, h g⟩).eq_of_not_lt fun o => n (eq_of_valuation_map_sub_lt_one v h (by simpa using o))
end
variable {k A B F : Type} [Field k] [Field A] [Field B] [Field F] [Algebra k A] [Algebra k B] [Algebra A F] {v : B →+* F} (hv : ∀ c, v (algebraMap k B c) = algebraMap A F (algebraMap k A c))
  {X : ValuationSubring A} (h1 : ∀ c ∈ X, ∃ a, X.valuation (c - algebraMap k A a) < 1)
variable (v X) in
def Gd (w : ValuationSubring F) : Prop := (∀ c, c ∈ X ↔ algebraMap A F c ∈ w) ∧ ∀ g, v g ∈ w
include hv h1
theorem exists_mul_div_mem_principalUnits_of_mem_span (P : Submodule k B) {f : F} (m : f ∈ Submodule.span A (v '' P)) (n : f ≠ 0) : ∃ c : A, ∃ g ∈ P, g ≠ 0 ∧ ∀ w, Gd v X w → algebraMap A F c * f / v g ∈ valuationPrincipalUnits w := by
  classical
  let b := Module.Basis.ofVectorSpace k P
  have sm : ∀ (a : k) g, v (a • g) = algebraMap k A a • v g := fun a g => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, hv]
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((Submodule.span_le (p := Submodule.span A (Set.range fun i => v (b i)))).2 (by
    rintro _ ⟨g, u, rfl⟩
    rw [show g = (⟨g, u⟩ : P) from rfl, ← b.linearCombination_repr ⟨g, u⟩, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, map_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [Submodule.coe_smul, sm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) m)
  obtain ⟨j, j1, j2⟩ := c.support.exists_max_image (fun i => X.valuation (c i)) (Finsupp.support_nonempty_iff.2 fun e => n (by simp [e]))
  have j0 := Finsupp.mem_support_iff.1 j1
  choose! a ha using fun i u => h1 (c i / c j) (X.mem_of_valuation_le_one _ (by rw [map_div₀]; exact div_le_one_of_le₀ (j2 i u) zero_le))
  have g0 : (∑ i ∈ c.support, a i • b i).1 ≠ 0 := fun e => by simpa [linearIndependent_iff'.1 b.linearIndependent _ a (Subtype.ext e) j j1, j0] using ha j j1
  refine ⟨(c j)⁻¹, _, Subtype.property _, g0, fun w o => (div_mem_valuationPrincipalUnits_iff (valuation_map_eq_one_of_ne_zero v o.2 g0)).2 ?_⟩
  rw [Submodule.coe_sum, map_sum, Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine w.valuation.map_sum_lt one_ne_zero fun i u => ?_
  rw [Submodule.coe_smul, sm, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← sub_mul, ← map_mul, ← map_sub, map_mul, inv_mul_eq_div]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ((valuation_map_lt_one_iff₆ _ o.1 _).2 (ha i u)) (w.valuation_le_one ⟨_, o.2 _⟩)
theorem exists_mul_div_mem_principalUnits_of_mem_adjoin {f : F} (m : f ∈ IntermediateField.adjoin A (Set.range v)) (n : f ≠ 0) : ∃ (c : A) (g : B), g ≠ 0 ∧ ∀ w, Gd v X w → algebraMap A F c * f / v g ∈ valuationPrincipalUnits w := by
  obtain ⟨x, a, y, b, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 m
  have s : ∀ z ∈ Algebra.adjoin A (Set.range v), z ∈ Submodule.span A (v '' (⊤ : Submodule k B)) := fun z o => by
    rwa [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq, MonoidHom.coe_mrange, ← Set.image_univ] at o
  obtain ⟨c, g, -, g0, e⟩ := exists_mul_div_mem_principalUnits_of_mem_span hv h1 ⊤ (s x a) (div_ne_zero_iff.1 n).1
  obtain ⟨d, h, -, h0, o⟩ := exists_mul_div_mem_principalUnits_of_mem_span hv h1 ⊤ (s y b) (div_ne_zero_iff.1 n).2
  exact ⟨c / d, g / h, div_ne_zero g0 h0, fun w u => by convert mul_mem (e w u) (zpow_mem_valuationPrincipalUnits (o w u) (-1)) using 1; simp only [map_div₀, zpow_neg_one]; ring⟩
theorem Gd_mem_iff_of_mem_adjoin {w w'} (a : Gd v X w) (b : Gd v X w') {f : F} (m : f ∈ IntermediateField.adjoin A (Set.range v)) : f ∈ w ↔ f ∈ w' := by
  obtain rfl | n := eq_or_ne f 0
  · simp
  obtain ⟨c, g, g0, e⟩ := exists_mul_div_mem_principalUnits_of_mem_adjoin hv h1 m n
  have : ∀ w, Gd v X w → (f ∈ w ↔ c⁻¹ ∈ X) := fun w o => by
    have := valuation_eq_one_of_mem_principalUnits (e w o)
    rw [map_div₀, valuation_map_eq_one_of_ne_zero v o.2 g0, div_one, map_mul] at this
    rw [o.1, ← w.valuation_le_one_iff, ← w.valuation_le_one_iff, map_inv₀, map_inv₀, eq_inv_of_mul_eq_one_right this]
  rw [this w a, this w' b]
theorem exists_mul_div_mem_principalUnits_of_isAlgebraic [IsAlgClosed A] [IsAlgClosed B] {w} (o : Gd v X w) {f : F} (m : IsAlgebraic (IntermediateField.adjoin A (Set.range v)) f) (n : f ≠ 0) :
    ∃ (c : A) (g : B), g ≠ 0 ∧ algebraMap A F c * f / v g ∈ valuationPrincipalUnits w := by
  classical
  obtain ⟨P, P0, e⟩ := m
  choose! c g g0 h using fun i (u : i ∈ P.support) => exists_mul_div_mem_principalUnits_of_mem_adjoin hv h1 (P.coeff i).2 fun z => mem_support_iff.1 u (Subtype.ext z)
  replace e : ∑ i ∈ P.support, (P.coeff i).1 * f ^ i = 0 := by rwa [aeval_def, eval₂_eq_sum] at e
  have t : ∀ i ∈ P.support, w.valuation (algebraMap A F (c i)) * w.valuation (P.coeff i).1 = 1 := fun i u => by simpa [valuation_map_eq_one_of_ne_zero v o.2 (g0 i u)] using valuation_eq_one_of_mem_principalUnits (h i u w o)
  obtain ⟨j, j1, j2⟩ := P.support.exists_max_image (fun i => w.valuation ((P.coeff i).1 * f ^ i)) (support_nonempty.2 P0)
  have f0 : w.valuation f ≠ 0 := by simpa using n
  obtain ⟨d, d1⟩ : ∃ d : A, w.valuation (algebraMap A F d * f) = 1 := by
    obtain ⟨i, i1, i2⟩ : ∃ i ∈ P.support \ {j}, w.valuation ((P.coeff i).1 * f ^ i) = w.valuation ((P.coeff j).1 * f ^ j) := by
      by_contra! y
      have := w.valuation.map_sum_eq_of_lt j1 fun i u => (j2 i (Finset.mem_sdiff.1 u).1).lt_of_ne (y i u)
      rw [e, map_zero, map_mul, map_pow] at this
      exact mul_ne_zero (right_ne_zero_of_mul_eq_one (t j j1)) (pow_ne_zero _ f0) this.symm
    have k : ∀ i ∈ P.support, ∀ j ∈ P.support, i < j → w.valuation ((P.coeff i).1 * f ^ i) = w.valuation ((P.coeff j).1 * f ^ j) → ∃ d : A, w.valuation (algebraMap A F d * f) = 1 := fun i a j b l y => by
      obtain ⟨d, z⟩ := IsAlgClosed.exists_pow_nat_eq (c i / c j) (Nat.sub_pos_of_lt l)
      refine ⟨d, (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_pos_of_lt l).ne').1 ?_⟩
      rw [← pow_sub_mul_pow f l.le, ← mul_assoc, map_mul, map_mul, mul_left_inj' (by simpa using fun z => (n z).elim), map_mul] at y
      rw [← map_pow, mul_pow, ← map_pow, z, map_div₀, map_mul, map_div₀, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right (t j b), mul_assoc, ← y, t i a]
    rw [Finset.mem_sdiff, Finset.mem_singleton] at i1
    exact (lt_or_gt_of_ne i1.2).elim (fun l => k i i1.1 j j1 l i2) fun l => k j j1 i i1.1 l i2.symm
  have d0 : d ≠ 0 := fun z => by simp [z] at d1
  have c0 : ∀ i ∈ P.support, c i ≠ 0 := fun i u z => by simpa [z] using t i u
  have s : ∀ i ∈ P.support, w.valuation (algebraMap A F (c i * d ^ i)) * w.valuation ((P.coeff i).1 * f ^ i) = 1 := fun i u => by
    rw [map_mul, map_mul, map_mul, mul_mul_mul_comm, t i u, map_pow, ← map_mul, ← mul_pow, map_pow, d1, one_pow, one_mul]
  have mm : ∀ i ∈ P.support, c j * d ^ j / (c i * d ^ i) ∈ X := fun i u => (o.1 _).2 (w.mem_of_valuation_le_one _ (by
    rw [map_div₀, map_div₀, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right (s i u), ← s j j1]; exact mul_le_mul_right (j2 i u) _))
  choose! a ha using fun i u => h1 _ (mm i u)
  obtain ⟨Q, q⟩ : ∃ Q : B[X], Q = ∑ i ∈ P.support, monomial i (algebraMap k B (a i) * g i) := ⟨_, rfl⟩
  have Q0 : Q ≠ 0 := fun z => by
    have := congrArg (coeff · j) (q.symm.trans z)
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', if_pos j1, coeff_zero, mul_eq_zero, g0 j j1, or_false, map_eq_zero] at this
    simpa [this, c0 j j1, d0] using ha j j1
  have l : w.valuation (Q.eval₂ v (algebraMap A F d * f)) < 1 := by
    rw [← sub_zero (eval₂ _ _ _), ← mul_zero (algebraMap A F (c j * d ^ j)), ← e, q, eval₂_finsetSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine w.valuation.map_sum_lt one_ne_zero fun i u => ?_
    have x := (map_ne_zero (algebraMap A F)).2 d0
    have y := (map_ne_zero (algebraMap A F)).2 (c0 i u)
    rw [eval₂_monomial, map_mul v, hv, show _ - _ = -(algebraMap A F (c j * d ^ j / (c i * d ^ i) - algebraMap k A (a i)) * v (g i) + algebraMap A F (c j * d ^ j / (c i * d ^ i)) *
      (algebraMap A F (c i) * (P.coeff i).1 - v (g i))) * (algebraMap A F d * f) ^ i by simp only [map_sub, map_div₀, map_mul, map_pow, mul_pow]; field_simp; ring,
      map_mul, map_pow, d1, one_pow, mul_one, Valuation.map_neg]
    exact w.valuation.map_add_lt (by rw [map_mul, valuation_map_eq_one_of_ne_zero v o.2 (g0 i u), mul_one]; exact (valuation_map_lt_one_iff₆ _ o.1 _).2 (ha i u)) (by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (w.valuation_le_one ⟨_, (o.1 _).1 (mm i u)⟩) zero_le ((div_mem_valuationPrincipalUnits_iff (valuation_map_eq_one_of_ne_zero v o.2 (g0 i u))).1 (h i u w o)))
  rw [(IsAlgClosed.splits Q).eq_prod_roots, eval₂_mul, eval₂_C, map_mul, valuation_map_eq_one_of_ne_zero v o.2 (leadingCoeff_ne_zero.2 Q0), one_mul, eval₂_multiset_prod, map_multiset_prod] at l
  by_contra! y
  refine l.not_ge (Multiset.one_le_prod_of_one_le fun z u => ?_)
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp, eval₂_sub, eval₂_X, eval₂_C] at u
  obtain ⟨r, -, rfl⟩ := u
  obtain rfl | r0 := eq_or_ne r 0
  exacts [by rw [map_zero, sub_zero, d1], not_lt.1 fun x => y d r r0 ((div_mem_valuationPrincipalUnits_iff (valuation_map_eq_one_of_ne_zero v o.2 r0)).2 x)]
theorem apply_eq_self_of_pow_apply_of_stabilises [IsAlgClosed A] [IsAlgClosed B] [CharZero B] [Algebra.IsAlgebraic (IntermediateField.adjoin A (Set.range v)) F] {w} (o : Gd v X w) (γ : F ≃+* F)
    (a : ∀ c, γ (algebraMap A F c) = algebraMap A F c) (b : ∀ g, γ (v g) = v g) (s : ∀ z, z ∈ w ↔ γ z ∈ w) (z : F) {n : ℕ} (n0 : n ≠ 0) (e : (γ ^ n) z = z) : γ z = z := by
  by_contra y
  obtain ⟨c, g, -, u⟩ := exists_mul_div_mem_principalUnits_of_isAlgebraic hv h1 o (Algebra.IsAlgebraic.isAlgebraic _) (sub_ne_zero.2 y)
  have t : ∀ i : ℕ, w.valuation (algebraMap A F c * ((γ ^ (i + 1)) z - (γ ^ i) z) / v g - 1) < 1 := fun i => i.rec u fun i h => by
    simpa [a, b, pow_succ'] using (valuation_map_lt_one_iff₆ γ.toRingHom s _).2 h
  have := w.valuation.map_sum_lt one_ne_zero (s := Finset.range n) fun i _ => t i
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_range_sub fun i => (γ ^ i) z, e] at this
  exact (valuation_map_eq_one_of_ne_zero v o.2 (Nat.cast_ne_zero.2 n0)).not_lt (by simpa using this)
end ProPGrothendieck.CuspidalExtension
