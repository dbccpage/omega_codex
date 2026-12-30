import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.CharacteristicZero.Genus

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial Filter
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField
noncomputable section

theorem natDegree_minpoly_le_of_pow_eq {L K E : Type} [Field L] [IsAlgClosed L] [Field K] [Field E] [Algebra L K] [Algebra K E]
    [Algebra L E] [IsScalarTower L K E] [Algebra.IsAlgebraic K E] {p : ℕ} (hp : p ≠ 0) {t y z w : E}
    (hz : z ∈ K⟮t⟯) (h : y ^ p = z ^ p) (hw : w ∈ IntermediateField.adjoin K {t, y}) :
    (minpoly K w).natDegree ≤ (minpoly K t).natDegree := by
  have hy : y ∈ K⟮t⟯ := by
    by_cases h0 : z = 0
    · rw [h0, zero_pow hp, pow_eq_zero_iff hp] at h
      rw [h]; exact zero_mem _
    have h1 : (y / z) ^ p = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ h0)]
    have h2 : IsIntegral L (y / z) := IsIntegral.of_pow (Nat.pos_of_ne_zero hp) (by rw [h1]; exact isIntegral_one)
    obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.mp
      (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible h2))
    have h3 : y = algebraMap K E (algebraMap L K c) * z := by
      rw [← IsScalarTower.algebraMap_apply, hc, div_mul_cancel₀ _ h0]
    rw [h3]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) hz
  have hw2 : w ∈ K⟮t⟯ := by
    refine (IntermediateField.adjoin_le_iff.2 ?_) hw
    rintro a (rfl | rfl)
    · exact IntermediateField.mem_adjoin_simple_self K _
    · exact hy
  have ht : IsIntegral K t := Algebra.IsIntegral.isIntegral t
  have := IntermediateField.adjoin.finiteDimensional ht
  rw [← IntermediateField.adjoin.finrank ht]
  have h4 := minpoly.natDegree_le (A := K) (⟨w, hw2⟩ : K⟮t⟯)
  rwa [IntermediateField.minpoly_eq] at h4

variable (k : Type) [Field k] {M : Type} [Field M] [Algebra (RatFunc k) M] (θ : M)

abbrev pcK (s : subringSpecialization (AlgebraicClosure M)) : IntermediateField (RatFunc (Fb s.l)) (pcO s.l) :=
  (RatFunc (Fb s.l))⟮s.φ (algebraMap M (AlgebraicClosure M) θ)⟯

instance finiteDimensional_specializedField (s : subringSpecialization (AlgebraicClosure M)) : FiniteDimensional (RatFunc (Fb s.l)) (pcK θ s) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

open Classical in
def pcψ (s : subringSpecialization (AlgebraicClosure M)) (y : M) : pcK θ s :=
  if h : s.φ (algebraMap M (AlgebraicClosure M) y) ∈ pcK θ s then ⟨_, h⟩ else 0

variable {θ} (hθ : (RatFunc k)⟮θ⟯ = ⊤)
include hθ

theorem algebraMap_mem_adjoin_generator (y : M) : algebraMap M (AlgebraicClosure M) y ∈
    (RatFunc k)⟮algebraMap M (AlgebraicClosure M) θ⟯ := by
  have h : y ∈ (RatFunc k)⟮θ⟯ := by rw [hθ]; trivial
  have h2 := IntermediateField.adjoin_map (RatFunc k) {θ}
    (IsScalarTower.toAlgHom (RatFunc k) M (AlgebraicClosure M))
  rw [Set.image_singleton] at h2
  exact h2.le ⟨y, h, rfl⟩

theorem eventually_coe_specializedMap_eq (y : M) : ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k,
    algebraMap M (AlgebraicClosure M) y ∈ s.S ∧
      (pcψ θ s y : pcO s.l) = s.φ (algebraMap M (AlgebraicClosure M) y) := by
  filter_upwards [eventually_specialization_mem_adjoin k _ (algebraMap_mem_adjoin_generator k hθ y), eventually_mem_specialization_subring k (algebraMap M (AlgebraicClosure M) y)] with s h h2
  rw [Set.image_singleton] at h
  exact ⟨h2, by rw [pcψ, dif_pos h]⟩

theorem eventually_specializedMap_mul (a b : M) : ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k,
    pcψ θ s (a * b) = pcψ θ s a * pcψ θ s b := by
  filter_upwards [eventually_coe_specializedMap_eq k hθ a, eventually_coe_specializedMap_eq k hθ b, eventually_coe_specializedMap_eq k hθ (a * b)] with s h1 h2 h3
  apply Subtype.ext
  rw [IntermediateField.coe_mul, h1.2, h2.2, h3.2, map_mul, specialization_map_mul s h1.1 h2.1]

theorem eventually_specializedMap_pow_div_pow (a b : M) (m n : ℕ) : ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k,
    pcψ θ s (a ^ m / b ^ n) = pcψ θ s a ^ m / pcψ θ s b ^ n := by
  filter_upwards [eventually_coe_specializedMap_eq k hθ a, eventually_coe_specializedMap_eq k hθ b, eventually_coe_specializedMap_eq k hθ b⁻¹, eventually_coe_specializedMap_eq k hθ (a ^ m / b ^ n)] with s h1 h2 h3 h4
  apply Subtype.ext
  have h5 := h3.1
  rw [map_inv₀] at h5
  rw [h4.2, div_eq_mul_inv, ← inv_pow, map_mul, map_pow, map_pow, map_inv₀,
    specialization_map_mul s (pow_mem h1.1 m) (pow_mem h5 n), specialization_map_pow s h1.1, specialization_map_pow s h5, specialization_map_inv s h2.1 h5, ← h1.2, ← h2.2]
  simp [div_eq_mul_inv]

theorem eventually_specializedMap_ne_zero {a : M} (ha : a ≠ 0) : ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k,
    pcψ θ s a ≠ 0 := by
  filter_upwards [eventually_coe_specializedMap_eq k hθ a, eventually_mem_specialization_subring k (algebraMap M (AlgebraicClosure M) a)⁻¹] with s h1 h2 h
  exact specialization_ne_zero_of_inv_mem s ((_root_.map_ne_zero _).2 ha) h1.1 h2 (by rw [← h1.2, h]; rfl)

theorem eventually_sum_specializedMap_eq_one {m : ℕ} (a : Fin m → M) (h : ∑ i : Fin m, a i = 1) :
    ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k, ∑ i : Fin m, pcψ θ s (a i) = 1 := by
  filter_upwards [eventually_all.2 fun i : Fin m => eventually_coe_specializedMap_eq k hθ (a i)] with s h1
  apply Subtype.ext
  rw [IntermediateField.coe_sum, Finset.sum_congr rfl fun i _ => (h1 i).2, ← specialization_map_sum s _ _ fun i _ => (h1 i).1,
    ← map_sum, h, map_one, specialization_map_one]
  rfl

theorem eventually_specializedMap_X : ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k,
    pcψ θ s (algebraMap (RatFunc k) M RatFunc.X) = algebraMap (RatFunc (Fb s.l)) (pcK θ s) RatFunc.X := by
  filter_upwards [eventually_coe_specializedMap_eq k hθ (algebraMap (RatFunc k) M RatFunc.X), eventually_good_specialization k (0 : AlgebraicClosure M)] with s h1 h2
  apply Subtype.ext
  rw [h1.2, ← IsScalarTower.algebraMap_apply, h2.1.2]
  rfl

variable [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem eventually_specializedMap_integral {w y : M} (h : IsIntegralOverAdjoin₂ k w y) :
    ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k, IsIntegralOverAdjoin₂ (Fb s.l) (pcψ θ s w) (pcψ θ s y) := by
  filter_upwards [eventually_integral_specialization k ((integral_map_algHom_iff k (IsScalarTower.toAlgHom k M (AlgebraicClosure M)) w y).2 h),
    eventually_coe_specializedMap_eq k hθ w, eventually_coe_specializedMap_eq k hθ y] with s h1 h2 h3
  refine (integral_map_algHom_iff (Fb s.l) ((pcK θ s).val.restrictScalars (Fb s.l)) _ _).1 ?_
  have e : ∀ z : pcK θ s, (pcK θ s).val.restrictScalars (Fb s.l) z = (z : pcO s.l) := fun _ => rfl
  rw [e, e, h2.2, h3.2]
  exact h1

theorem eventually_dvd_ord_specializedMap (p : ℕ) {w f : M} (hf : f ≠ 0) {m : ℕ} (a c : Fin m → M)
    (h : ∀ s : Fin m, IsIntegralOverAdjoin₂ k w (a s ^ p / f) ∧ IsIntegralOverAdjoin₂ k w (c s)) (h1 : ∑ s : Fin m, c s * (a s ^ p / f) = 1) :
    ∀ᶠ s : subringSpecialization (AlgebraicClosure M) in pcF (AlgebraicClosure M) k, ∀ V : Place (Fb s.l) (pcK θ s),
      pcψ θ s w ∈ V.1 → (p : ℤ) ∣ ord V (pcψ θ s f) := by
  filter_upwards [eventually_specializedMap_ne_zero k hθ hf, eventually_sum_specializedMap_eq_one k hθ _ h1, eventually_all.2 fun i : Fin m => eventually_specializedMap_integral k hθ (h i).1,
    eventually_all.2 fun i : Fin m => eventually_specializedMap_integral k hθ (h i).2,
    eventually_all.2 fun i : Fin m => eventually_specializedMap_mul k hθ (c i) (a i ^ p / f),
    eventually_all.2 fun i : Fin m => eventually_specializedMap_pow_div_pow k hθ (a i) f p 1] with s h2 h3 h4 h5 h6 h7 V hV
  simp only [pow_one] at h7
  simp only [h6, h7] at h3 h4
  exact dvd_ord_of_sum_mul_pow_div_eq_one p V hV h2 _ _ (fun i => ⟨h4 i, h5 i⟩) h3

end
end AbsoluteGrothendieck.ClassGroupPTorsion
