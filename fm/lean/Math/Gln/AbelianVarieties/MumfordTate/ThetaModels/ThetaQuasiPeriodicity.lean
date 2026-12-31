import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.AdditionLaw
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ComplexTorus.Conjugate
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Abc.ThetaFunction Abc.ComplexTorus Matrix

namespace MumfordTateTateForms.Bridge

section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ → k}
  {θ : RatVector n → k} (h : IsThetaValues r e θ) (F : Subfield k) (hF : ∀ t, e t ∈ F)
include h hF

theorem translate_mem {m : ℕ} (hm : m ≠ 0) {β : RatVector n} (hβ : m • β ∈ integralLattice n) :
    ∃ (i : LevelIndex n m) (u : k), u ∈ F ∧ β - ratCharacteristic i ∈ integralLattice n ∧
      ∀ A, ratTranslate e θ A β = u * ratTranslate e θ A (ratCharacteristic i) := by
  obtain ⟨i, hl⟩ := exists_sub_characteristic_mem hm hβ
  refine ⟨i, ?_⟩
  generalize ratCharacteristic i = β' at hl ⊢
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  refine ⟨e (l.1 ⬝ᵥ l.2 + ratSymplectic β' l), hF _, hl, fun A => ?_⟩
  rw [add_sub_cancel_left] at hl
  rw [ratTranslate, ratTranslate, ← add_assoc, h.per _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [symplecticForm_eq_bilinear, map_add, LinearMap.add_apply, symplecticBilinear_swap l A]
  congr 2
  ring

theorem riemann_mem (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J]
    (hJ : Fintype.card J = 2 * r)
    (β : J → RatVector n) (h₁ : ∀ j, r ^ 2 • β j ∈ integralLattice n) (h₂ : r • ∑ j,
      β j ∈ integralLattice n) :
    ∃ (κ : LevelIndex n r → k) (ι : LevelIndex n r → J → LevelIndex n (r ^ 2)), (∀ b, κ b ∈ F) ∧
      ∀ (A : J → RatVector n) (B : RatVector n),
      ∑ j, A j = r • B → ∏ j, ratTranslate e θ (A j) (β j) = ∑ b, κ b * ∏ j,
        ratTranslate e θ (A j - B) (ratCharacteristic (ι b j)) := by
  have r0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.riemannTheta₂
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ r0]⟩
  have : ∀ (b : LevelIndex n r) j, ∃ i : LevelIndex n (r ^ 2), ∃ u, u ∈ F ∧ ∀ A,
      ratTranslate e θ A (β j - δ + ratCharacteristic b) = u * ratTranslate e θ A
        (ratCharacteristic i) := fun b j => by
    obtain ⟨i, u, a1, -, a2⟩ := translate_mem h F hF (pow_ne_zero 2 hr)
      (show r ^ 2 • (β j - δ + ratCharacteristic b) ∈ integralLattice n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by
        rwa [sq, mul_smul,
          ← hδ])) (sq_nsmul_mem_integralLattice (level_nsmul_characteristic_mem hr b)))
    exact ⟨i, u, a1, a2⟩
  choose ι u uF hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - ratSymplectic (ratCharacteristic b)
    (r • δ)) * ∏ j, u b j, ι, fun b => mul_mem (mul_mem (inv_mem (pow_mem (natCast_mem F r) _))
      (hF _)) (prod_mem fun j _ => uF b j),
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq hJ).symm
  have s1 : ∀ (A : J → RatVector n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) :=
    fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, hJ]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j =>
    θ (A j - B + (β j - δ) + ratCharacteristic (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ r0]
    abel
  simp only [e2] at e1
  simp only [ratTranslate, Finset.prod_mul_distrib, prod_character_eq_character_sum h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e3 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [ratTranslate, Finset.prod_mul_distrib, prod_character_eq_character_sum h,
    ← add_assoc] at e3
  simp only [add_sub_assoc'] at e3 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← e3]
  have e4 : ∑ j, ratSymplectic (β j) (A j) + (c b + ratSymplectic (ratCharacteristic b)
    (-(r • (B + δ)))) =
      c b - ratSymplectic (ratCharacteristic b) (r • δ) + ∑ j,
        ratSymplectic (β j - δ + ratCharacteristic b) (A j - B) := by
    simp only [symplecticForm_eq_bilinear, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, hJ]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, e4, h.add]
  ring

end

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

abbrev ThetaIndexType (g : ℕ) := LevelIndex (Fin g) 4

noncomputable def ComplexAlgebraicNumbers : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield

theorem mem_complexAlgebraicNumbers_iff {x : ℂ} : x ∈ ComplexAlgebraicNumbers ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff

theorem e_mem (t : ℚ) : expPiI t ∈ ComplexAlgebraicNumbers := by
  refine mem_complexAlgebraicNumbers_iff.2 (IsAlgebraic.of_pow (n := 2 * t.den) (by have := t.den_pos; omega) ?_)
  rw [← exponential_nat_mul]
  have : ((2 * t.den : ℕ) : ℂ) * (t : ℂ) = 2 * (t.num : ℤ) := by
    have := congrArg (Rat.cast : ℚ → ℂ) (Rat.den_mul_eq_num t)
    push_cast at this ⊢
    linear_combination 2 * this
  rw [this, expPiI_two_mul_intCast]
  exact isAlgebraic_one

noncomputable def T (Ω : Matrix (Fin g) (Fin g) ℂ) (β : ThetaIndexType g) (x : RealVector (Fin g)) : ℂ :=
  levelTranslate 1 (realCharacteristic β) (realTheta Ω) x

noncomputable def th (Ω : Matrix (Fin g) (Fin g) ℂ) (β : ThetaIndexType g) (z : Fin g → ℂ) : ℂ :=
  holomorphicCoordinate 4 Ω ((1 / 4 : ℂ) • z) β

noncomputable def qq (Ω : Matrix (Fin g) (Fin g) ℂ) (x : RealVector (Fin g)) : ℂ :=
  complexOfReal x.1 ⬝ᵥ periodPoint Ω x

theorem T_eq (h : IsPeriodMatrix Ω) (β x) :
    T Ω β x = expPiI (qq Ω x) * th Ω β (periodPoint Ω x) := by
  have := congrFun (h.thetaCoordinate_eq_smul_holomorphicCoordinate 4 ((1 / 4 : ℝ) • x)) β
  rw [thetaCoordinate, smul_smul, periodMap_smul, Prod.smul_fst, complexOfReal_smul] at this
  norm_num at this
  rw [T, this, th, qq]
  congr 2
  ring

theorem T_rat (β : ThetaIndexType g) (a : RatVector (Fin g)) :
    ratTranslate (fun t => expPiI t) (fun a => realTheta Ω (toRealVector a)) a
      (ratCharacteristic β) = T Ω β (toRealVector a) := by
  simp only [ratTranslate, T, levelTranslate]
  congr 2
  · simp [ratSymplectic, realSymplectic, ratCharacteristic, realCharacteristic, toRealVector,
      dotProduct]
  · ext <;> simp [toRealVector, ratCharacteristic, realCharacteristic]

theorem T_cont (h : IsPeriodMatrix Ω) (β) : Continuous (T Ω β) :=
  (h.isHolomorphicSection_realTheta.levelTranslate h _).continuous

theorem denseRange_real : DenseRange (toRealVector : RatVector (Fin g) → RealVector (Fin g)) :=
  dense_isRationalVector.mono fun _ hx => exists_realVector_eq_of_rational hx

theorem onto (h : IsPeriodMatrix Ω) (z) : ∃ x, periodPoint Ω x = z := by
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  exact hP ▸ P.surjective z

theorem even (h : IsPeriodMatrix Ω) (β : ThetaIndexType g) : ∃ (j : ThetaIndexType g) (u : ℂ), u ∈ ComplexAlgebraicNumbers ∧
    ratCharacteristic j + ratCharacteristic β ∈ integralLattice _ ∧
    ∀ z, th Ω β (-z) = u * th Ω j z := by
  have H := riemann_relations_theta h two_ne_zero
  obtain ⟨j, u, a1, a2, a3⟩ := translate_mem H ComplexAlgebraicNumbers e_mem four_ne_zero (β := -ratCharacteristic β)
    (by rw [smul_neg]; exact neg_mem (level_nsmul_characteristic_mem four_ne_zero β))
  refine ⟨j, u, a1, by convert neg_mem a2 using 1; abel, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := onto h z
  have : T Ω β (-x) = u * T Ω j x := by
    refine denseRange_real.induction_on x
      (isClosed_eq ((T_cont h β).comp continuous_neg) (continuous_const.mul (T_cont h j)))
      fun a => ?_
    rw [← T_rat, ← a3, ← translate_neg_neg H, neg_neg, T_rat]
    exact congrArg _ (map_neg (toRealHom g) a).symm
  rw [T_eq h, T_eq h, show qq Ω (-x) = qq Ω x by
    simp [qq, periodMap_neg, complexOfReal_neg], periodMap_neg, mul_left_comm] at this
  exact mul_left_cancel₀ (expPiI_ne_zero _) this

theorem four (h : IsPeriodMatrix Ω) (β : Fin 4 → ThetaIndexType g)
    (hβ : 2 • ∑ t, ratCharacteristic (β t) ∈ integralLattice _) :
    ∃ (κ : LevelIndex (Fin g) 2 → ℂ) (ι : LevelIndex (Fin g) 2 → Fin 4 → ThetaIndexType g), (∀ b, κ b ∈ ComplexAlgebraicNumbers) ∧
      ∀ (z : Fin 4 → Fin g → ℂ),
        ∏ t, th Ω (β t) (z t) = ∑ b, κ b * ∏ t, th Ω (ι b t) ((1 / 2 : ℂ) • ∑ s, z s - z t) := by
  have H := riemann_relations_theta h two_ne_zero
  obtain ⟨κ, ι, a1, a2⟩ := riemann_mem H ComplexAlgebraicNumbers e_mem two_ne_zero two_ne_zero (J := Fin 4) rfl
    (fun t => ratCharacteristic (β t))
    (fun t => level_nsmul_characteristic_mem four_ne_zero (β t)) hβ
  choose ng u u1 _ u2 using even h
  refine ⟨fun b => κ b * ∏ t, u (ι b t), fun b t => ng (ι b t),
    fun b => mul_mem (a1 b) (prod_mem fun t _ => u1 _), fun z => ?_⟩
  choose x hx using fun t => onto h (z t)
  obtain rfl : z = fun t => periodPoint Ω (x t) := funext fun t => (hx t).symm
  have : ∏ t, T Ω (β t) (x t) = ∑ b, κ b * ∏ t, T Ω (ι b t) (x t - (1 / 2 : ℝ) • ∑ s, x s) := by
    refine (DenseRange.piMap fun _ : Fin 4 => denseRange_real (g := g)).induction_on x
      (p := fun x => ∏ t, T Ω (β t) (x t) =
        ∑ b, κ b * ∏ t, T Ω (ι b t) (x t - (1 / 2 : ℝ) • ∑ s, x s))
      (isClosed_eq ?_ ?_) fun a => ?_
    · exact continuous_finsetProd _ fun t _ => (T_cont h _).comp (continuous_apply t)
    · exact continuous_finsetSum _ fun b _ => continuous_const.mul
        (continuous_finsetProd _ fun t _ => (T_cont h _).comp (by fun_prop))
    · have := a2 a ((1 / 2 : ℚ) • ∑ s, a s) (by module)
      simp only [T_rat] at this
      refine this.trans (Finset.sum_congr rfl fun b _ => congrArg _
        (Finset.prod_congr rfl fun t _ => congrArg _ ?_))
      ext <;> simp [toRealVector, Fin.sum_univ_four]
  have pp : ∀ t, periodPoint Ω (x t - (1 / 2 : ℝ) • ∑ s, x s) =
      -((1 / 2 : ℂ) • ∑ s, periodPoint Ω (x s) - periodPoint Ω (x t)) := fun t => by
    rw [sub_eq_add_neg, periodMap_add, periodMap_neg, periodMap_smul]
    simp only [Fin.sum_univ_four, periodMap_add]
    push_cast
    abel
  have q4 : ∑ t, qq Ω (x t - (1 / 2 : ℝ) • ∑ s, x s) = ∑ t, qq Ω (x t) := by
    simp only [qq, pp]
    simp only [sub_eq_add_neg, Fin.sum_univ_four, Prod.fst_add, Prod.fst_neg, Prod.smul_fst,
      complexOfReal_add, complexOfReal_neg, complexOfReal_smul, add_dotProduct, dotProduct_add,
      neg_dotProduct, dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring
  simp only [T_eq h, Finset.prod_mul_distrib, ← expPiI_sum, q4, pp, u2] at this
  refine mul_left_cancel₀ (expPiI_ne_zero _) (this.trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem support (h : IsPeriodMatrix Ω) {a : RatVector (Fin g)} (ha : 4 • a ∈ integralLattice _) :
    ∃ p : ThetaIndexType g, 2 • (ratCharacteristic p - a) ∈ integralLattice _ ∧ th Ω p 0 ≠ 0 := by
  have H := riemann_relations_theta h two_ne_zero
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (h.thetaVector_ne_zero even_two two_ne_zero (toRealVector ((2 : ℚ)⁻¹ • a)))
  rw [← thetaVector_eq_complex, ratCoordinate, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat,
    smul_inv_smul₀ two_ne_zero] at hb
  have b2 := level_nsmul_characteristic_mem two_ne_zero b
  obtain ⟨p, u, -, a2, a3⟩ := translate_mem H ComplexAlgebraicNumbers e_mem four_ne_zero (β := a + ratCharacteristic b)
    (by rw [smul_add]; exact add_mem ha (sq_nsmul_mem_integralLattice b2))
  refine ⟨p, ?_, ?_⟩
  · convert sub_mem b2 (nsmul_mem a2 2) using 1
    module
  · have := a3 0
    rw [translate_at_zero H, T_rat, T_eq h] at this
    have k := right_ne_zero_of_mul (right_ne_zero_of_mul (this ▸ right_ne_zero_of_mul hb))
    convert k
    ext; simp [periodPoint, toRealVector, complexOfReal, mulVec, dotProduct]

theorem th_per (h : IsPeriodMatrix Ω) (β : ThetaIndexType g) (l : (Fin g → ℤ) × (Fin g → ℤ)) (z) :
    th Ω β (z + periodPoint Ω (latticeVector l)) =
      expPiI ((2 * realSymplectic (realCharacteristic β) (latticeVector l) +
        (latticeVector l).1 ⬝ᵥ (latticeVector l).2 : ℝ) : ℂ) *
      expPiI (-(complexOfReal (latticeVector l).1 ⬝ᵥ
        ((2 : ℂ) • z + periodPoint Ω (latticeVector l)))) * th Ω β z := by
  have e := dotProduct_periodMap_swap h.1 (realCharacteristic β) (latticeVector l)
  have e' : complexOfReal (latticeVector l).1 ⬝ᵥ periodPoint Ω (latticeVector l) =
      complexOfReal (latticeVector l).1 ⬝ᵥ Ω *ᵥ complexOfReal (latticeVector l).1 +
        (((latticeVector l).1 ⬝ᵥ (latticeVector l).2 : ℝ) : ℂ) := by
    rw [periodPoint, dotProduct_add, complexOfReal_dotProduct]
  simp only [th, holomorphicCoordinate, smul_smul]
  rw [show ((4 : ℕ) : ℂ) * (1 / 4) = 1 by norm_num, one_smul, one_smul, add_right_comm z,
    riemannTheta_add_period h.1, ← mul_assoc, ← mul_assoc, ← expPiI_add, ← expPiI_add,
    ← expPiI_add]
  congr 2
  simp only [dotProduct_add, dotProduct_smul, smul_add, two_smul, smul_eq_mul, e, e']
  push_cast
  ring

end MumfordTateTateForms.Bridge
