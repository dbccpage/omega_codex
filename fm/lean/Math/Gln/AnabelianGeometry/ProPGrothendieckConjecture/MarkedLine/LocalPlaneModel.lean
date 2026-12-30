import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.HenselPowerSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RamificationIndices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation

noncomputable section
namespace ProPGrothendieck.MarkedLine
open Polynomial IntermediateField AbsoluteGrothendieck.ResiduesAndForms.C.Res
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem exists_ratFunc_algebra_finiteDimensional [Algebra.EssFiniteType K F] (d : Algebra.trdeg K F = 1) {t : F} (n : Transcendental K t) : ∃ (_ : Algebra (RatFunc K) F) (_ : IsScalarTower K (RatFunc K) F),
    FiniteDimensional (RatFunc K) F ∧ ∀ q, algebraMap (RatFunc K) F (algebraMap K[X] _ q) = aeval t q := by
  let φ : RatFunc K →ₐ[K] F := (val _).comp (RatFunc.algEquivOfTranscendental t n).toAlgHom
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have : Algebra.EssFiniteType (RatFunc K) F := .of_comp K _ _
  have : Algebra.IsAlgebraic (RatFunc K) F := trdeg_eq_zero_iff.1 (by_contra fun o => by
    have := add_le_add (Cardinal.one_le_iff_ne_zero.2 (trdeg_ne_zero_iff.2 (⟨_, RatFunc.transcendental_X⟩ : Algebra.Transcendental K (RatFunc K)))) (Cardinal.one_le_iff_ne_zero.2 o)
    rw [trdeg_add_eq, d] at this
    norm_num at this)
  exact ⟨_, ‹_›, Algebra.finite_of_essFiniteType_of_isAlgebraic, fun q => by
    show (RatFunc.algEquivOfTranscendental t n (algebraMap K[X] _ q)).1 = _
    rw [RatFunc.algEquivOfTranscendental_algebraMap]; exact (aeval_algebraMap_apply F (AdjoinSimple.gen K t) q).symm⟩
theorem bivariateEvalRingHom_comp {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x y : B) (g q) : bivariateEvalRingHom φ x y (g.comp q) = bivariateEvalRingHom φ x (bivariateEvalRingHom φ x y q) g := eval₂_comp _
variable (K) in
def generatedByPair (t y : F) : Prop := ∀ S : Subfield F, (∀ c, algebraMap K F c ∈ S) → t ∈ S → y ∈ S → ∀ f, f ∈ S
variable {V : ValuationSubring F} (h : IsPlaceTrivialOnConstants K V)
include h
theorem vl_map_bivariate {O : Type} [CommRing O] {α : O[X][X] →+* F} {φ : O[X][X] →+* K} (c : ∀ a, α (C (C a)) = algebraMap K F (φ (C (C a)))) (a : HasValueAtPlace₄ V (α (C X)) (φ (C X))) (b : HasValueAtPlace₄ V (α X) (φ X)) (P) :
    HasValueAtPlace₄ V (α P) (φ P) := by
  have ad : ∀ P Q, HasValueAtPlace₄ V (α P) (φ P) → HasValueAtPlace₄ V (α Q) (φ Q) → HasValueAtPlace₄ V (α (P + Q)) (φ (P + Q)) := fun P Q a b => by simpa using a.sub ((hasValueAtPlace_algebraMap_const 0).sub b)
  have ml : ∀ P Q n, HasValueAtPlace₄ V (α Q) (φ Q) → HasValueAtPlace₄ V (α (P * Q ^ n)) (φ (P * Q ^ n)) → HasValueAtPlace₄ V (α (P * Q ^ (n + 1))) (φ (P * Q ^ (n + 1))) := fun P Q n a b => by
    simpa only [pow_succ, ← mul_assoc, map_mul] using b.mul h a
  exact P.induction_on (fun q => q.induction_on (fun a => c a ▸ hasValueAtPlace_algebraMap_const _) (fun _ _ a b => C_add (R := O[X]) ▸ ad _ _ a b) fun n x => by
    simpa only [C_mul, C_pow] using ml (C (C x)) _ n a) ad fun n x => ml _ _ n b
theorem exists_smooth_planeModel_induction (r : ∀ f ∈ V, ∃ c : K, HasValueAtPlace₄ V f c) {t : F} (t0 : t ≠ 0) (t1 : HasValueAtPlace₄ V t (0 : K)) (t2 : ∀ a, V.valuation a < 1 → V.valuation a ≤ V.valuation t) (e : ℕ) : ∀ y ∈ V, ∀ g, bivariateEvalRingHom (algebraMap K F) t y g = 0 →
    V.valuation (bivariateEvalRingHom (algebraMap K F) t y (derivative g)) = V.valuation t ^ e → generatedByPair K t y →
    ∃ y g, HasValueAtPlace₄ V y (0 : K) ∧ bivariateEvalRingHom (algebraMap K F) t y g = 0 ∧ bivariateEvalRingHom (.id K) 0 0 (derivative g) ≠ 0 ∧ generatedByPair K t y := by
  have vl := fun y (m : HasValueAtPlace₄ V y (0 : K)) => vl_map_bivariate h (α := bivariateEvalRingHom (algebraMap K F) t y) (φ := bivariateEvalRingHom (.id K) 0 0) (by simp) (by simpa using t1) (by simpa using m)
  have l1 : V.valuation t < 1 := by simpa [HasValueAtPlace₄] using t1
  have dv : ∀ (q : K[X]), ∀ w ∈ V, eval₂ (algebraMap K F) t q = t * w → X ∣ q := fun q w m o => X_dvd_iff.2 (by
    obtain ⟨c, l⟩ := r w m
    have := vl t t1 (C q)
    rw [bivariateEvalRingHom_C, o] at this
    simpa [← coeff_zero_eq_eval_zero] using this.uniq h (t1.mul h l))
  induction e using Nat.strong_induction_on with | _ e ih =>
  intro y m g g0 g1 s
  obtain ⟨y, g, m, g0, g1, s⟩ : ∃ y g, HasValueAtPlace₄ V y (0 : K) ∧ bivariateEvalRingHom (algebraMap K F) t y g = 0 ∧ V.valuation (bivariateEvalRingHom (algebraMap K F) t y (derivative g)) = V.valuation t ^ e ∧ generatedByPair K t y := by
    obtain ⟨c, l⟩ := r y m
    exact ⟨y - algebraMap K F c, g.comp (X + C (C c)), by simpa [HasValueAtPlace₄] using l, by simp [bivariateEvalRingHom_comp, g0], by simp [derivative_comp, bivariateEvalRingHom_comp, g1],
      fun S a b d => s S a b (by simpa using add_mem d (a c))⟩
  cases e with
  | zero => exact ⟨y, g, m, g0, fun o => by simpa [o, HasValueAtPlace₄, g1] using vl y m (derivative g), s⟩
  | succ e =>
  obtain ⟨z, rfl⟩ : ∃ z, y = t * z := ⟨y / t, by field_simp⟩
  have tv : V.valuation t ≠ 0 := by simpa using t0
  have zm : z ∈ V := (V.valuation_le_one_iff z).1 (by simpa [HasValueAtPlace₄, mul_le_iff_le_one_right (zero_lt_iff.2 tv)] using t2 (t * z) (by simpa [HasValueAtPlace₄] using m))
  have em := fun P => (V.valuation_le_one_iff _).1 ((vl _ m P).le h)
  obtain ⟨b, eb⟩ : X ∣ g.coeff 1 := X_dvd_iff.2 (by
    simpa [bivariateEvalRingHom, coeff_derivative, ← coeff_zero_eq_eval_zero] using (vl _ m (derivative g)).uniq h (d := 0) (by simpa [HasValueAtPlace₄, g1] using pow_lt_one₀ zero_le l1 e.succ_ne_zero))
  obtain ⟨a, k, rfl⟩ : ∃ a k, g = C a + C (X * b) * X + X ^ 2 * k := ⟨g.coeff 0, g.divX.divX, by
    have := g.divX.divX_mul_X_add
    rw [coeff_divX, zero_add, eb] at this
    linear_combination -g.divX_mul_X_add - X * this⟩
  have w : -(bivariateEvalRingHom (algebraMap K F) t (t * z) (C b) * z + z ^ 2 * bivariateEvalRingHom (algebraMap K F) t (t * z) k) ∈ V := neg_mem (add_mem (mul_mem (em _) zm) (mul_mem (pow_mem zm _) (em _)))
  have g2 := g0
  simp only [map_add, map_mul, map_pow, bivariateEvalRingHom_C, bivariateEvalRingHom_X, eval₂_X] at g2 w
  obtain ⟨a, rfl⟩ := dv a _ (mul_mem ((V.valuation_le_one_iff _).1 l1.le) w) (by linear_combination g2)
  rw [eval₂_mul, eval₂_X] at g2
  obtain ⟨a, rfl⟩ := dv a _ w (mul_left_cancel₀ t0 (by linear_combination g2))
  rw [eval₂_mul, eval₂_X] at g2
  refine ih e e.lt_succ_self z zm (C a + C b * X + X ^ 2 * k.comp (C X * X)) (mul_left_cancel₀ (pow_ne_zero 2 t0) ?_) (mul_left_cancel₀ tv ?_) fun S a b d => s S a b (mul_mem b d)
  · simp only [map_add, map_mul, map_pow, bivariateEvalRingHom_C, bivariateEvalRingHom_X, eval₂_X, bivariateEvalRingHom_comp]
    linear_combination g2
  rw [← pow_succ', ← g1, ← map_mul]
  congr 1
  simp [bivariateEvalRingHom_comp, derivative_comp]
  ring
theorem exists_smooth_planeModel_at_place [CharZero K] [Algebra.EssFiniteType K F] (d : Algebra.trdeg K F = 1) (r : ∀ f ∈ V, ∃ c : K, HasValueAtPlace₄ V f c) :
    ∃ t y g, t ≠ 0 ∧ HasValueAtPlace₄ V t (0 : K) ∧ HasValueAtPlace₄ V y (0 : K) ∧ bivariateEvalRingHom (algebraMap K F) t y g = 0 ∧ bivariateEvalRingHom (.id K) 0 0 (derivative g) ≠ 0 ∧ generatedByPair K t y := by
  let W : Place K F := ⟨V, fun c => h.2 _ (isAlgebraic_algebraMap c), h.1⟩
  obtain ⟨t, u⟩ : ∃ t, IsUnif W t := by
    obtain ⟨x, n⟩ := (trdeg_ne_zero_iff.1 (d ▸ one_ne_zero)).1
    obtain ⟨_, _, _, -⟩ := exists_ratFunc_algebra_finiteDimensional d n
    exact exists_isUnif_thm W
  have t1 : HasValueAtPlace₄ V t (0 : K) := by simpa [HasValueAtPlace₄] using u.2.1
  obtain ⟨_, _, _, e⟩ := exists_ratFunc_algebra_finiteDimensional (t := t) d fun a => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 u.2.1).elim u.1 (· (h.2 _ a.inv))
  obtain ⟨y, m, s⟩ : ∃ y ∈ V, (RatFunc K)⟮y⟯ = ⊤ := by
    obtain ⟨y, s⟩ := Field.exists_primitive_element (RatFunc K) F
    exact (V.mem_or_inv_mem y).elim (⟨y, ·, s⟩) (⟨_, ·, top_unique (s.ge.trans (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self _ y⁻¹))))⟩)
  obtain ⟨g, b, b0, o⟩ : ∃ g : K[X][X], ∃ b ∈ nonZeroDivisors K[X], g.map (algebraMap ..) = b • minpoly (RatFunc K) y := ⟨_, IsLocalization.integerNormalization_spec ..⟩
  have v : ∀ P, bivariateEvalRingHom (algebraMap K F) t y P = aeval y (P.map (algebraMap K[X] (RatFunc K))) := fun P => by
    rw [aeval_def, eval₂_map, show (algebraMap (RatFunc K) F).comp _ = eval₂RingHom (algebraMap K F) t from RingHom.ext e]; rfl
  rw [← algebraMap_smul (RatFunc K)] at o
  obtain ⟨c, l⟩ := r y m
  obtain ⟨k, z⟩ := exists_valuation_eq_unif_pow₃ W u (a := bivariateEvalRingHom (algebraMap K F) t y (derivative g)) (by
    rw [v, ← derivative_map, o, derivative_smul, map_smul]
    exact smul_ne_zero (by simpa using nonZeroDivisors.ne_zero b0) ((Algebra.IsSeparable.isSeparable _ y).aeval_derivative_ne_zero (minpoly.aeval ..)))
    ((vl_map_bivariate h (φ := bivariateEvalRingHom (.id K) 0 c) (by simp) (by simpa using t1) (by simpa using l) _).le h)
  obtain ⟨y, g, w⟩ := exists_smooth_planeModel_induction h r u.1 t1 u.2.2 k y m g (by rw [v, o, map_smul, minpoly.aeval, smul_zero]) z fun S a b c f => (adjoin_simple_le_iff (K := S.toIntermediateField fun q => by
    have : ∀ q : K[X], aeval t q ∈ S := fun q => Algebra.adjoin_le (S := (S.toIntermediateField a).toSubalgebra) (Set.singleton_subset_iff.2 b) (aeval_mem_adjoin_singleton K t)
    rw [← q.num_div_denom, map_div₀, e, e]; exact div_mem (this _) (this _))).2 c (s.ge mem_top)
  exact ⟨t, y, g, u.1, t1, w⟩
end ProPGrothendieck.MarkedLine
