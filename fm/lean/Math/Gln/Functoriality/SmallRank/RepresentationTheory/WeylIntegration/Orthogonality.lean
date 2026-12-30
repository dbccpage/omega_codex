import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.Alternants
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.FourierCoefficients
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.SeparatingDirection
section
open Equiv MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace BlockAlternantCharacters
variable {n : ℕ}

attribute [local instance] instMeasureSpaceUnitAddCircle

def E (t : T n) : Fin n → Circle := fun i => AddCircle.toCircle (t i)

theorem torusEval_monomial_eq_mon (t : T n) (w : W n) : ev t (laurentMonomial₃ w) = mon (fun i => (E t i : ℂ)) w := by
  rw [evalTorus_monomial]
  simp only [mFourier, ContinuousMap.coe_mk, mon, E, fourier_apply, AddCircle.toCircle_zsmul,
    Circle.coe_zpow]

theorem torusEval_character (t : T n) (l : Dominant n) : ev t (ch l.1) = (eig l fun i => (E t i : ℂ)).sum := by
  simp only [ch, eig, map_multiset_sum, Multiset.map_map, Function.comp_def, torusEval_monomial_eq_mon]

theorem torusEval_alternant_staircase_eq_det (t : T n) :
    ev t (A (dl n)) = (Matrix.of fun a b : Fin n => (E t a : ℂ) ^ (n - 1 - b.val)).det := by
  rw [A_eq, Matrix.det_apply', map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, torusEval_monomial_eq_mon, mon, zsmul_eq_mul]
  congr 1
  rw [← Equiv.prod_comp s]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [permWeight_apply₂, staircase_apply]

theorem norm_torusEval_alternant_staircase (t : T n) :
    ‖ev t (A (dl n))‖ = ∏ i, ∏ j ∈ Finset.Ioi i, ‖(E t i : ℂ) - E t j‖ := by
  have hM : (Matrix.of fun a b : Fin n => (E t a : ℂ) ^ (n - 1 - b.val)) =
      (Matrix.vandermonde fun i => (E t i : ℂ)).submatrix id Fin.revPerm := by
    ext a b
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id, Matrix.vandermonde_apply, Fin.revPerm_apply,
      Fin.val_rev]
    congr 1
    omega
  rw [torusEval_alternant_staircase_eq_det, hM, Matrix.det_permute', Matrix.det_vandermonde, norm_mul, norm_prod]
  rcases Int.units_eq_one_or (Perm.sign (Fin.revPerm : Perm (Fin n))) with h | h <;>
  · simp only [h]
    simp only [norm_prod, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, norm_one, norm_neg,
      one_mul]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => norm_sub_rev _ _

theorem V_eq (t : T n) : ((∏ i, ∏ j ∈ Finset.Ioi i, ‖(E t i : ℂ) - E t j‖ ^ 2 : ℝ) : ℂ) =
    ev t (A (dl n)) * conj (ev t (A (dl n))) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_torusEval_alternant_staircase]
  simp only [Finset.prod_pow]

theorem cube (g : T n → ℂ) :
    ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi),
      g (fun i => ((θ i / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
      ((2 * Real.pi : ℝ) : ℂ) ^ n * ∫ t, g t ∂dz n := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  set F : (Fin n → ℝ) → ℂ := (Set.Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi)).indicator
    fun θ => g (fun i => ((θ i / (2 * Real.pi) : ℝ) : UnitAddCircle)) with hF
  have h1 := Measure.integral_comp_smul (volume : Measure (Fin n → ℝ)) F (2 * Real.pi)
  rw [Module.finrank_fin_fun] at h1
  have h2 : (fun x : Fin n → ℝ => F ((2 * Real.pi) • x)) =
      (Set.Icc (0 : Fin n → ℝ) 1).indicator fun x => g (fun i => ((x i : ℝ) : UnitAddCircle)) := by
    funext x
    simp only [hF, Set.indicator_apply, Set.mem_Icc, Pi.le_def, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Pi.one_apply, mul_nonneg_iff_of_pos_left hp, mul_le_iff_le_one_right hp,
      mul_div_cancel_left₀ _ hp.ne']
  rw [h2, integral_indicator measurableSet_Icc] at h1
  have h3 : ∫ t, g t ∂dz n = ∫ x in Set.Icc (0 : Fin n → ℝ) 1, g (fun i => ((x i : ℝ) : UnitAddCircle)) := by
    rw [← volume_eq_torusHaar, integral_preimage g 0]
    apply setIntegral_congr_set
    have : {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
        Set.pi Set.univ fun i => Set.Ioc ((0 : Fin n → ℝ) i) ((1 : Fin n → ℝ) i) := by
      ext x; simp
    rw [this]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  rw [← integral_indicator measurableSet_Icc, h3, h1, abs_of_pos (inv_pos.2 (pow_pos hp n)),
    Complex.real_smul]
  show ∫ x, F x = _
  push_cast
  have : ((2 * Real.pi : ℝ) : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  push_cast at this
  field_simp

theorem exp_eq (x : ℝ) : Circle.exp x = AddCircle.toCircle ((x / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
  rw [AddCircle.toCircle_apply_mk]
  congr 1
  field_simp

theorem weyl_eq (Φ : (Fin n → Circle) → ℂ) : weylIntegral Φ = ((n.factorial : ℂ))⁻¹ *
    ∫ t, Φ (E t) * ((∏ i, ∏ j ∈ Finset.Ioi i, ‖(E t i : ℂ) - E t j‖ ^ 2 : ℝ) : ℂ) ∂dz n := by
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < 2 * Real.pi).ne'
    push_cast at this; exact this
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have aux : ∀ X : ℂ, ((n.factorial : ℂ))⁻¹ * X =
      ((n.factorial : ℂ) * (2 * Real.pi) ^ n)⁻¹ * (((2 * Real.pi : ℝ) : ℂ) ^ n * X) := fun X => by
    push_cast; field_simp
  unfold weylIntegral
  rw [aux, ← cube]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [exp_eq]
  rfl

end BlockAlternantCharacters
end SchurFunctorLifts
end
end
section
open Equiv MeasureTheory UnitAddTorus
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace BlockAlternantCharacters
variable {n : ℕ}

theorem sanWeyl (hGT : GelfandTsetlinWeylFormula) : WeylOrthonormality := by
  intro n l k
  have hl : ch l.1 * A (dl n) = A (l.1 + dl n) := hGT n l
  have hk : ch k.1 * A (dl n) = A (k.1 + dl n) := hGT n k
  have h : ∀ t : T n, (eig l fun i => ((E t i : Circle) : ℂ)).sum * star (eig k fun i => ((E t i : Circle) : ℂ)).sum *
      ((∏ i, ∏ j ∈ Finset.Ioi i, ‖(E t i : ℂ) - E t j‖ ^ 2 : ℝ) : ℂ) =
      ev t (A (l.1 + dl n) * bar (A (k.1 + dl n))) := by
    intro t
    rw [V_eq, ← torusEval_character, ← torusEval_character, map_mul, ev_bar, ← hl, ← hk]
    simp only [map_mul, Complex.star_def]
    ring
  rw [weyl_eq]
  simp only [h]
  rw [integral_ev, coeff_A_bar (a := l.1 + dl n) (b := k.1 + dl n)
    (l.2.add_strictAnti strictAnti_dl) (k.2.add_strictAnti strictAnti_dl)]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  by_cases hlk : l = k
  · subst hlk; simp [hf]
  · have : l.1 + dl n ≠ k.1 + dl n := fun h => hlk (Subtype.ext (add_right_cancel h))
    simp [hlk, this]

end BlockAlternantCharacters
end SchurFunctorLifts
end
end
section
open Equiv MeasureTheory UnitAddTorus Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace BlockAlternantCharacters
variable {n : ℕ}

def DegreeZeroCharacterSpan (n : ℕ) : Submodule ℂ (T n → ℂ) :=
  Submodule.span ℂ (Set.range fun l : {l : Dominant n // ∑ i, l.1 i = 0} => fun t : T n => ev t (ch l.1.1))

theorem sym_mem (hGT : GelfandTsetlinWeylFormula) (w : W n) (hw : ∑ i, w i = 0) :
    (fun t : T n => ev t (∑ s : Perm (Fin n), laurentMonomial₃ (pw s w))) ∈ DegreeZeroCharacterSpan n := by
  obtain ⟨c, l, hc, heq⟩ := symmetrized_monomial_eq_sum_character hGT w
  have : (fun t : T n => ev t (∑ s : Perm (Fin n), laurentMonomial₃ (pw s w))) =
      ∑ u, (c u : ℂ) • fun t : T n => ev t (ch (l u).1) := by
    funext t; rw [heq]; simp [Finset.sum_apply, map_sum, zsmul_eq_mul]
  rw [this]
  refine Submodule.sum_mem _ fun u _ => ?_
  by_cases hcu : c u = 0
  · simp [hcu]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l u, by rw [hc u hcu]; exact hw⟩, rfl⟩)

theorem int_four (m : ℤ) :
    ∫ c, fourier m c ∂(AddCircle.haarAddCircle (T := 1)) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have h := integral_add_right_eq_self (μ := (AddCircle.haarAddCircle (T := 1))) (fun c => fourier m c)
      ((((1:ℝ) / 2 / m : ℝ)) : AddCircle (1:ℝ))
    simp only [fourier_add_half_inv_index hm one_pos, integral_neg] at h
    have h2 : (2 : ℂ) * ∫ c, fourier m c ∂(AddCircle.haarAddCircle (T := 1)) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

def R (p : C(T n, ℂ)) (t : T n) : ℂ :=
  ((n.factorial : ℂ))⁻¹ * ∑ s : Perm (Fin n), ∫ c, p (line 1 c + t ∘ s) ∂(AddCircle.haarAddCircle (T := 1))

theorem integrable_shift (p : C(T n, ℂ)) (t : T n) :
    Integrable (fun c => p (line 1 c + t)) (AddCircle.haarAddCircle (T := 1)) := by
  have hc : Continuous fun c : UnitAddCircle => p (line 1 c + t) :=
    p.continuous.comp ((continuous_line 1).add continuous_const)
  exact hc.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))

theorem R_add (p q : C(T n, ℂ)) : R (p + q) = R p + R q := by
  funext t
  simp only [R, Pi.add_apply, ContinuousMap.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  exact integral_add (integrable_shift p _) (integrable_shift q _)

theorem R_smul (a : ℂ) (p : C(T n, ℂ)) : R (a • p) = a • R p := by
  funext t
  simp only [R, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul, ← Finset.mul_sum]
  ring

theorem R_sub (p q : C(T n, ℂ)) : R (p - q) = R p - R q := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ q, R_add, R_smul]
  simp [sub_eq_add_neg]

theorem R_zero : R (0 : C(T n, ℂ)) = 0 := by
  funext t; simp [R]

theorem R_mFourier (w : W n) : R (mFourier w) = if ∑ i, w i = 0 then
    ((n.factorial : ℂ))⁻¹ • (fun t => ev t (∑ s : Perm (Fin n), laurentMonomial₃ (pw s w))) else 0 := by
  funext t
  have h1 : ∀ s : Perm (Fin n), ∫ c, mFourier w (line 1 c + t ∘ s) ∂(AddCircle.haarAddCircle (T := 1)) =
      (if ∑ i, w i = 0 then 1 else 0) * ev t (laurentMonomial₃ (pw s w)) := fun s => by
    simp only [mFourier_line_add, integral_mul_const]
    rw [int_four]
    have : dot w 1 = ∑ i, w i := by simp [dot]
    rw [this, ← act_laurentMonomial, ev_act, evalTorus_monomial]
  simp only [R, h1]
  split_ifs with hw
  · simp [map_sum, Finset.mul_sum]
  · simp

theorem R_mem (hGT : GelfandTsetlinWeylFormula) {p : C(T n, ℂ)} (hp : p ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin n)))) :
    R p ∈ DegreeZeroCharacterSpan n := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    rw [R_mFourier]
    split_ifs with hw
    · exact Submodule.smul_mem _ _ (sym_mem hGT w hw)
    · exact Submodule.zero_mem _
  | zero => rw [R_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [R_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [R_smul]; exact Submodule.smul_mem _ a hx

theorem norm_R_le (p : C(T n, ℂ)) (t : T n) {C : ℝ} (h : ∀ x, ‖p x‖ ≤ C) : ‖R p t‖ ≤ C := by
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold R
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hf]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ s : Perm (Fin n), ‖∫ c, p (line 1 c + t ∘ s) ∂(AddCircle.haarAddCircle (T := 1))‖ ≤ C :=
    fun s => by
      simpa using norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle (T := 1))
        (Eventually.of_forall fun c => h (line 1 c + t ∘ s))
  refine (Finset.sum_le_sum fun s _ => this s).trans ?_
  simp [Fintype.card_perm]

def Φc {Φ : (Fin n → Circle) → ℂ} (hΦ : IsClass Φ) : C(T n, ℂ) :=
  ⟨fun t => Φ (E t), hΦ.1.comp (continuous_pi fun i => AddCircle.continuous_toCircle.comp (continuous_apply i))⟩

theorem R_class {Φ : (Fin n → Circle) → ℂ} (hΦ : IsClass Φ) (t : T n) : R (Φc hΦ) t = Φ (E t) := by
  have key : ∀ (s : Perm (Fin n)) (c : UnitAddCircle), Φc hΦ (line 1 c + t ∘ s) = Φ (E t) := by
    intro s c
    have : E (line 1 c + t ∘ s) = fun i => AddCircle.toCircle c * (E t ∘ s) i := by
      funext i; simp [E, line, AddCircle.toCircle_add]
    show Φ (E _) = _
    rw [this, hΦ.2.2, hΦ.2.1]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [R, key, integral_const, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  simp [hf]

theorem exists_character_sum_uniform_approx (hGT : GelfandTsetlinWeylFormula) (n : ℕ) (Φ : (Fin n → Circle) → ℂ) (hΦ : IsClass Φ) (ε : ℝ) (hε : ε > 0) :
    ∃ (s : Finset (Dominant n)) (c : Dominant n → ℂ), (∀ l ∈ s, ∑ i, l.1 i = 0) ∧
      ∀ x, ‖Φ x - ∑ l ∈ s, c l * (eig l fun i => x i).sum‖ ≤ ε := by
  have hcl : Φc hΦ ∈ (Submodule.span ℂ (Set.range (mFourier (d := Fin n)))).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hcl
  obtain ⟨p, hp, hdist⟩ := hcl ε hε
  have hRm := R_mem hGT hp
  have hb : ∀ t, ‖Φ (E t) - R p t‖ ≤ ε := fun t => by
    rw [← R_class hΦ t, ← Pi.sub_apply, ← R_sub]
    refine norm_R_le _ t fun x => ?_
    rw [ContinuousMap.sub_apply, ← dist_eq_norm]
    exact ((ContinuousMap.dist_apply_le_dist x).trans hdist.le)
  rw [DegreeZeroCharacterSpan, Finsupp.mem_span_range_iff_exists_finsupp] at hRm
  obtain ⟨c, hc⟩ := hRm
  refine ⟨c.support.map (Function.Embedding.subtype _),
    fun l => if h : ∑ i, l.1 i = 0 then c ⟨l, h⟩ else 0, ?_, ?_⟩
  · intro l hl
    rw [Finset.mem_map] at hl
    obtain ⟨a, _, rfl⟩ := hl
    exact a.2
  · intro x
    obtain ⟨t, rfl⟩ : ∃ t : T n, E t = x :=
      ⟨fun i => (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).symm (x i), funext fun i => by
        simp only [E]
        rw [← AddCircle.homeomorphCircle_apply (one_ne_zero : (1:ℝ) ≠ 0), Homeomorph.apply_symm_apply]⟩
    have : ∑ l ∈ c.support.map (Function.Embedding.subtype _),
        (if h : ∑ i, l.1 i = 0 then c ⟨l, h⟩ else 0) * (eig l fun i => ((E t i : Circle) : ℂ)).sum = R p t := by
      rw [← hc, Finset.sum_map, Finsupp.sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [a.2, torusEval_character]
    rw [this]
    exact hb t

end BlockAlternantCharacters
end SchurFunctorLifts
end
end
section
noncomputable section
namespace SchurFunctorLifts

theorem wO : WeylOrthonormalityReduction := fun hGT => BlockAlternantCharacters.sanWeyl hGT

theorem wD : WeylCharacterDensity := fun hGT n Φ hΦ ε hε => BlockAlternantCharacters.exists_character_sum_uniform_approx hGT n Φ hΦ ε hε

end SchurFunctorLifts

end
end
