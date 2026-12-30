import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.MatrixBrackets

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (cf mkL mk_cl)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {Y : Fr p}
def constantCoeffCharacter (ch : Y.Q →* ℂ_[p]⟦X⟧) : Y.Q →* ℂ_[p]⟦X⟧ := (C.comp constantCoeff).toMonoidHom.comp ch
theorem constantCoeffCharacter_apply (ch : Y.Q →* ℂ_[p]⟦X⟧) (y) : constantCoeffCharacter ch y = C (constantCoeff (ch y)) := rfl
def isContinuousAdditiveFunction (f : Y.F) : Prop := Continuous f ∧ ∀ x y, f (x * y) = f x + f y
section
variable (an : LogarithmConvergenceBounds₂) {ch : Y.Q →* ℂ_[p]⟦X⟧} (lc : IsLocallyConstant fun y => constantCoeff (ch y))
include an lc
theorem constantCoeffCharacter_spec : (IsLocallyConstant fun y => constantCoeff (constantCoeffCharacter ch y)) ∧ (∀ I, Continuous fun y => constantCoeffCharacter ch y I) ∧ ∀ T, IsBoundedBiderivation T → cf T (constantCoeffCharacter ch) = 0 := by
  have a : IsLocallyConstant fun y => constantCoeff (constantCoeffCharacter ch y) := by simpa [constantCoeffCharacter_apply] using lc
  have b := continuous_coeff_C_comp lc.continuous
  exact ⟨a, b, fun T g => funext fun q => funext fun I => congrFun ((g.2.2.1 _ (character_mem_powerSeriesFunctionSubmodule an a b I)).2.2.1 (lc.comp fun s => (C s : ℂ_[p]⟦X⟧) I)) q⟩
theorem twisted_cocycle_decay_and_operator {f : Y.F} (c : Continuous f) (e : ∀ x y, f (x * y) = f x + constantCoeff (ch x) * f y) : nsZ (constantCoeffCharacter ch) (fun y => C (f y)) ∧ HasGeometricDecay f ∧
    ∀ T, IsBoundedBiderivation T → Continuous (T f) ∧ ∀ x y, T f (x * y) = T f x + constantCoeff (ch x) * T f y := by
  obtain ⟨a, b, t⟩ := constantCoeffCharacter_spec an lc
  have z : nsZ (constantCoeffCharacter ch) fun y => C (f y) := ⟨continuous_coeff_C_comp c, fun x y => by simp [e, constantCoeffCharacter_apply]⟩
  have u : HasGeometricDecay f := by simpa using mem_powerSeriesFunctionSubmodule_iff.1 (cocycle_mem_powerSeriesFunctionSubmodule an a z) 0
  refine ⟨z, u, fun T g => ⟨continuous_of_Ac (hasGeometricDecay_of_isBoundedBiderivation g u), fun x y => ?_⟩⟩
  have := congrArg (coeff 0) ((coeffwise_operator_preserves_cocycle an a b g (t T g) z).2 x y)
  rw [map_add, constantCoeffCharacter_apply, coeff_C_mul] at this
  simpa only [coeff_cf_apply, coeff_zero_C] using this
omit lc in
theorem isContinuousAdditiveFunction_map {f : Y.F} (h : isContinuousAdditiveFunction f) : HasGeometricDecay f ∧ ∀ T, IsBoundedBiderivation T → isContinuousAdditiveFunction (T f) := by
  simpa [isContinuousAdditiveFunction] using (twisted_cocycle_decay_and_operator an (ch := 1) (by simpa using .const 1) h.1 (by simpa using h.2)).2
end
theorem isContinuousAdditiveFunction_eq_zero (M : OnePunctureFrame Y) {f : Y.F} (h : isContinuousAdditiveFunction f) (e : ∀ i, f (M.z i) = 0) : f = 0 := funext fun y => by
  simpa using series_cocycle_eq_zero_of_generators M (ch := 1) (c := fun y => C (f y)) ⟨continuous_coeff_C_comp h.1, fun x y => by simp [h.2]⟩ (by simpa using e) y
variable {M : OnePunctureFrame Y} {o : Fin M.C.g} (L : CharacterLine M o) (ζ : rootsOfUnity p ℂ_[p])
theorem seriesCharacter_generator_values : (L.ch ζ (M.z (.inl o)) : ℂ_[p]⟦X⟧) = C (ζ.1 : ℂ_[p]) * (1 + X) ∧ ∀ i ≠ .inl o, L.ch ζ (M.z i) = 1 :=
  ⟨by rw [(L.val ζ _).1, if_pos rfl, ← smul_eq_C_mul]; rfl, fun i n => by rw [(L.val ζ _).1, if_neg n]⟩
theorem constantCoeff_seriesCharacter_pow_eq_one (k : ℕ) (e : (ζ.1 : ℂ_[p]) ^ k = 1) (y) : constantCoeff (L.ch ζ y : ℂ_[p]⟦X⟧) ^ k = 1 :=
  mem_closed_submonoid_of_generators_mem M (((powMonoidHom k).comp (constantCoeff.toMonoidHom.comp (L.ch ζ))).eqLocusM 1) (isClosed_eq ((L.con ζ 0).1.pow k) continuous_const) (fun i => by
    show constantCoeff (L.ch ζ (M.z i) : ℂ_[p]⟦X⟧) ^ k = 1
    obtain rfl | n := eq_or_ne i (.inl o)
    · rw [(seriesCharacter_generator_values L ζ).1]; simpa using e
    · rw [(seriesCharacter_generator_values L ζ).2 i n]; simp) y
theorem isLocallyConstant_constantCoeff_character₂ : IsLocallyConstant fun y => constantCoeff (L.ch ζ y : ℂ_[p]⟦X⟧) := fun s => by
  have f : {x : ℂ_[p] | x ^ p = 1}.Finite := (Polynomial.nthRoots p (1 : ℂ_[p])).toFinset.finite_toSet.subset fun x m => by
    simpa [Polynomial.mem_nthRoots (Fact.out : p.Prime).pos] using m
  have := ((f.subset (Set.sdiff_subset (t := s))).isClosed.preimage (show Continuous fun y => constantCoeff (L.ch ζ y : ℂ_[p]⟦X⟧) from (L.con ζ 0).1)).isOpen_compl
  convert this using 1
  ext y
  simp [constantCoeff_seriesCharacter_pow_eq_one L ζ p ((mem_rootsOfUnity' _ _).1 ζ.2) y]
theorem line_character_generator_ne_one : L.ch ζ (M.z (.inl o)) ≠ 1 := fun e => by
  have := congrArg (coeff 1) ((seriesCharacter_generator_values L ζ).1.symm.trans e)
  simp [coeff_one] at this
theorem line_cocycle_dual_generators (k) : nsZ (L.ch ζ) (L.c ζ k) ∧ ∀ i, L.c ζ k (M.z i) = if i = k.1 then 1 else 0 := ⟨⟨fun I => (L.con ζ I).2 k, L.cocycleIdentity₂ ζ k⟩, fun i => (L.val ζ i).2 k⟩
theorem coeffwise_operator_character_eq_zero (an : LogarithmConvergenceBounds₂) {T : Y.F → Y.F} (g : IsBoundedBiderivation T) (t : ∀ l, isContinuousAdditiveFunction l → (∀ i ≠ .inl o, l (M.z i) = 0) → T l = 0) : cf T (L.ch ζ) = 0 := by
  obtain ⟨ch, h⟩ : ∃ ch : Y.Q →* ℂ_[p]⟦X⟧, ch = L.ch ζ := ⟨_, rfl⟩
  have lc := isLocallyConstant_constantCoeff_character₂ L ζ
  obtain ⟨v1, v2⟩ := seriesCharacter_generator_values L ζ
  have m := mem_powerSeriesFunctionSubmodule_iff.1 (character_mem_powerSeriesFunctionSubmodule an lc fun I => (L.con ζ I).1)
  rw [← h] at lc v1 v2 m ⊢
  have i : ∀ q, constantCoeff (ch q) * constantCoeff (ch q⁻¹) = 1 := fun q => by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  obtain ⟨l, hl⟩ : ∃ l : Y.F, l = fun y => coeff 1 (ch y) * constantCoeff (ch y⁻¹) := ⟨_, rfl⟩
  have l1 : isContinuousAdditiveFunction l := hl ▸ ⟨(continuous_of_Ac (m 1)).mul (lc.continuous.comp continuous_inv), fun x y => by
    simp only [map_mul, _root_.mul_inv_rev, coeff_one_mul]
    linear_combination coeff 1 (ch x) * constantCoeff (ch x⁻¹) * i y + coeff 1 (ch y) * constantCoeff (ch y⁻¹) * i x⟩
  have l2 : ∀ i ≠ .inl o, l (M.z i) = 0 := fun i n => by simp only [hl, v2 i n]; simp [coeff_one]
  have l3 : l (M.z (.inl o)) = 1 := by
    have := i (M.z (.inl o))
    simp only [hl, v1] at this ⊢
    simpa [coeff_one] using this
  have c : ∀ (f : ℂ_[p]⟦X⟧) j, coeff j ((1 + X) * derivative (R := ℂ_[p]) f) = (j + 1) * coeff (j + 1) f + j * coeff j f := fun f j => by
    rw [add_mul, one_mul, map_add, coeff_derivative, mul_comm]
    cases j <;> simp [coeff_succ_X_mul, coeff_derivative, mul_comm]
  have d : ∀ q, (1 + X) * derivative (R := ℂ_[p]) (ch q) = C (l q) * ch q := mem_closed_submonoid_of_generators_mem M ⟨⟨{q | (1 + X) * derivative (R := ℂ_[p]) (ch q) = C (l q) * ch q}, fun {x y} a b => by
      simp only [Set.mem_ofPred_eq, map_mul, Derivation.leibniz, smul_eq_mul, l1.2, map_add] at *
      linear_combination ch x * b + ch y * a⟩, by simp [show l 1 = 0 by simpa using l1.2 1 1]⟩
    (by
      show IsClosed {q | _ = _}
      simp only [PowerSeries.ext_iff, c, coeff_C_mul, Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_eq ((continuous_const.mul (continuous_of_Ac (m _))).add (continuous_const.mul (continuous_of_Ac (m _)))) (l1.1.mul (continuous_of_Ac (m _)))) fun k => by
    show _ * derivative (R := _) (ch (M.z k)) = C (l (M.z k)) * ch (M.z k)
    obtain rfl | n := eq_or_ne k (.inl o)
    · rw [v1, l3]; simp [mul_comm]
    · rw [v2 k n, l2 k n]; simp
  have a := (isContinuousAdditiveFunction_map an l1).1
  suffices ∀ j, T (fun q => coeff j (ch q)) = 0 from funext fun q => ext fun j => by rw [coeff_cf_apply, this]; simp
  intro j
  induction j with
  | zero => exact (g.2.2.1 _ (m 0)).2.2.1 (by simpa using lc)
  | succ j ih =>
    have e : ((j : ℂ_[p]) + 1) • (fun q => coeff (j + 1) (ch q)) + (j : ℂ_[p]) • (fun q => coeff j (ch q)) = l * fun q => coeff j (ch q) := funext fun q => by
      have := congrArg (coeff j) (d q)
      rwa [c, coeff_C_mul] at this
    have := congrArg T e
    rw [(g.2.1 _ _ ((evS Y).smul_mem _ (m _)) ((evS Y).smul_mem _ (m _))).1, (g.2.2.1 _ (m _)).1, (g.2.2.1 _ (m _)).1, (g.2.1 _ _ a (m _)).2, ih, t l l1 l2] at this
    simpa [Nat.cast_add_one_ne_zero] using this
theorem ev_additive_order_zero_eq_sum (A : Matrix M.C.I M.C.I ℚ_[p]) {w : WordCombination Y} (s : HasOrderWithLeadingTerm w 0 fun i => ∑ k, A (M.e.symm i) k • M.ι k) {f : Y.F} (h : isContinuousAdditiveFunction f) (i) : ev w f (M.z i) = ∑ k, A i k • f (M.z k) := by
  have f1 : f 1 = 0 := by simpa using h.2 1 1
  have := s f ⟨h.1, fun l e _ => by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 e
    funext y
    simp [IteratedDifference₂, h.2]⟩ (M.e i)
  refine this.trans (show (Finsupp.linearCombination ℚ_[p] f ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ_[p] (S := ℚ_[p]) (M := Y.Q)).toLinearMap) _ = _ from ?_)
  simp only [map_sum, map_smul, Function.comp, FreeAlgebra.lift_ι_apply, map_sub, Equiv.symm_apply_apply]
  simp [MonoidAlgebra.one_def, f1]
end ProPGrothendieck.SurfaceGroupOuterActions.K
