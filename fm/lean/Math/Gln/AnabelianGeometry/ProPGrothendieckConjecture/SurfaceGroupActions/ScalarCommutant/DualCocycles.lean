import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.CornerCocycle

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix PowerSeries
open scoped Classical
attribute [-simp] Function.comp_apply
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {M : OnePunctureFrame X} {o : Fin M.C.g} (an : LogarithmConvergenceBounds₂) (w : WordCombination X)
structure DualCocycleData (χ : X.Q →* PS p Unit) (c : M.J o → X.Q → PS p Unit) : Prop where
  m : ⇑χ ∈ univariateSeriesFunctionSpace X
  n : ∀ k, c k ∈ univariateSeriesFunctionSpace X
  v : ∀ i ≠ .inl o, χ (M.z i) = 1
  d : ∀ k i, c k (M.z i) = if i = k.1 then 1 else 0
  co : ∀ k x y, c k (x * y) = c k x + χ x * c k y
theorem sum_ite_eq_dite_inl {R : Type} [AddCommMonoid R] (f : M.J o → R) (i) : (∑ k : M.J o, if i = k.1 then f k else 0) = if h : i = .inl o then 0 else f ⟨i, h⟩ := by
  split_ifs with h
  · exact Finset.sum_eq_zero fun k _ => if_neg (h ▸ k.2.symm)
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun k _ u => if_neg fun e => u (Subtype.ext e.symm)) (by simp), if_pos rfl]
section
variable {χ : X.Q →* PS p Unit} {c : M.J o → X.Q → PS p Unit} (B : DualCocycleData χ c) {f : X.Q → PS p Unit} (a : f ∈ univariateSeriesFunctionSpace X) (h : ∀ x y, f (x * y) = f x + χ x * f y)
include B a h
theorem DualCocycleData.exp : (χ (M.z (.inl o)) - 1) • f = ∑ k, ((χ (M.z (.inl o)) - 1) * f (M.z k.1)) • c k + f (M.z (.inl o)) • (χ - 1) := by
  refine sub_eq_zero.1 (twisted_derivation_eq_zero_of_generators M (η := 1) (χ := χ) (isClosed_zero_set_univariateSeriesFunction (sub_mem (Submodule.smul_mem _ _ a) (add_mem (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (B.n k))
    (Submodule.smul_mem _ _ (sub_mem B.m one_mem_univariateSeriesFunctionSpace))))) (fun x y => ?_) ?_ fun i => ?_)
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h, B.co, map_mul, Pi.one_apply, mul_add, Finset.sum_add_distrib, mul_left_comm _ (χ x), ← Finset.mul_sum]
    ring
  · have : ∀ k, c k 1 = 0 := fun k => by simpa using B.co k 1 1
    have : f 1 = 0 := by simpa using h 1 1
    simp [*]
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, B.d, mul_ite, mul_one, mul_zero, sum_ite_eq_dite_inl, Pi.one_apply]
    split_ifs with e
    · rw [e]; ring
    · simp [B.v i e]
theorem DualCocycleData.star (u : χ (M.z (.inl o)) - 1 ≠ 0) {y} (t : tsT an w χ y = 0) : tsT an w f y = ∑ k, tsT an w (c k) y * f (M.z k.1) := by
  have := congrArg (tsT an w · y) (B.exp a h)
  simp only [map_add, map_sum, map_smul, map_sub, wordOperator_one, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, t, sub_zero, mul_zero, add_zero, mul_assoc, ← Finset.mul_sum] at this
  rw [mul_left_cancel₀ u this]
  simp only [mul_comm]
omit a in
theorem DualCocycleData.lp : f M.x = (χ (M.z (.inl o)) - 1) * f (M.z (.inr o)) := by
  simpa [mu, Function.comp_apply] using corner_cocycle_apply_loop M o χ χ 0 0 f (fun i u => ⟨B.v i u, B.v i u⟩) rfl (by simp) (by simpa using h)
end
variable (L : CharacterLine M o)
def constantRootCharacter (ζ : rootsOfUnity p ℂ_[p]) : X.Q →* PS p Unit := (C.comp constantCoeff : PS p Unit →+* PS p Unit).toMonoidHom.comp (L.ch ζ)
theorem constantRootCharacter_apply (ζ y) : constantRootCharacter L ζ y = C (constantCoeff (L.ch ζ y)) := rfl
def tsW (ζ : rootsOfUnity p ℂ_[p]) (k : M.J o) (y : X.Q) : PS p Unit := C (constantCoeff (L.c ζ k y))
def tsL (y : X.Q) : ℂ_[p] := coeff 1 (L.ch 1 y)
theorem line_character_generator_eq_C_mul (ζ) : L.ch ζ (M.z (.inl o)) = C (ζ.1 : ℂ_[p]) * (1 + PowerSeries.X) := by rw [(L.val ζ _).1, if_pos rfl, smul_eq_C_mul]; rfl
theorem constantRootCharacter_generator (ζ) : constantRootCharacter L ζ (M.z (.inl o)) = C (ζ.1 : ℂ_[p]) := by simp [constantRootCharacter_apply, line_character_generator_eq_C_mul]
variable (hA : ∀ ζ I, (HasGeometricDecay fun y => L.ch ζ y I) ∧ ∀ k, HasGeometricDecay fun y => L.c ζ k y I)
include hA
theorem dualCocycleData_line_character (ζ) : DualCocycleData (L.ch ζ) (L.c ζ) := ⟨fun I => (hA ζ I).1, fun k I => (hA ζ I).2 k, fun i u => by rw [(L.val ζ i).1, if_neg u], fun k i => (L.val ζ i).2 k, L.cocycleIdentity₂ ζ⟩
theorem dualCocycleData_constantRootCharacter (ζ) : DualCocycleData (constantRootCharacter L ζ) (tsW L ζ) := ⟨C_comp_mem_univariateSeriesFunctionSpace (hA ζ 0).1, fun k => C_comp_mem_univariateSeriesFunctionSpace ((hA ζ 0).2 k), fun i u => by simp [constantRootCharacter_apply, (dualCocycleData_line_character L hA ζ).v i u],
  fun k i => by rw [tsW, (L.val ζ i).2 k]; split_ifs <;> simp, fun k x y => by simp [tsW, constantRootCharacter_apply, L.cocycleIdentity₂]⟩
omit hA in
theorem series_character_eq_of_generators {χ ψ : X.Q →* PS p Unit} (a : ⇑χ ∈ univariateSeriesFunctionSpace X) (b : ⇑ψ ∈ univariateSeriesFunctionSpace X) (e : ∀ i, χ (M.z i) = ψ (M.z i)) (y) : χ y = ψ y :=
  sub_eq_zero.1 (congrFun (twisted_derivation_eq_zero_of_generators M (η := χ) (χ := ψ) (isClosed_zero_set_univariateSeriesFunction (sub_mem a b)) (fun x y => by simp; ring) (by simp) fun i => by simp [e]) y)
theorem seriesCharacter_one_eq_mul (ε) (y) : L.ch 1 y = constantRootCharacter L ε y * L.ch ε⁻¹ y := series_character_eq_of_generators (M := M) (ψ := constantRootCharacter L ε * L.ch ε⁻¹) (dualCocycleData_line_character L hA 1).m (mul_mem_univariateSeriesFunctionSpace (dualCocycleData_constantRootCharacter L hA ε).m (dualCocycleData_line_character L hA _).m) (fun i => by
  obtain rfl | u := eq_or_ne i (.inl o)
  · simp [line_character_generator_eq_C_mul, constantRootCharacter_generator, ← mul_assoc, ← map_mul]
  · simp [(dualCocycleData_line_character L hA _).v i u, (dualCocycleData_constantRootCharacter L hA _).v i u]) y
theorem constantCoeff_line_character_one_apply (y) : constantCoeff (L.ch 1 y) = 1 := C_injective (series_character_eq_of_generators (M := M) (ψ := 1) (dualCocycleData_constantRootCharacter L hA 1).m one_mem_univariateSeriesFunctionSpace (fun i => by
  obtain rfl | u := eq_or_ne i (.inl o)
  · simp [constantRootCharacter_generator]
  · simp [(dualCocycleData_constantRootCharacter L hA _).v i u]) y)
theorem tsT_constantRootCharacter (ζ y) : tsT an w (constantRootCharacter L ζ) y = 0 := by
  have m := (dualCocycleData_constantRootCharacter L hA ζ).m
  have k : ∀ n : ℕ, ⇑(constantRootCharacter L ζ) ^ n ∈ univariateSeriesFunctionSpace X ∧ constantRootCharacter L ζ y * tsT an w (⇑(constantRootCharacter L ζ) ^ n) y = n * constantRootCharacter L ζ y ^ n * tsT an w (constantRootCharacter L ζ) y := fun n => by
    induction n with
    | zero => simp [one_mem_univariateSeriesFunctionSpace, wordOperator_one]
    | succ n i => exact ⟨pow_succ ⇑(constantRootCharacter L ζ) n ▸ mul_mem_univariateSeriesFunctionSpace i.1 m, by rw [pow_succ, wordOperator_mul_apply an w i.1 m, Pi.pow_apply]; push_cast; linear_combination constantRootCharacter L ζ y * i.2⟩
  have e : ⇑(constantRootCharacter L ζ) ^ p = 1 := funext (series_character_eq_of_generators (M := M) (χ := (powMonoidHom p).comp (constantRootCharacter L ζ)) (ψ := 1) (k p).1 one_mem_univariateSeriesFunctionSpace fun i => by
    change constantRootCharacter L ζ _ ^ p = 1
    obtain rfl | u := eq_or_ne i (.inl o)
    · simp [constantRootCharacter_generator, ← map_pow, (mem_rootsOfUnity' _ _).1 ζ.2]
    · simp [(dualCocycleData_constantRootCharacter L hA _).v i u])
  have := (k p).2
  rw [show constantRootCharacter L ζ y ^ p = 1 from congrFun e y, e, wordOperator_one, ← map_natCast C] at this
  simpa [(Fact.out : p.Prime).ne_zero, -map_natCast] using this
theorem dual_hom_additive_and_generators : tsL L ∈ evS X ∧ (∀ x y, tsL L (x * y) = tsL L x + tsL L y) ∧ ∀ i, tsL L (M.z i) = if i = .inl o then 1 else 0 := ⟨(hA 1 _).1, fun x y => by
  simp [tsL, coeff_one_mul, constantCoeff_line_character_one_apply L hA], fun i => by
  obtain rfl | u := eq_or_ne i (.inl o)
  · simp [tsL, line_character_generator_eq_C_mul, coeff_one]
  · simp [tsL, (dualCocycleData_line_character L hA _).v i u, coeff_one, u]⟩
theorem one_add_X_smul_derivative_character (ζ) : (1 + PowerSeries.X : PS p Unit) • (fun y => PowerSeries.derivative (R := ℂ_[p]) (L.ch ζ y)) = (fun y => C (tsL L y)) * L.ch ζ := by
  obtain ⟨l1, l2, l3⟩ := dual_hom_additive_and_generators L hA
  have B := dualCocycleData_line_character L hA ζ
  refine sub_eq_zero.1 (twisted_derivation_eq_zero_of_generators M (η := L.ch ζ) (χ := L.ch ζ) (isClosed_zero_set_univariateSeriesFunction (sub_mem (Submodule.smul_mem _ _ (derivative_mem_univariateSeriesFunctions B.m)) (mul_mem_univariateSeriesFunctionSpace (C_comp_mem_univariateSeriesFunctionSpace l1) B.m))) (fun x y => ?_) ?_ fun i => ?_)
  · simp [l2]; ring
  · simp [show tsL L 1 = 0 by simpa using l2 1 1]
  · obtain rfl | u := eq_or_ne i (.inl o)
    · simp [l3, line_character_generator_eq_C_mul, mul_comm]
    · simp [l3, B.v i u, u]
theorem tsT_seriesCharacter_eq_log_mul (ζ y) : tsT an w (L.ch ζ) y = log ℂ_[p] * C (ev w (tsL L) y) * L.ch ζ y := by
  obtain ⟨l1, l2, -⟩ := dual_hom_additive_and_generators L hA
  have B := dualCocycleData_line_character L hA ζ
  have a := congrArg (tsT an w · y) (one_add_X_smul_derivative_character L hA ζ)
  have b := congrFun (one_add_X_smul_derivative_character L hA ζ) y⁻¹
  have c : (1 + PowerSeries.X) * PowerSeries.derivative (R := ℂ_[p]) (log ℂ_[p]) = 1 := by
    ext (_ | n) <;> simp [deriv_log, add_mul, coeff_succ_X_mul, coeff_one, pow_succ]
  have d : L.ch ζ y * L.ch ζ y⁻¹ = 1 := by simp [← map_mul]
  have e : tsL L y⁻¹ = -tsL L y := by have := l2 y y⁻¹; have := l2 1 1; simp only [mul_inv_cancel, mul_one] at *; linear_combination -(by assumption : tsL L 1 = _ + _) - (by assumption : tsL L 1 = _ + tsL L y⁻¹)
  simp only [map_smul, Pi.smul_apply, tsT_derivative, wordOperator_mul_apply an w (C_comp_mem_univariateSeriesFunctionSpace l1) B.m, tsT_C_eq_C_ev an w l1, smul_eq_mul, Pi.mul_apply, e, map_neg] at a b
  have u : (1 + PowerSeries.X : PS p Unit) ≠ 0 := fun z => by simpa using congrArg constantCoeff z
  have z : constantCoeff (tsT an w (L.ch ζ) y) = 0 := by
    have := (tsT_C_eq_C_ev an w (hA ζ 0).1 y).symm.trans (tsT_constantRootCharacter an w L hA ζ y)
    rw [wordOperator_eq_coeffwise_eval an w B.m]
    exact C_injective (this.trans (map_zero _).symm)
  have : tsT an w (L.ch ζ) y * L.ch ζ y⁻¹ = log ℂ_[p] * C (ev w (tsL L) y) := derivative.ext (mul_left_cancel₀ u (by
    simp only [Derivation.leibniz, smul_eq_mul, derivative_C]
    linear_combination tsT an w (L.ch ζ) y * b + L.ch ζ y⁻¹ * a + C (ev w (tsL L) y) * (d - c))) (by simp [z])
  rw [← this, mul_assoc, mul_comm (L.ch ζ y⁻¹), d, mul_one]
theorem mem_evaluation_space_of_twisted_cocycle (ζ) {f : X.F} (c : Continuous f) (h : ∀ x y, f (x * y) = f x + L.ch ζ x 0 * f y) : f ∈ evS X := by
  change ∀ x y, _ = _ + constantCoeff (L.ch ζ x) * _ at h
  have B := dualCocycleData_line_character L hA ζ
  obtain ⟨β, b1, b2, b3⟩ : ∃ β ∈ evS X, (∀ x y, β (x * y) = β x + constantCoeff (L.ch ζ x) * β y) ∧ ∀ i, β (M.z i) = if i = .inl o then 1 else 0 := by
    obtain rfl | u := eq_or_ne ζ 1
    · exact ⟨tsL L, by simpa [constantCoeff_line_character_one_apply L hA] using dual_hom_additive_and_generators L hA⟩
    refine ⟨((ζ.1 : ℂ_[p]) - 1)⁻¹ • fun y => constantCoeff (L.ch ζ y - 1), Submodule.smul_mem _ _ (sub_mem B.m one_mem_univariateSeriesFunctionSpace 0), fun x y => by simp; ring, fun i => ?_⟩
    obtain rfl | v := eq_or_ne i (.inl o)
    · simpa [line_character_generator_eq_C_mul] using inv_mul_cancel₀ (sub_ne_zero.2 fun e => u (by ext; simpa using e))
    · simp [B.v i v, v]
  have m : (∑ k : M.J o, f (M.z k.1) • (fun y => constantCoeff (L.c ζ k y)) + f (M.z (.inl o)) • β) ∈ evS X :=
    add_mem (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (B.n k 0)) (Submodule.smul_mem _ _ b1)
  refine sub_eq_zero.1 (twisted_derivation_eq_zero_of_generators M (η := 1) (χ := fun x => constantCoeff (L.ch ζ x)) (isClosed_eq (c.sub m.choose_spec.choose_spec.2.1) continuous_const) (fun x y => ?_) ?_ fun i => ?_) ▸ m
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h, b2, B.co, map_mul, map_add, Pi.one_apply, mul_add, Finset.sum_add_distrib, mul_left_comm _ (constantCoeff (L.ch ζ x)), ← Finset.mul_sum]
    ring
  · have : ∀ k, L.c ζ k 1 = 0 := fun k => by simpa using B.co k 1 1
    have : f 1 = 0 := by simpa using h 1 1
    have : β 1 = 0 := by simpa using b2 1 1
    simp [*]
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, B.d, b3, apply_ite constantCoeff, map_one, map_zero, mul_ite, mul_one, mul_zero, sum_ite_eq_dite_inl]
    split_ifs with e <;> simp [e]
include an in
theorem ev_twisted_cocycle_constantCoeff (ζ) {f : X.F} (m : f ∈ evS X) (h : ∀ x y, f (x * y) = f x + L.ch ζ x 0 * f y) (x y) : ev w f (x * y) = ev w f x + L.ch ζ x 0 * ev w f y := by
  have := wordOperator_corner_cocycle an w (C_comp_mem_univariateSeriesFunctionSpace m) (dualCocycleData_constantRootCharacter L hA ζ).m (zero_mem _) (zero_mem _) (fun x y => by rw [h]; simp; exact .inl rfl) x y
  simp only [tsT_C_eq_C_ev an w m, tsT_constantRootCharacter an w L hA, map_zero, Pi.zero_apply, zero_mul, add_zero, zero_add, constantRootCharacter_apply, ← map_mul, ← map_add] at this
  exact C_injective this
include an in
theorem mem_words_of_ev_commutator {u v : WordCombination X} (m : u ∈ L.W) (e : ∀ f, HasGeometricDecay f → ev v f = ev u (ev w f) - ev w (ev u f)) : v ∈ L.W := fun ζ f c h => by
  have a := mem_evaluation_space_of_twisted_cocycle L hA ζ c h
  rw [e f a, m ζ f c h, m ζ _ ((ev_ev an w).mem a).choose_spec.choose_spec.2.1 (ev_twisted_cocycle_constantCoeff an w L hA ζ a h)]
  simpa using (ev_ev an w).smul 0 0 (zero_mem _)
end ProPGrothendieck.SurfaceGroupOuterActions.K
