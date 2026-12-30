import Gln.AutomorphicForms.GeneralLinear.SmoothVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.GardingDensity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def RtH : G k n →* (AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) where
  toFun := RightTranslationOperator₂
  map_one' := by ext φ g; exact congrArg φ (mul_one g)
  map_mul' y y' := by ext φ g; exact congrArg φ (mul_assoc g y y').symm
variable (k n) in
def pE : GL (Fin n) (EE k) →* (AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) := RtH.comp jE
theorem norm_rightTranslate_le₄ (y : G k n) (φ) : ‖RightTranslationOperator₂ y φ‖ ≤ ‖φ‖ := BoundedContinuousFunction.norm_compContinuous_le φ _
theorem translateDifference_auxiliary_condition : SmoothVectorOrbitMap.Mod (pE k n) :=
  ⟨1, 0, fun g => ContinuousLinearMap.opNorm_le_bound _ (by simp) fun φ => (norm_rightTranslate_le₄ _ φ).trans_eq (by simp)⟩
theorem smooth_iff_orbit_smooth {w : AdelicBoundedContinuous k n} : IsSmoothVector₃ w ↔ SmoothVectorOrbitMap.IsSmoothVector₂ (pE k n) w :=
  ⟨fun h r => (h.contDiffAt (SmoothVectorOrbitMap.nh 1)).of_le (by exact_mod_cast le_top),
    fun h => contDiffOn_infty.2 fun r _ ⟨g, e⟩ => e ▸ (h.at g r).contDiffWithinAt⟩
theorem norm_rightTranslate_sub_one_pow_le (y : G k n) (N : ℕ) (w) : ‖((RightTranslationOperator₂ y - 1) ^ N) w‖ ≤ 2 ^ N * ‖w‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', pow_succ']
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_rightTranslate_le₄ y _).trans ih) ih).trans_eq (by ring))
theorem pN_le_of_norm_translate_difference_le {N : ℕ} {w : AdelicBoundedContinuous k n} {C : ℝ} (C0 : 0 ≤ C) (h : ∀ y, ‖((RightTranslationOperator₂ (jE y) - 1) ^ N) w‖ ≤ C * ‖y.val - 1‖ ^ N) : pN N w ≤ C :=
  Real.iSup_le (fun y => div_le_of_le_mul₀ (by positivity) C0 (h y)) C0
theorem pN_nonneg₂ (N : ℕ) (w : AdelicBoundedContinuous k n) : 0 ≤ pN N w := Real.iSup_nonneg fun _ => by positivity
theorem sup_le {Y : Type} {f r : Y → ℝ} {C ε B : ℝ} {N : ℕ} (e0 : 0 < ε) (r0 : ∀ y, 0 ≤ r y) (B0 : 0 ≤ B) (b : ∀ y, f y ≤ B)
    (h : ∀ y, r y < ε → f y ≤ C * r y ^ N) (y) : f y ≤ (⨆ y, f y / r y ^ N) * r y ^ N := by
  rcases (pow_nonneg (r0 y) N).eq_or_lt with c | c
  · simpa only [← c, mul_zero] using h y (by rwa [eq_zero_of_pow_eq_zero c.symm])
  refine (div_le_iff₀ c).1 (le_ciSup (f := fun y => f y / r y ^ N) ⟨max |C| (B / ε ^ N), ?_⟩ y)
  rintro _ ⟨y, rfl⟩
  have := r0 y
  rcases lt_or_ge (r y) ε with a | a
  · exact le_max_of_le_left (div_le_of_le_mul₀ (by positivity) (abs_nonneg _) ((h y a).trans (by gcongr; exact le_abs_self C)))
  · exact le_max_of_le_right (div_le_div₀ B0 (b y) (pow_pos e0 N) (pow_le_pow_left₀ e0.le a N))
theorem norm_difference_pow_le_of_smooth {w : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ w) (N : ℕ) (y) : ‖((RightTranslationOperator₂ (jE y) - 1) ^ N) w‖ ≤ pN N w * ‖y.val - 1‖ ^ N := by
  obtain ⟨C, ε, e0, h⟩ := SmoothVectorOrbitMap.fd N _ (pE k n) w translateDifference_auxiliary_condition (smooth_iff_orbit_smooth.1 s)
  exact sup_le (f := fun y => ‖((RightTranslationOperator₂ (jE y) - 1) ^ N) w‖) (r := fun y => ‖y.val - 1‖) e0 (fun _ => norm_nonneg _)
    (by positivity) (fun y => norm_rightTranslate_sub_one_pow_le _ N w) h y
theorem sub_one_pow_apply_of_intertwines {L P Q : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n} (h : L * P = Q * L) (N : ℕ) (w) : ((Q - 1) ^ N) (L w) = L (((P - 1) ^ N) w) :=
  (DFunLike.congr_fun ((SemiconjBy.sub_right h (.one_right L)).pow_right N).eq w).symm
theorem rtA : AllRightTranslationProperties := fun k _ _ n => ⟨fun _ _ _ => rfl, ⟨RtH.map_one, RtH.map_mul⟩, fun y φ => (norm_rightTranslate_le₄ y φ).antisymm (by
    have := norm_rightTranslate_le₄ y⁻¹ (RightTranslationOperator₂ y φ)
    rwa [show RightTranslationOperator₂ y⁻¹ (RightTranslationOperator₂ y φ) = φ by ext g; exact congrArg φ (inv_mul_cancel_right g y)] at this), fun L φ h s =>
  ⟨((L.restrictScalars ℝ).contDiff.comp_contDiffOn s).congr fun y (hy : IsUnit y) => by
      simpa [orb, hy] using (DFunLike.congr_fun (h hy.unit) φ).symm,
    fun N => pN_le_of_norm_translate_difference_le (mul_nonneg (norm_nonneg _) (pN_nonneg₂ _ _)) fun y => by
      rw [sub_one_pow_apply_of_intertwines (h y), mul_assoc]; exact L.le_opNorm_of_le (norm_difference_pow_le_of_smooth s N y)⟩⟩
theorem norm_difference_pow_translate_le_of_smooth {w : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ w) (N : ℕ) (a y) :
    ‖((RightTranslationOperator₂ (jE y) - 1) ^ N) (RightTranslationOperator₂ (jE a) w)‖ ≤ pN N w * (‖a.inv‖ * ‖a.val‖) ^ N * ‖y.val - 1‖ ^ N := by
  rw [sub_one_pow_apply_of_intertwines (L := RightTranslationOperator₂ (jE a)) (Q := RightTranslationOperator₂ (jE y)) (P := RightTranslationOperator₂ (jE (a⁻¹ * y * a))) (show pE k n a * pE k n _ = pE k n y * pE k n a by
    rw [← map_mul, ← map_mul]; group), mul_assoc (pN N w), ← mul_pow]
  refine (norm_rightTranslate_le₄ _ _).trans ((norm_difference_pow_le_of_smooth s N _).trans ?_)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ N) (pN_nonneg₂ _ _)
  rw [show (a⁻¹ * y * a).val - 1 = a.inv * (y.val - 1) * a.val by rw [mul_sub, sub_mul, mul_one, a.inv_val]; rfl, mul_right_comm]
  exact norm_mul₃_le

theorem comm (C : AdelicGLComponentProperties k n) {y : G k n} (h : glInfiniteComponent y = 1) (a) : y * jE a = jE a * y :=
  C.ext _ _ (by simp [h]) fun v => by simp [(C.jE a).2]
theorem jE_col_eq_col_einf (l) (x : Fin l → EE k) : (jE (RankinSelbergDefinitions.col l x) : G k n) = RankinSelbergDefinitions.col l (infiniteInclusion ∘ x) := Units.ext (Matrix.ext fun a b => by
  simp only [jE, emb, RankinSelbergDefinitions.col, uni, blk, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, add_sub_cancel_left, Matrix.add_apply, Matrix.map_apply,
    Matrix.of_apply, Function.comp]
  split_ifs <;> simp)
theorem unipotent_archimedean_inclusion {y : GL (Fin n) (EE k)} (h : Uni y) : Uni (jE y : G k n) := fun a b c => by
  simp only [jE, emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, h a b c, Matrix.one_apply,
    sub_self, map_zero, add_zero]
theorem lst_eq_apply_last₂ {α : Type} [AddCommMonoid α] (x : Fin (n + 1) → α) : lastEntry x = x (.last n) := by
  simp [lastEntry, Fin.sum_univ_castSucc, Nat.ne_of_lt]
theorem last_comp_addHom {α β F : Type} [AddCommMonoid α] [AddCommMonoid β] [FunLike F α β] [AddMonoidHomClass F α β] (f : F) (x : Fin n → α) :
    lastEntry (f ∘ x) = f (lastEntry x) := by simp [lastEntry, apply_ite f]
theorem archimedeanCharacter_eq_fourierChar_trace (x : EE k) : ee x = 𝐞 (Algebra.trace ℝ (EE k) x) := by
  rw [ee, Real.fourierChar_apply]; congr 1; push_cast; ring
theorem eq_zero_of_trace_mul_eq_zero₄ {x : EE k} (h : ∀ y, Algebra.trace ℝ (EE k) (x * y) = 0) : x = 0 := by
  have e : x * x⁻¹ * x = x := by ext <;> simp [mul_inv_mul_cancel]
  have : IsIdempotentElem (Algebra.lmul ℝ (EE k) (x * x⁻¹)) := .map (show _ * _ = _ by rw [← mul_assoc, e]) _
  rw [← e]
  exact DFunLike.congr_fun (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero this (h _)) x
theorem psi_archimedean_inclusion (B : AdeleComponentProperties k) (P : St_psi) (t : EE k) : psi (infiniteInclusion t) = ee t := by
  rw [(P k).2.2.2.2 _ fun v => by simp [(B.infiniteEmbeddingComponents t).2], (B.infiniteEmbeddingComponents t).1]
theorem lin {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Y →ₗ[ℝ] Z) : (∀ r : ℕ, ContDiff ℝ r f) ∧ ∃ K, 0 ≤ K ∧ ∀ x, ‖f x‖ ≤ K * ‖x‖ :=
  ⟨fun _ => f.toContinuousLinearMap.contDiff, _, norm_nonneg _, f.toContinuousLinearMap.le_opNorm⟩
theorem coefficient_rightTranslate [AdeleTopologyProperties k] {c : k} (h : CoefficientOperatorProperties k n c) (p y) (w : AdelicBoundedContinuous k n) (g) : co c p (RightTranslationOperator₂ y w) g = co c p w (g * y) := h.rt p w y g

end GeneralLinearForms.Proofs₂.NearIdentityTestVectors
