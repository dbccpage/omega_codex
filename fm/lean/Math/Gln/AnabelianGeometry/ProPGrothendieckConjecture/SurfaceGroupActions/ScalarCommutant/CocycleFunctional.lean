import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.DualCocycles

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix PowerSeries
open scoped Classical
attribute [-simp] Function.comp_apply
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {M : OnePunctureFrame X} {o : Fin M.C.g} (an : LogarithmConvergenceBounds₂) (w : WordCombination X) (κ : ℂ_[p])
def logTwistedSeriesDerivation : Derivation ℂ_[p] (PS p Unit) (PS p Unit) := (C κ * log ℂ_[p] * (1 + PowerSeries.X) : PS p Unit) • PowerSeries.derivative (R := ℂ_[p])
theorem logTwistedSeriesDerivation_apply (f) : logTwistedSeriesDerivation κ f = C κ * log ℂ_[p] * (1 + PowerSeries.X) * PowerSeries.derivative (R := ℂ_[p]) f := rfl
def wordSubDerivationOperator (f : X.Q → PS p Unit) : X.Q → PS p Unit := tsT an w f - (C κ * log ℂ_[p] * (1 + PowerSeries.X) : PS p Unit) • fun y => PowerSeries.derivative (R := ℂ_[p]) (f y)
theorem wordSubDerivationOperator_apply (f y) : wordSubDerivationOperator an w κ f y = tsT an w f y - logTwistedSeriesDerivation κ (f y) := rfl
theorem wordSubDerivationOperator_zero (f) : wordSubDerivationOperator an w 0 f = tsT an w f := by simp [wordSubDerivationOperator]
theorem wordSubDerivationOperator_mem {f} (a : f ∈ univariateSeriesFunctionSpace X) : wordSubDerivationOperator an w κ f ∈ univariateSeriesFunctionSpace X := sub_mem (wordOperator_mem_univariateSeriesFunctionSpace an w a) (Submodule.smul_mem _ _ (derivative_mem_univariateSeriesFunctions a))
theorem wordSubDerivationOperator_tsT_comm {u v : WordCombination X} (e : ∀ f, HasGeometricDecay f → ev v f = ev u (ev w f) - ev w (ev u f)) {f} (a : f ∈ univariateSeriesFunctionSpace X) : wordSubDerivationOperator an w κ (tsT an u f) = tsT an u (wordSubDerivationOperator an w κ f) - tsT an v f := by
  have : tsT an v f = tsT an u (tsT an w f) - tsT an w (tsT an u f) := by
    rw [wordOperator_eq_coeffwise_eval an u (wordOperator_mem_univariateSeriesFunctionSpace an w a), wordOperator_eq_coeffwise_eval an w (wordOperator_mem_univariateSeriesFunctionSpace an u a), wordOperator_eq_coeffwise_eval an u a, wordOperator_eq_coeffwise_eval an v a, wordOperator_eq_coeffwise_eval an w a]
    exact funext fun y => funext fun I => congrFun (e _ (a I)) y
  funext y
  simp [wordSubDerivationOperator, this, tsT_derivative]
theorem DualCocycleData.ex {χ : X.Q →* PS p Unit} {c : M.J o → X.Q → PS p Unit} (B : DualCocycleData χ c) {f : X.Q → PS p Unit} (a : f ∈ univariateSeriesFunctionSpace X) (h : ∀ x y, f (x * y) = f x + χ x * f y) (u : IsUnit (χ (M.z (.inl o)) - 1)) :
    ∃ t, (χ (M.z (.inl o)) - 1) * t = f (M.z (.inl o)) ∧ ∀ y, f y = ∑ k, f (M.z k.1) * c k y + t * (χ y - 1) := by
  obtain ⟨i, e⟩ := u.exists_right_inv
  refine ⟨i * f (M.z (.inl o)), by rw [← mul_assoc, e, one_mul], fun y => ?_⟩
  have := congrFun (B.exp a h) y
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Pi.one_apply] at this
  linear_combination i * this - (f y - ∑ k, f (M.z k.1) * c k y) * e
variable (L : CharacterLine M o)
theorem isUnit_character_generator_sub_one {ζ} (u : ζ ≠ 1) : IsUnit (L.ch ζ (M.z (.inl o)) - 1) ∧ IsUnit (constantRootCharacter L ζ (M.z (.inl o)) - 1) := by
  have : (ζ.1 : ℂ_[p]) - 1 ≠ 0 := sub_ne_zero.2 fun e => u (by ext; simpa using e)
  constructor <;> simpa [isUnit_iff_constantCoeff, line_character_generator_eq_C_mul, constantRootCharacter_generator] using this
theorem line_character_one_sub_one_eq_X : L.ch 1 (M.z (.inl o)) - 1 = PowerSeries.X := by simp [line_character_generator_eq_C_mul]
variable (hA : ∀ ζ I, (HasGeometricDecay fun y => L.ch ζ y I) ∧ ∀ k, HasGeometricDecay fun y => L.c ζ k y I)
include hA
theorem word_matrix_eq_wordOperator_cocycle (ζ m k) : L.A ζ w m k = tsT an w (L.c ζ k) (M.z m.1) := by rw [wordOperator_eq_coeffwise_eval an w ((dualCocycleData_line_character L hA ζ).n k)]; rfl
theorem word_matrix_eq_wordSubDerivationOperator (ζ m k) : L.A ζ w m k = wordSubDerivationOperator an w κ (L.c ζ k) (M.z m.1) := by rw [word_matrix_eq_wordOperator_cocycle an w L hA, wordSubDerivationOperator_apply, (L.val ζ _).2]; split_ifs <;> simp
theorem wordOperator_const_cocycle_eq_C_constantCoeff (ζ m k) : tsT an w (tsW L ζ k) (M.z m.1) = C (constantCoeff (L.A ζ w m k)) := tsT_C_eq_C_ev an w ((hA ζ 0).2 k) _
theorem tsT_tsW_twisted_cocycle (ζ k x y) : tsT an w (tsW L ζ k) (x * y) = tsT an w (tsW L ζ k) x + constantRootCharacter L ζ x * tsT an w (tsW L ζ k) y := by
  have B := dualCocycleData_constantRootCharacter L hA ζ
  simpa [tsT_constantRootCharacter an w L hA] using wordOperator_corner_cocycle an w (B.n k) B.m (zero_mem _) (zero_mem _) (by simpa using B.co k) x y
theorem ev_tsL_and_tsT_tsW_eq_zero (m : w ∈ L.W) : ev w (tsL L) = (0 : ℂ_[p]) • tsL L ∧ ∀ ζ k, tsT an w (tsW L ζ k) = 0 :=
  ⟨(m 1 _ ((L.con 1 _).1) fun x y => ((dual_hom_additive_and_generators L hA).2.1 x y).trans (by rw [show L.ch 1 x 0 = 1 from constantCoeff_line_character_one_apply L hA x, one_mul]; rfl)).trans (zero_smul _ _).symm, fun ζ k => funext fun y =>
    (tsT_C_eq_C_ev an w ((hA ζ 0).2 k) y).trans (by rw [m ζ _ ((L.con ζ 0).2 k) fun x y => by change constantCoeff _ = constantCoeff _ + constantCoeff _ * constantCoeff _; simp [L.cocycleIdentity₂]]; simp)⟩
variable {w κ} (hl : ev w (tsL L) = κ • tsL L)
include hl
theorem wordOperator_character_eq_logTwisted (ζ y) : tsT an w (L.ch ζ) y = logTwistedSeriesDerivation κ (L.ch ζ y) := by
  have := congrFun (one_add_X_smul_derivative_character L hA ζ) y
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at this
  rw [tsT_seriesCharacter_eq_log_mul an w L hA, hl, logTwistedSeriesDerivation_apply, mul_assoc _ (1 + _), this]
  simp; ring
theorem wordSubDerivationOperator_corner_cocycle (ζ) {f η α} (a : f ∈ univariateSeriesFunctionSpace X) (c : η ∈ univariateSeriesFunctionSpace X) (d : α ∈ univariateSeriesFunctionSpace X) (h : ∀ x y, f (x * y) = f x + L.ch ζ x * f y + η x * α y) (x y) :
    wordSubDerivationOperator an w κ f (x * y) = wordSubDerivationOperator an w κ f x + L.ch ζ x * wordSubDerivationOperator an w κ f y + (wordSubDerivationOperator an w κ η x * α y + η x * wordSubDerivationOperator an w κ α y) := by
  simp only [wordSubDerivationOperator_apply, wordOperator_corner_cocycle an w a (dualCocycleData_line_character L hA ζ).m c d h, h, wordOperator_character_eq_logTwisted an L hA hl, map_add, Derivation.leibniz, smul_eq_mul]
  ring
theorem wordSubDerivationOperator_cocycle (ζ) {f} (a : f ∈ univariateSeriesFunctionSpace X) (h : ∀ x y, f (x * y) = f x + L.ch ζ x * f y) (x y) : wordSubDerivationOperator an w κ f (x * y) = wordSubDerivationOperator an w κ f x + L.ch ζ x * wordSubDerivationOperator an w κ f y := by
  simpa using wordSubDerivationOperator_corner_cocycle an L hA hl ζ a (zero_mem _) (zero_mem _) (by simpa using h) x y
theorem wordSubDerivationOperator_mul_character (ε ζ l) : wordSubDerivationOperator an w κ (tsW L ε l * L.ch ζ) = tsT an w (tsW L ε l) * L.ch ζ := funext fun y => by
  rw [wordSubDerivationOperator_apply, wordOperator_mul_apply an w ((dualCocycleData_constantRootCharacter L hA ε).n l) (dualCocycleData_line_character L hA ζ).m, wordOperator_character_eq_logTwisted an L hA hl]
  simp [tsW, logTwistedSeriesDerivation_apply]
theorem wordOperator_generator_eq_sum_word_matrix {f} (a : f ∈ univariateSeriesFunctionSpace X) (h : ∀ x y, f (x * y) = f x + L.ch 1 x * f y) (m : M.J o) : tsT an w f (M.z m.1) = ∑ k, L.A 1 w m k * f (M.z k.1) := by
  simp only [word_matrix_eq_wordOperator_cocycle an w L hA]
  exact (dualCocycleData_line_character L hA 1).star an w a h (line_character_one_sub_one_eq_X L ▸ X_ne_zero) (by rw [wordOperator_character_eq_logTwisted an L hA hl, (dualCocycleData_line_character L hA 1).v _ m.2]; simp)
variable {ε : rootsOfUnity p ℂ_[p]} (e1 : ε ≠ 1) {d : M.J o → M.J o → X.Q → PS p Unit}
  (hd : ∀ l k, d l k ∈ univariateSeriesFunctionSpace X ∧ (∀ i, d l k (M.z i) = 0) ∧ ∀ x y, d l k (x * y) = d l k x + L.ch 1 x * d l k y + (tsW L ε l * L.ch ε⁻¹) x * L.c ε⁻¹ k y)
include e1 hd
theorem wordSubDerivationOperator_corner_decomposition (l k) : ∃ t μ g, (L.ch ε⁻¹ (M.z (.inl o)) - 1) * t = wordSubDerivationOperator an w κ (L.c ε⁻¹ k) (M.z (.inl o)) ∧ (constantRootCharacter L ε (M.z (.inl o)) - 1) * μ = tsT an w (tsW L ε l) (M.z (.inl o)) ∧ g ∈ univariateSeriesFunctionSpace X ∧
    (∀ x y, g (x * y) = g x + L.ch 1 x * g y) ∧ wordSubDerivationOperator an w κ (d l k) = ∑ j, tsT an w (tsW L ε l) (M.z j.1) • d j k + ∑ j, L.A ε⁻¹ w j k • d l j + t • (tsW L ε l * L.ch ε⁻¹) - μ • L.c ε⁻¹ k + g := by
  have B := dualCocycleData_line_character L hA ε⁻¹
  have D := dualCocycleData_constantRootCharacter L hA ε
  obtain ⟨t, t1, t2⟩ := B.ex (wordSubDerivationOperator_mem an w κ (B.n k)) (wordSubDerivationOperator_cocycle an L hA hl _ (B.n k) (B.co k)) (isUnit_character_generator_sub_one L (inv_ne_one.2 e1)).1
  obtain ⟨μ, m1, m2⟩ := D.ex (wordOperator_mem_univariateSeriesFunctionSpace an w (D.n l)) (tsT_tsW_twisted_cocycle an w L hA ε l) (isUnit_character_generator_sub_one L e1).2
  have q := mul_mem_univariateSeriesFunctionSpace (D.n l) B.m
  refine ⟨t, μ, _, t1, m1, ?_, fun x y => ?_, (add_sub_cancel _ _).symm⟩
  · exact sub_mem (wordSubDerivationOperator_mem an w κ (hd l k).1) (sub_mem (add_mem (add_mem (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hd _ _).1) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hd _ _).1))
      (Submodule.smul_mem _ _ q)) (Submodule.smul_mem _ _ (B.n k)))
  have a := wordSubDerivationOperator_corner_cocycle an L hA hl 1 (hd l k).1 q (B.n k) (hd l k).2.2 x y
  rw [wordSubDerivationOperator_mul_character an L hA hl, t2 y, Pi.mul_apply, m2 x] at a
  simp only [← word_matrix_eq_wordSubDerivationOperator an w κ L hA] at a
  have s1 : ∀ r : M.J o → PS p Unit, ∑ j, r j * d j k (x * y) = ∑ j, r j * d j k x + L.ch 1 x * ∑ j, r j * d j k y + (∑ j, r j * tsW L ε j x) * L.ch ε⁻¹ x * L.c ε⁻¹ k y := fun r => by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, (hd _ _).2.2, Pi.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have s2 : ∀ r : M.J o → PS p Unit, ∑ j, r j * d l j (x * y) = ∑ j, r j * d l j x + L.ch 1 x * ∑ j, r j * d l j y + tsW L ε l x * L.ch ε⁻¹ x * ∑ j, r j * L.c ε⁻¹ j y := fun r => by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, (hd _ _).2.2, Pi.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.mul_apply, a, s1, s2, B.co, D.co, map_mul, seriesCharacter_one_eq_mul L hA ε x]
  ring
omit hl in
theorem exists_functional_killing_cocycles (s : PS p Unit) (S : M.J o → Matrix (M.J o) (M.J o) (PS p Unit)) : ∃ Γ : (X.Q → PS p Unit) →ₗ[PS p Unit] M.J o → PS p Unit,
    (∀ g, (∀ x y, g (x * y) = g x + L.ch 1 x * g y) → ∀ m, Γ g m = s * (L.ch ε⁻¹ (M.z (.inl o)) - 1) * g (M.z m.1)) ∧ (∀ g, (∀ x y, g (x * y) = g x + L.ch ε⁻¹ x * g y) → Γ g = 0) ∧
    (∀ g, (∀ x y, g (x * y) = g x + constantRootCharacter L ε x * g y) → Γ (g * L.ch ε⁻¹) = 0) ∧ ∀ l k m, Γ (d l k) m = -S l m k := by
  obtain ⟨δ, hδ⟩ : ∃ δ : X.Q → X.Q → (X.Q → PS p Unit) →ₗ[PS p Unit] PS p Unit, ∀ x y f, δ x y f = f (x * y) - f x - L.ch 1 x * f y :=
    ⟨fun x y => .proj (x * y) - .proj x - L.ch 1 x • .proj y, fun _ _ _ => rfl⟩
  obtain ⟨i, e⟩ := ((isUnit_character_generator_sub_one L e1).2.mul ((Group.isUnit (M.z (.inl o))).map (L.ch ε⁻¹))).exists_right_inv
  have v := fun ζ (m : M.J o) => (dualCocycleData_line_character L hA ζ).v _ m.2
  have v' := fun m : M.J o => (dualCocycleData_constantRootCharacter L hA ε).v _ m.2
  have r := seriesCharacter_one_eq_mul L hA ε (M.z (.inl o))
  refine ⟨.pi fun m => s • ((L.ch ε⁻¹ (M.z (.inl o)) - 1) • (.proj (M.z m.1) + i • δ (M.z (.inl o)) (M.z m.1)) - δ (M.z m.1) (M.z (.inl o))) - ∑ l, ∑ j, S l m j • δ (M.z l.1) (M.z j.1),
    fun g h m => by simp [hδ, h, mul_assoc], fun g h => funext fun m => ?_, fun g h => funext fun m => ?_, fun l k m => ?_⟩
  · simp [hδ, h, v, r]
    exact .inr (by linear_combination -(L.ch ε⁻¹ (M.z (.inl o)) - 1) * g (M.z m.1) * e)
  · simp [hδ, h, v, v', r]
    exact .inr (by ring)
  · simp [hδ, (hd l k).2, v, (dualCocycleData_constantRootCharacter L hA ε).d, (dualCocycleData_line_character L hA _).d, l.2.symm, k.2.symm, Subtype.val_inj]
end ProPGrothendieck.SurfaceGroupOuterActions.K
