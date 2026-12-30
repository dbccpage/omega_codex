import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Theta.Level
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.SymmetricMatrixCoordinates

set_option autoImplicit false

open scoped MatrixGroups ModularForm UpperHalfPlane Topology
open Complex Matrix Filter MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing
open ModularForm (E₄ E₆)

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Theta

variable {g n : ℕ} {c : Fin g → ℕ}

def HasBlocks {S : Type} [Zero S] (c : Fin g → ℕ) (M : Mat S g) : Prop := ∀ i j, c i ≠ c j → M i j = 0

theorem hasBlocks_iff_commute (Y : Mat ℝ g) : HasBlocks c Y ↔ Commute Y (diagonal fun i => (c i : ℝ)) := by
  rw [commute_iff_eq, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [mul_diagonal, diagonal_mul, mul_comm, mul_eq_mul_right_iff, Nat.cast_inj, or_iff_not_imp_left,
    ne_comm]

open scoped MatrixOrder in
theorem exists_sqrt {Y : Mat ℝ g} (hY : Y.PosDef) (hc : HasBlocks c Y) :
    ∃ A : Mat ℝ g, HasBlocks c A ∧ Aᵀ * A = Y := by
  refine ⟨CFC.sqrt Y, (hasBlocks_iff_commute _).2 ?_, ?_⟩
  · exact ((hasBlocks_iff_commute _).1 hc).cfcₙ_nnreal _
  · rw [← conjTranspose_eq_transpose_of_trivial, (CFC.sqrt_nonneg Y).posSemidef.1.eq,
      CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]

theorem exists_rational {A : Mat ℝ g} (hA : HasBlocks c A) {p : Mat ℝ g → Prop} (h : ∀ᶠ B in 𝓝 A, p B) :
    ∃ B : Mat ℚ g, HasBlocks c B ∧ p (qr B) := by
  have entry (i j) : ∃ u : ℕ → ℚ, (c i ≠ c j → u = 0) ∧ Tendsto (fun k => (u k : ℝ)) atTop (𝓝 (A i j)) := by
    by_cases hij : c i = c j
    · obtain ⟨u, -, -, hu⟩ := Real.exists_seq_rat_strictMono_tendsto (A i j)
      exact ⟨u, absurd hij, hu⟩
    · exact ⟨0, fun _ => rfl, by simp [hA i j hij]⟩
  choose u zero limit using entry
  have : Tendsto (fun k => qr (of fun i j => u i j k)) atTop (𝓝 A) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (limit i)
  obtain ⟨k, hk⟩ := (this.eventually h).exists
  exact ⟨_, fun i j hij => congrFun (zero i j hij) k, hk⟩

theorem exists_curvePeriod {Y : Mat ℝ g} (hY : Y.PosDef) (hc : HasBlocks c Y) {p : Mat ℂ g → Prop}
    (h : ∀ᶠ Ω in 𝓝 (I • cx Y), p Ω) : ∃ A : Mat ℚ g, HasBlocks c A ∧ A.det ≠ 0 ∧ p (curvePeriod A I) := by
  obtain ⟨A, hA, rfl⟩ := exists_sqrt hY hc
  have det : A.det ≠ 0 := by simpa using hY.det_pos.ne'
  have cont : Continuous fun B : Mat ℝ g => I • cx (Bᵀ * B) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_map continuous_ofReal).const_smul I
  obtain ⟨B, hB, hdet, hp⟩ := exists_rational hA
    ((continuous_id.matrix_det.continuousAt.eventually_ne det).and (cont.continuousAt.eventually h))
  refine ⟨B, hB, by rwa [id, qr, ← Rat.cast_det, Rat.cast_ne_zero] at hdet, ?_⟩
  convert hp using 1
  ext i j
  simp [curvePeriod, cx, qr, mul_apply]

theorem exists_imaginary {Z : Lin n g} (hZ : ∀ M, M ∈ Set.range Z ↔ M.IsSymm ∧ HasBlocks c M)
    {F : Mat ℂ g → ℂ} (hF : AnalyticOnNhd ℂ (fun y => F (Z y)) {y | Sieg (Z y)}) {y : Fin n → ℂ}
    (hy : Sieg (Z y)) (hne : F (Z y) ≠ 0) : ∃ w, Sieg (Z w) ∧ F (Z w) ≠ 0 ∧ I • cx ((Z w).map im) = Z w := by
  have range (w) := (hZ _).1 ⟨w, rfl⟩
  obtain ⟨x, hx⟩ := (hZ ((Z y).map fun z => (z.re : ℂ))).2
    ⟨hy.1.map _, fun i j hij => by simp [(range y).2 i j hij]⟩
  let line (t : ℂ) := y - x + t • x
  have entry (t i j) : Z (line t) i j = Z y i j - (Z y i j).re + t * (Z y i j).re := by simp [line, hx]
  have analytic (t) : AnalyticAt ℂ line t := by fun_prop
  have real (t : ℝ) : Sieg (Z (line t)) := ⟨(range _).1, by
    convert hy.2 using 1
    ext i j
    simp [entry]⟩
  by_contra! hcon
  have limit : Tendsto (fun s : ℝ => s * I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using ((continuous_ofReal.mul_const I).continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto_nhdsWithin
      (t := {0}ᶜ) fun s hs => by simpa using hs
  have near : ∀ᶠ t in 𝓝[≠] 0, Sieg (Z (line t)) := nhdsWithin_le_nhds
    ((analytic 0).continuousAt ((LevelRing.Z.sieg_open fun w => (range w).1).mem_nhds (real 0)))
  have zeros : ∃ᶠ t in 𝓝[≠] 0, F (Z (line t)) = 0 := by
    refine limit.frequently ((limit.eventually near).mono fun s hs => ?_).frequently
    refine by_contra fun h => hcon _ hs h ?_
    ext i j
    apply Complex.ext <;> simp [cx, entry]
  have comp : AnalyticOnNhd ℂ (fun t => F (Z (line t))) (Set.range ofReal) := by
    rintro _ ⟨t, rfl⟩
    exact (hF _ (real t)).comp (analytic t)
  have := comp.eqOn_zero_of_preconnected_of_frequently_eq_zero (isPreconnected_range continuous_ofReal)
    ⟨0, rfl⟩ zeros ⟨1, rfl⟩
  exact hne (by simpa [line] using this)

theorem E₆_I : E₆ UpperHalfPlane.I = 0 := by
  have fixed : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.modular_S_smul]
    ext
    simp
  have invariant : ⇑E₆ ∣[(6 : ℤ)] ModularGroup.S = E₆ := E₆.slash_action_eq' _ ⟨ModularGroup.S, rfl⟩
  have := congrFun invariant UpperHalfPlane.I
  rw [ModularForm.SL_slash_apply, fixed, ModularGroup.denom_S, UpperHalfPlane.coe_I,
    show I ^ (-6 : ℤ) = -1 by norm_num [zpow_ofNat, pow_succ]] at this
  linear_combination -this / 2

abbrev algebraics : Subring ℂ := (integralClosure ℚ ℂ).toSubring

theorem inv_natCast_mem (N : ℕ) : (N : ℂ)⁻¹ ∈ algebraics := IsIntegral.inv (natCast_mem algebraics N)

theorem isCoefficientRing_algebraics : IsCoefficientRing algebraics :=
  ⟨fun x hx => isIntegral_trans (A := integralClosure ℚ ℂ) x hx, inv_natCast_mem 6⟩

theorem isIntegral_div (hF : FormsStep) (χ : SL(2, ℚ)) {k : ℤ} {f h : ℍ → ℂ} (hf : IsFormOver algebraics k f)
    (hh : IsFormOver algebraics k h) :
    IsIntegral ℚ (f (toReal χ • UpperHalfPlane.I) / h (toReal χ • UpperHalfPlane.I)) := by
  have facts := hF _ isCoefficientRing_algebraics
  obtain ⟨D, B, hD, hB⟩ := exists_denominator χ.1
  have away : IsIntegralAway D χ := fun a b => ⟨1, B a b, by rw [hB]; field_simp⟩
  obtain ⟨t, ht, four⟩ : ∃ t ≠ (0 : ℂ), t ^ 4 * E₄ UpperHalfPlane.I ∈ algebraics := by
    by_cases zero : E₄ UpperHalfPlane.I = 0
    · exact ⟨1, one_ne_zero, by simp [zero]⟩
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (E₄ UpperHalfPlane.I)⁻¹ four_pos
    exact ⟨t, ne_zero_pow four_ne_zero (ht ▸ inv_ne_zero zero), by simp [ht, zero]⟩
  have value (f) (hf : IsFormOver algebraics k f) :
      IsIntegral ℚ (t ^ k * (f ∣[k] toReal χ) UpperHalfPlane.I) :=
    facts.value k _ _ t (facts.hecke D χ k f hD (inv_natCast_mem D) away hf) ht four (by simp [E₆_I])
  convert (value f hf).mul (value h hh).inv using 1
  rw [← div_eq_mul_inv, mul_div_mul_left _ _ (zpow_ne_zero _ ht), ModularForm.slash_apply,
    ModularForm.slash_apply, mul_div_mul_right _ _ (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))]
  simp [UpperHalfPlane.σ]

theorem finiteDimensional_rat (hF : FormsStep) {A : Mat ℚ g} (hA : A.det ≠ 0) (χ : SL(2, ℚ)) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (rat (curvePeriod A ↑(toReal χ • UpperHalfPlane.I)))) := by
  have finite (Ω : Mat ℂ g) : Finite (rat Ω) :=
    (Set.finite_range fun β : CharacteristicVector₂ (g + g) × CharacteristicVector₂ (g + g) => nul Ω β.1 / nul Ω β.2).subset
      fun _ ⟨β, β', h⟩ => ⟨(β, β'), h.symm⟩
  obtain ⟨N, -, hN⟩ := exists_isFormOver hF hA
  have form (β β') := hN _ 1 isCoefficientRing_algebraics one_ne_zero (inv_natCast_mem N)
    (inv_natCast_mem 1) β β' 0 0
  have zero : rr 1 (0 : Fin (g + g) → ℤ) = 0 := funext fun i => by simp [rr]
  refine IntermediateField.finiteDimensional_adjoin ?_
  rintro _ ⟨β, β', rfl⟩
  simpa only [zero, B.X0_zero, mul_div_assoc, div_self_mul_self', ← div_eq_mul_inv] using
    isIntegral_div hF χ (form β β') (form β' β')

theorem curveStep_of_inRow (hF : FormsStep) (hI : InRow) : CurveStep := by
  intro K₀ n g Φ Z c l _ std fam
  obtain ⟨y, hy⟩ := fam.dom.2.1.nonempty
  obtain ⟨-, H, -, hne, mem⟩ := hI K₀ n g Φ Z c l std fam y hy
  simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map] at hne mem
  generalize MvPolynomial.map (algebraMap K₀ ℂ) H = P at hne mem
  have range (w) := (std.rng.2 _).1 ⟨w, rfl⟩
  obtain ⟨w, hw, hP, imaginary⟩ := exists_imaginary (F := fun Ω => MvPolynomial.eval (nul Ω) P) std.rng.2
    (LevelRing.Z.analyticOnNhd_mvPolynomial_eval₂ (LevelRing.Z.analyticOnNhd_thetaNull₃ (LevelRing.Z.sieg_open fun w => (range w).1) fun _ h => h) P) (std.sieg y hy).1 hne
  have near : ∀ᶠ Ω in 𝓝 (Z w), MvPolynomial.eval (nul Ω) P ≠ 0 :=
    (P.continuous_eval.continuousAt.comp (continuousAt_pi.2 (B.continuousAt_thetaNull hw))).eventually_ne hP
  rw [← imaginary] at near
  obtain ⟨A, blocks, hA, hPA⟩ :=
    exists_curvePeriod (c := c) hw.2 (fun i j hij => by simp [(range w).2 i j hij]) near
  obtain ⟨v, hv⟩ := (std.rng.2 (curvePeriod A 1)).2 ⟨((isSymm_transpose_mul_self A).map _).smul _, by
    intro i j hij
    have : ∑ k, A k i * A k j = 0 := Finset.sum_eq_zero fun k _ =>
      mul_eq_zero.2 ((hij.ne_or_ne (c k)).imp (fun h => blocks k i h.symm) fun h => blocks k j h.symm)
    simp [curvePeriod, mul_apply, this]⟩
  have period (τ : ℂ) : Z (τ • v) = curvePeriod A τ := by simp [hv, curvePeriod]
  refine ⟨A, v, hA, hv, mem _ (period I ▸ sieg_curvePeriod hA UpperHalfPlane.I) (period I ▸ hPA),
    fun χ hχ => ⟨hχ, ?_⟩⟩
  rw [mem_of stk K₀ n g Φ Z c l std fam _ hχ, period]
  have := std.fin
  have := finiteDimensional_rat hF hA χ
  exact IntermediateField.finiteDimensional_sup _ _

end MainClauses.AnabelianReciprocity.ProP.Seeds.Theta
