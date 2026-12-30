import Gln.Functoriality.TensorProducts.PairFamilies.LinearOperations
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.P
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections SymplecticTransfer
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem integrable_jacquet_of_strictAnti_rev {χ : Fin n → 𝕜 → ℂ} {f : G 𝕜 n → ℂ} {μ : Fin n → ℝ} (hf : IsLowerBorelSection χ f)
    (hχ : ∀ a x, x ≠ 0 → ‖χ a x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * μ a)) (hs : StrictAnti (μ ∘ Fin.rev)) (g : G 𝕜 n) :
    Integrable (fun Y : NP n → 𝕜 => f (uN Y * g)) volume := by
  obtain ⟨C, hC⟩ := G4.K_bd hf.1
  have hi : Integrable fun Y : ArchimedeanWhittakerTheory.Jac.AboveDiagonalIndex₃ n → 𝕜 => ph (μ ∘ Fin.rev) (Jn n 𝕜 * ArchimedeanWhittakerTheory.Jac.uG Y) := by
    have := gk0 𝕜 n (μ ∘ Fin.rev) hs
    simpa only [uN_eq_uG] using this
  obtain ⟨B, hB, hb⟩ := G4.lintegral_unipotent_le_sphericalSection (G4.low_norm_of_lsec hf hχ) hC ENNReal.ofReal_ne_top hi
  refine ⟨(hf.1.comp (ArchimedeanWhittakerTheory.GaugeTorusIntegral.continuous_unipotentOfCoordinates₂.mul continuous_const)).aestronglyMeasurable, ?_⟩
  show ∫⁻ Y, ‖f (uN Y * g)‖ₑ < ∞
  simp only [← ofReal_norm, uN_eq_uG]
  exact lt_of_le_of_lt (hb g) (ENNReal.mul_lt_top hB.lt_top ENNReal.ofReal_lt_top)
theorem int_ps {f : G 𝕜 n → ℂ} {g : G 𝕜 n} (h : Integrable (fun Y : NP n → 𝕜 => f (uN Y * g)) volume) (b : Bool) :
    Integrable (fun Y : NP n → 𝕜 => f (uN Y * g) * ps (!b) (supA (uN Y).val)) volume := by
  refine h.norm.mono' (h.1.mul ((ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.ps_c _).comp (ArchimedeanWhittakerTheory.GodementSections.GodementUnfolding.sup_cont'.comp ArchimedeanWhittakerTheory.GaugeTorusIntegral.continuous_unipotentOfCoordinates₂)).aestronglyMeasurable) (.of_forall fun Y => ?_)
  rw [norm_mul, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂.norm_additiveCharacter, mul_one]
theorem jac_add {f f' : G 𝕜 n → ℂ} {g : G 𝕜 n} (h : Integrable (fun Y : NP n → 𝕜 => f (uN Y * g)) volume)
    (h' : Integrable (fun Y : NP n → 𝕜 => f' (uN Y * g)) volume) (b : Bool) :
    LowerBorelJacquetIntegral b (f + f') g = LowerBorelJacquetIntegral b f g + LowerBorelJacquetIntegral b f' g := by
  unfold LowerBorelJacquetIntegral
  rw [← integral_add (int_ps h b) (int_ps h' b)]
  exact integral_congr_ae (.of_forall fun Y => by simp only [Pi.add_apply]; ring)
theorem jac_smul (c : ℂ) (f : G 𝕜 n → ℂ) (b : Bool) (g : G 𝕜 n) : LowerBorelJacquetIntegral b (c • f) g = c * LowerBorelJacquetIntegral b f g := by
  unfold LowerBorelJacquetIntegral
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun Y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
theorem sa_far {m : ℕ} (q d : Fin m → ℝ) (hd : StrictAnti d) : ∃ T : ℝ, ∀ x : ℝ, T < x → StrictAnti fun a => q a + x * d a := by
  refine ⟨∑ a, ∑ a', |(q a' - q a) / (d a - d a')|, fun x hx a a' h => ?_⟩
  have d0 : 0 < d a - d a' := sub_pos.2 (hd h)
  have le : (q a' - q a) / (d a - d a') ≤ ∑ a, ∑ a', |(q a' - q a) / (d a - d a')| :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun a' => |(q a' - q a) / (d a - d a')|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a')).trans (Finset.single_le_sum (f := fun a => ∑ a', |(q a' - q a) / (d a - d a')|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)))
  have := (div_lt_iff₀ d0).1 (le.trans_lt hx)
  show q a' + x * d a' < q a + x * d a
  nlinarith
variable {C : CF 𝕜} {b : Bool}
theorem norm_lineCharacter (p : Fin n → PP C) (d : Fin n → ℝ) (τ : ℂ) (a : Fin n) {x : 𝕜} (hx : x ≠ 0) :
    ‖inducingCharacterOnLine C p d τ a x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * ((p a.rev).2 + τ * (d a.rev : ℝ)).re) := G4.norm_characterFamily_eq_rpow C _ _ hx
theorem exists_strictAnti_re_line_exponent (p : Fin n → PP C) {d : Fin n → ℝ} (hd : StrictAnti d) : ∃ T : ℝ, ∀ τ : ℂ, T < τ.re →
    StrictAnti ((fun a => ((p a.rev).2 + τ * (d a.rev : ℝ)).re) ∘ Fin.rev) := by
  obtain ⟨T, hT⟩ := sa_far (fun a => (p a).2.re) d hd
  refine ⟨T, fun τ hτ => ?_⟩
  have := hT τ.re hτ
  convert this using 1
  funext a
  simp [Fin.rev_rev]
theorem WhittakerPairFamily.integrable_jacquet_of_re_large {p : Fin n → PP C} {d : Fin n → ℝ} {f V : ℂ → Fn 𝕜 n} (h : WhittakerPairFamily₂ C b p d f V) (hd : StrictAnti d) :
    ∃ T : ℝ, ∀ τ : ℂ, T < τ.re → ∀ g, Integrable (fun Y : NP n → 𝕜 => f τ (uN Y * g)) volume := by
  obtain ⟨T, hT⟩ := exists_strictAnti_re_line_exponent p hd
  exact ⟨T, fun τ hτ g => FontaineMazurTheory.Z.P.integrable_jacquet_of_strictAnti_rev (h.sec τ) (fun a x hx => norm_lineCharacter p d τ a hx) (hT τ hτ) g⟩
theorem WhittakerPairFamily.rt' (hB : FamilyClosure) {p : Fin n → PP C} {d : Fin n → ℝ} {f V : ℂ → Fn 𝕜 n} (h : WhittakerPairFamily₂ C b p d f V) (x : G 𝕜 n) :
    WhittakerPairFamily₂ C b p d (fun τ => rt x (f τ)) fun τ => rt x (V τ) := by
  refine ⟨fun τ => ⟨(h.sec τ).1.comp (continuous_id.mul continuous_const), fun b' g hb => ?_⟩, ?_, fun g => h.fh _,
    (hB 𝕜 C n b ℂ V h.fam).2.1 (fun _ => x) continuous_const, fun g => h.vh _, ?_⟩
  · simp only [SymplecticTransfer.rt, mul_assoc]; exact (h.sec τ).2 b' (g * x) hb
  · show Continuous fun q : ℂ × G 𝕜 n => f q.1 (q.2 * x)
    exact h.fc.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))
  · obtain ⟨τ₀, hτ⟩ := h.jac
    exact ⟨τ₀, fun τ hτ' => funext fun g => by rw [hτ τ hτ']; simp only [SymplecticTransfer.rt, LowerBorelJacquetIntegral, mul_assoc]⟩
theorem WhittakerPairFamily.smul' {p : Fin n → PP C} {d : Fin n → ℝ} {f V : ℂ → Fn 𝕜 n} (h : WhittakerPairFamily₂ C b p d f V) (c : ℂ) :
    WhittakerPairFamily₂ C b p d (fun τ => c • f τ) fun τ => c • V τ := by
  refine ⟨fun τ => ⟨continuous_const.mul (h.sec τ).1, fun b' g hb => ?_⟩, continuous_const.mul h.fc,
    fun g => (h.fh g).const_mul c, FontaineMazurTheory.Z.P.Fam.smul h.fam c, fun g => (h.vh g).const_mul c, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, (h.sec τ).2 b' g hb]; ring
  · obtain ⟨τ₀, hτ⟩ := h.jac
    exact ⟨τ₀, fun τ hτ' => funext fun g => by rw [hτ τ hτ', Pi.smul_apply, smul_eq_mul, jac_smul]⟩
theorem WhittakerPairFamily.add' {p : Fin n → PP C} {d : Fin n → ℝ} (hd : StrictAnti d) {f V f' V' : ℂ → Fn 𝕜 n} (h : WhittakerPairFamily₂ C b p d f V)
    (h' : WhittakerPairFamily₂ C b p d f' V') : WhittakerPairFamily₂ C b p d (fun τ => f τ + f' τ) fun τ => V τ + V' τ := by
  refine ⟨fun τ => ⟨(h.sec τ).1.add (h'.sec τ).1, fun b' g hb => ?_⟩, h.fc.add h'.fc,
    fun g => (h.fh g).add (h'.fh g), FontaineMazurTheory.Z.P.Fam.add h.fam h'.fam, fun g => (h.vh g).add (h'.vh g), ?_⟩
  · simp only [Pi.add_apply, (h.sec τ).2 b' g hb, (h'.sec τ).2 b' g hb]; ring
  · obtain ⟨τ₁, h1⟩ := h.jac
    obtain ⟨τ₂, h2⟩ := h'.jac
    obtain ⟨τ₃, h3⟩ := FontaineMazurTheory.Z.P.WhittakerPairFamily.integrable_jacquet_of_re_large h hd
    obtain ⟨τ₄, h4⟩ := FontaineMazurTheory.Z.P.WhittakerPairFamily.integrable_jacquet_of_re_large h' hd
    refine ⟨max (max τ₁ τ₂) (max τ₃ τ₄), fun τ hτ => funext fun g => ?_⟩
    have a1 : τ₁ < τ.re := lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_left _ _)) hτ
    have a2 : τ₂ < τ.re := lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_left _ _)) hτ
    have a3 : τ₃ < τ.re := lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_right _ _)) hτ
    have a4 : τ₄ < τ.re := lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_right _ _)) hτ
    rw [Pi.add_apply, h1 τ a1, h2 τ a2]
    exact (jac_add (h3 τ a3 g) (h4 τ a4 g) b).symm
theorem WhittakerPairFamily.tilde_pairFamily (hB : FamilyClosure) (L : LF C) {p : Fin n → PP C} {d : Fin n → ℝ} {f V : ℂ → Fn 𝕜 n} (h : WhittakerPairFamily₂ C b p d f V) :
    WhittakerPairFamily₂ C (!b) (fun a => L.du (p a.rev)) (fun a => -d a.rev) (fun τ => contragredientWhittaker (f τ)) fun τ => contragredientWhittaker (V τ) := by
  refine ⟨fun τ => LSec_til (fun a => C.qc _ _) (fun a x hx => ?_) (h.sec τ), ?_, fun g => h.fh _,
    (hB 𝕜 C n b ℂ V h.fam).2.2.1, fun g => h.vh _, ?_⟩
  · have e := congrFun (L.inv (p a).1 ((p a).2 + τ * (d a : ℝ))) x
    simp only [inducingCharacterOnLine, Fin.rev_rev, LF.du] at e ⊢
    rw [e]
    congr 1
    push_cast; ring
  · show Continuous fun q : ℂ × G 𝕜 n => f q.1 (Jn n 𝕜 * tr q.2)
    exact h.fc.comp (continuous_fst.prodMk (continuous_const.mul (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_cont.comp continuous_snd)))
  · obtain ⟨τ₀, hτ⟩ := h.jac
    exact ⟨τ₀, fun τ hτ' => funext fun g => by rw [hτ τ hτ']; exact til_jacquetIntegral b (f τ) g⟩
theorem WhittakerPairFamily.zero' (p : Fin 0 → PP C) (d : Fin 0 → ℝ) : WhittakerPairFamily₂ C b (n := 0) p d (fun _ _ => 1) fun _ _ => 1 := by
  have s0 : ∀ u : G 𝕜 0, supA u.val = 0 := fun u => by simp [supA]
  refine ⟨fun τ => ⟨continuous_const, fun b g hb => by simp⟩, continuous_const, fun g => differentiable_const _,
    ⟨fun y u hu g => ?_, continuous_const, fun S hS => ⟨0, le_rfl, fun N => ⟨1, fun y hy g => by simp [gg]⟩⟩⟩,
    fun g => differentiable_const _, ⟨0, fun τ hτ => funext fun g => ?_⟩⟩
  · simp [s0, ArchimedeanWhittakerTheory.GodementSections.GodementUnfolding.ps_zero]
  · simp only [LowerBorelJacquetIntegral, s0, ArchimedeanWhittakerTheory.GodementSections.GodementUnfolding.ps_zero, mul_one, integral_const]
    rw [show (volume : Measure (NP 0 → 𝕜)) = Measure.pi fun _ => volume from rfl, measureReal_def, Measure.pi_univ]
    simp
end FontaineMazurTheory.Z.P
