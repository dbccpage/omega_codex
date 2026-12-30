import Gln.Functoriality.TensorProducts.PairFamilies.GodementStep
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.P
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections SymplecticTransfer
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {C : CF 𝕜}
theorem sa_cons {d : Fin n → ℝ} (hd : StrictAnti d) {d₀ : ℝ} (h0 : ∀ a, d a < d₀) :
    StrictAnti (Fin.cons d₀ d : Fin (n + 1) → ℝ) := by
  intro i j hij
  induction j using Fin.cases with
  | zero => exact absurd hij (Fin.not_lt_zero _)
  | succ j =>
    induction i using Fin.cases with
    | zero => simpa using h0 j
    | succ i => simpa using hd (Fin.succ_lt_succ_iff.1 hij)
theorem sig_far (q d : Fin n → ℝ) (q₀ d₀ : ℝ) (h0 : ∀ a, d a < d₀) :
    ∃ T : ℝ, ∀ x : ℝ, T < x → ∀ a, q a + x * d a - 1 < q₀ + x * d₀ := by
  refine ⟨∑ a, |(q a - q₀) / (d₀ - d a)|, fun x hx a => ?_⟩
  have p : 0 < d₀ - d a := sub_pos.2 (h0 a)
  have le : (q a - q₀) / (d₀ - d a) ≤ ∑ a, |(q a - q₀) / (d₀ - d a)| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |(q a - q₀) / (d₀ - d a)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a))
  have := (div_lt_iff₀ p).1 (le.trans_lt hx)
  nlinarith
theorem WhittakerPairFamily.cons (hB : FamilyClosure) {b : Bool} {p : Fin n → PP C} {d : Fin n → ℝ} {f V : ℂ → Fn 𝕜 n} (h : WhittakerPairFamily₂ C b p d f V)
    (hd : StrictAnti d) (p₀ : PP C) (d₀ : ℝ) {Φ : SchwartzMatrixSpace 𝕜 n (n + 1)} (hΦ : HasFullRankSupport Φ) (hd0 : ∀ a, d a < d₀) :
    WhittakerPairFamily₂ C b (Fin.cons p₀ p) (Fin.cons d₀ d) (fun τ => GodementSection (C.ch p₀.1 (p₀.2 + τ * d₀)) (f τ) Φ)
      fun τ => God b (C.ch p₀.1 (p₀.2 + τ * d₀)) (V τ) Φ := by
  have fc := continuous_uncurry_godementSection h.sec h.fc p₀ d₀ hΦ
  have hv : ∀ τ (a : Fin n), inducingCharacterOnLine C (Fin.cons p₀ p) (Fin.cons d₀ d) τ a.castSucc = inducingCharacterOnLine C p d τ a := fun τ a => by
    funext x; simp [inducingCharacterOnLine, Fin.rev_castSucc]
  have hl : ∀ τ, inducingCharacterOnLine C (Fin.cons p₀ p) (Fin.cons d₀ d) τ (Fin.last n) = C.ch p₀.1 (p₀.2 + τ * d₀) := fun τ => by
    funext x; simp [inducingCharacterOnLine, Fin.rev_last]
  have ct : ∀ τ : ℂ, Continuous (GodementSection (C.ch p₀.1 (p₀.2 + τ * d₀)) (f τ) Φ) := fun τ => by
    have := fc.comp (continuous_const.prodMk continuous_id (f := fun _ : G 𝕜 (n + 1) => τ))
    exact this
  have sec : ∀ τ : ℂ, IsLowerBorelSection (inducingCharacterOnLine C (Fin.cons p₀ p) (Fin.cons d₀ d) τ) (GodementSection (C.ch p₀.1 (p₀.2 + τ * d₀)) (f τ) Φ) := fun τ =>
    ⟨ct τ, fun b' g hb => G4.godementSection_mul (C.qc _ _) (fun x hx => G4.qc_ne (C.qc _ _) hx) (hv τ) (hl τ) Φ (h.sec τ) hb g⟩
  have fam : Fam b fun τ => God b (C.ch p₀.1 (p₀.2 + τ * d₀)) (V τ) Φ :=
    (hB 𝕜 C n b ℂ V h.fam).1 p₀.1 (fun τ => p₀.2 + τ * d₀) Φ (by fun_prop)
  have vh : ∀ g, Differentiable ℂ fun τ => God b (C.ch p₀.1 (p₀.2 + τ * d₀)) (V τ) Φ g :=
    (hB 𝕜 C n b ℂ V h.fam).2.2.2.1 p₀.1 Φ id (fun τ => p₀.2 + τ * d₀) continuous_id (by fun_prop) h.vh
  refine ⟨sec, fc, differentiable_godementSection_param h.sec h.fc p₀ d₀ h.fh hΦ, fam, vh, ?_⟩
  · obtain ⟨τ₁, h1⟩ := h.jac
    obtain ⟨τ₂, h2⟩ := sig_far (fun a => (p a).2.re) d p₀.2.re d₀ hd0
    obtain ⟨τ₃, h3⟩ := exists_strictAnti_re_line_exponent (Fin.cons p₀ p) (sa_cons hd hd0)
    refine ⟨max τ₁ (max τ₂ τ₃), fun τ hτ => funext fun g => ?_⟩
    have a1 : τ₁ < τ.re := lt_of_le_of_lt (le_max_left _ _) hτ
    have a2 : τ₂ < τ.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hτ
    have a3 : τ₃ < τ.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hτ
    rw [h1 τ a1]
    refine G4.godement_jacquetIntegral_eq_jacquetIntegral_section ArchimedeanWhittakerTheory.GodementSections.iwasawaMeasureFormula_holds C p₀.1 (p₀.2 + τ * d₀) (hv τ) (hl τ) (h.sec τ) (fun a x hx => norm_lineCharacter p d τ a hx)
      (fun a x hx => norm_lineCharacter (Fin.cons p₀ p) (Fin.cons d₀ d) τ a hx) (fun a => ?_) ?_ b Φ g
    · have := h2 τ.re a2 a.rev
      simp only [Complex.add_re, Complex.re_mul_ofReal]
      linarith
    · have := gk0 𝕜 (n + 1) _ (h3 τ a3)
      simpa only [uN_eq_uG] using this
end FontaineMazurTheory.Z.P
namespace FontaineMazurTheory.Z
open FontaineMazurTheory.Z.P in
theorem auxiliaryProperty₅ (hB : FamilyClosure) : PairFamilyClosureProperties := by
  intro 𝕜 _ C L b
  exact ⟨fun p d => WhittakerPairFamily.zero' p d, fun n p d f V hd h => ⟨fun p₀ d₀ Φ hΦ hd0 => WhittakerPairFamily.cons hB h hd p₀ d₀ hΦ hd0, WhittakerPairFamily.tilde_pairFamily hB L h,
    fun x => WhittakerPairFamily.rt' hB h x, fun c => WhittakerPairFamily.smul' h c, fun f' V' h' => WhittakerPairFamily.add' hd h h'⟩⟩
end FontaineMazurTheory.Z
