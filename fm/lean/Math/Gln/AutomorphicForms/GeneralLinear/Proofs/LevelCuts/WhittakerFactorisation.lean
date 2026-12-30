import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Factorization.Part03
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelWhittakerFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

open GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_place_embedding)
open GeneralLinearForms.Proofs₂.FactorizationKernelMean GeneralLinearForms.Proofs₂.FactorizationThirdPart
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

section
variable [IsTotallyReal k] [AdeleTopologyProperties k]

theorem exists_whittaker_factorisation (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (hker : RealPlaceWhittakerKernels) (hJ : StabilityUnderRealConvolution) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (S : Finset (Pl k)) {M a β} {Φ₀ : G k (m + 1) → ℂ}
    (hΦ : HasLocalGodementJacquetData A S a β Φ₀) (hL : Lev Set.univ M Φ₀) : ∃ (ω : (Ad k)ˣ → ℂ) (r : ℕ) (Θ₁ : G k (m + 1) → ℂ), ∃ ai : (k →+* ℂ) → GL (Fin m) ℝ → ℂ, GlobalWhittakerConditions A S M a β ω r Θ₁ ∧ co 1 0 Θ₁ 1 ≠ 0 ∧
    ∀ τ h g, gA A τ g = 1 → co 1 0 Θ₁ (jA A τ (up m.le_succ h) * g) = ai τ h * co 1 0 Θ₁ g := by
  obtain ⟨r, hr⟩ := hΦ.1.mg
  choose ω hω using hΦ.1.cen
  obtain ⟨r', J'⟩ := hJ k A (m + 1) r
  have J : InductionStepProperty A (m + 1) r r' := J'
  have ind : ∀ s : Finset (k →+* ℂ), ∃ (Θ : G k (m + 1) → ℂ) (ai : (k →+* ℂ) → GL (Fin m) ℝ → ℂ), GlobalWhittakerConditions A S M a β ω r Θ ∧ co 1 0 Θ 1 ≠ 0 ∧
      ∀ τ ∈ s, ∀ h g, gA A τ g = 1 → co 1 0 Θ (jA A τ (up m.le_succ h) * g) = ai τ h * co 1 0 Θ g := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Φ₀, fun _ _ => 0, ⟨hr, hΦ.1.inv, hω, fun u hu => (hΦ.1.sat u hu).1, hΦ.2, hL⟩, hΦ.1.one, fun τ hτ => absurd hτ (Finset.notMem_empty _)⟩
    | insert τ₀ s hs ih =>
      obtain ⟨Θ, ai, hq, h1, hE⟩ := ih
      obtain ⟨κ, a', q1, q2, q3, q4⟩ := stepP K hC hker J hq h1 τ₀
      refine ⟨cJ A τ₀ κ Θ, Function.update ai τ₀ a', q1, q2, fun τ hτ h g hg => ?_⟩
      by_cases e : τ = τ₀
      · subst e; rw [Function.update_self]; exact q3 h g hg
      · have hτs : τ ∈ s := (Finset.mem_insert.1 hτ).resolve_left e
        rw [Function.update_of_ne e, q4, q4, mul_comm (ai τ h), ← GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.group_integral_mul_const]
        congr 1
        funext x
        have hgx : gA A τ (g * jA A τ₀ x) = 1 := by rw [map_mul, hg, placeComponent_placeEmbed K.cmp, if_neg e, mul_one]
        rw [mul_assoc, hE τ hτs h _ hgx]; ring
  obtain ⟨Θ, ai, hq, h1, hE⟩ := ind Finset.univ
  exact ⟨ω, r, Θ, ai, hq, h1, fun τ h g hg => hE τ (Finset.mem_univ _) h g hg⟩

theorem exists_whittaker_factorisation_after_cut (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (hsh : EisensteinSums.St_sh) (hUq : EigenvectorFromZeros.St_uniq) (hker : RealPlaceWhittakerKernels) (hJ : StabilityUnderRealConvolution) (hW : GodementJacquetEquationOfWhittaker) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (S : Finset (Pl k)) {M M' a β ω r}
    {Θ₁ : G k (m + 1) → ℂ} {ai : (k →+* ℂ) → GL (Fin m) ℝ → ℂ} (hU : IsUnramifiedCharacterOff (1 : k) S) (h0 : ∀ u ∉ S, (0 : ℂ) ∉ a u) (hM' : IsModulus₂ S M') (hC1 : GlobalWhittakerConditions A S M a β ω r Θ₁) (hne : co 1 0 Θ₁ 1 ≠ 0)
    (hE : ∀ τ h g, gA A τ g = 1 → co 1 0 Θ₁ (jA A τ (up m.le_succ h) * g) = ai τ h * co 1 0 Θ₁ g)
    {μ : G k (m + 1) →₀ ℂ} {aS : G k m → ℂ} (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y) (haS : aS 1 ≠ 0)
    (hcut : ∀ Θ : G k (m + 1) → ℂ, Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M Θ → Lev Set.univ M' (act μ Θ) ∧ ColumnMeansVanishOn 1 {g | ∀ u ∈ S, HasLastRowZeroOffDiagonal (gv u g)} (act μ Θ) ∧
      ∀ h y, IsTrivialOffPlaces S h → Ofs S y → co 1 0 (act μ Θ) (uh h * y) = aS h * co 1 0 Θ y) :
    ∃ Θ : G k (m + 1) → ℂ, GlobalWhittakerConditions A S M' a β ω r Θ ∧ co 1 0 Θ 1 ≠ 0 ∧
      ∀ τ x y, gA A τ y = 1 → co 1 0 Θ (y * jA A τ x) * co 1 0 Θ 1 = co 1 0 Θ (jA A τ x) * co 1 0 Θ y := by
  have h1 : MirabolicExpansion.St_co1 := K.co1
  obtain ⟨r', J'⟩ := hJ k A (m + 1) r
  have J : InductionStepProperty A (m + 1) r r' := J'
  obtain ⟨Sh, -, -, -, hSh⟩ := hsh k (m + 1) 1 S a (fun _ => 0) hU (fun u hu => ⟨by simpa using (hC1.2.2.2.1 u hu).1, h0 u hu, by simp⟩)
  have hSh' : ∀ Φ : G k (m + 1) → ℂ, Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → (∀ u ∉ S, Sat u Φ (a u)) → ∀ y x, (∀ u ∉ S, gv u y = 1) → EisensteinSums.IsTrivialAtInfinityAndOn S x →
      co 1 0 Φ (y * x) = co 1 0 Φ y * Sh 0 x := fun Φ c i s => hSh 0 Φ c i fun u hu => by
    have : EisensteinSums.aZ a (fun _ => 0) 0 u = a u := by simp [EisensteinSums.aZ]
    rw [this]; exact s u hu
  have hcut1 := hcut Θ₁ hC1.1.1 hC1.2.1 hC1.2.2.2.2.2
  have hCΘ : GlobalWhittakerConditions A S M' a β ω r (act μ Θ₁) := cq_act_of_lev K hW hμ hC1 hcut1.1
  have w1 : co 1 0 (act μ Θ₁) 1 = aS 1 * co 1 0 Θ₁ 1 := by
    have := hcut1.2.2 1 1 ⟨map_one _, fun v _ => map_one _⟩ (fun u _ => map_one _)
    simpa using this
  have c1 : Continuous (co 1 0 Θ₁) := (hC k (m + 1) 1 Θ₁ (m + 1) hC1.1.1 hC1.2.1 0 (Nat.zero_le _)).1
  have c2 : Continuous (co 1 0 (act μ Θ₁)) := (hC k (m + 1) 1 _ (m + 1) hCΘ.1.1 hCΘ.2.1 0 (Nat.zero_le _)).1
  have cf : ∀ {F : G k (m + 1) → ℂ}, Continuous F → ∀ (τ : k →+* ℂ) (g : G k (m + 1)) (x : GL (Fin (m + 1)) ℝ), Continuous fun t => F (g * jA A τ t * jA A τ x) :=
    fun hF τ g x => hF.comp ((continuous_const.mul (continuous_place_embedding A τ)).mul continuous_const)
  have star : ∀ τ x y, gA A τ y = 1 → co 1 0 Θ₁ 1 * co 1 0 (act μ Θ₁) (y * jA A τ x) = co 1 0 Θ₁ (jA A τ x) * co 1 0 (act μ Θ₁) y := by
    intro τ x y hy
    refine lim4 fun η hη => ?_
    obtain ⟨d1, p1, n1⟩ := exists_norm_sub_le_near_one (cf c1 τ 1 1) hη
    obtain ⟨d2, p2, n2⟩ := exists_norm_sub_le_near_one (cf c2 τ y x) hη
    obtain ⟨d3, p3, n3⟩ := exists_norm_sub_le_near_one (cf c1 τ 1 x) hη
    obtain ⟨d4, p4, n4⟩ := exists_norm_sub_le_near_one (cf c2 τ y 1) hη
    set δ := min (min d1 d2) (min d3 d4) with hδ
    have pδ : 0 < δ := lt_min (lt_min p1 p2) (lt_min p3 p4)
    obtain ⟨b, κ, a', -, bp, bs, bi, b1, κm, κi, hct, hk'⟩ := hker m 1 r' δ (Or.inl rfl) pδ
    have ha : a' 1 = 1 := by
      rw [if_pos rfl] at hct; exact hct.2.1
    have hk := fun W C ω q1 q2 q3 q4 => (hk' W C ω q1 q2 q3 q4).1
    have st := step K hC h1 hUq J hM' hC1 hE hμ hcut hSh' κm κi ha hk τ x y
    have g1 : gA A τ (1 : G k (m + 1)) = 1 := map_one _
    rw [kv1 K hC h1 J hC1 κm κi ha hk τ g1, kv K hC h1 J hCΘ κm κi ha hk τ x hy, kv K hC h1 J hC1 κm κi ha hk τ x g1, kv1 K hC h1 J hCΘ κm κi ha hk τ hy] at st
    have mono : ∀ {d : ℝ}, δ ≤ d → ∀ z : GL (Fin (m + 1)) ℝ, b z ≠ 0 → ∀ i j, ‖(z.val - 1) i j‖ ≤ d := fun hd z hz i j => (bs z hz i j).trans hd
    have m1 := mean (cf c1 τ 1 1) hη.le n1 bp (mono ((min_le_left _ _).trans (min_le_left _ _))) bi b1
    have m2 := mean (cf c2 τ y x) hη.le n2 bp (mono ((min_le_left _ _).trans (min_le_right _ _))) bi b1
    have m3 := mean (cf c1 τ 1 x) hη.le n3 bp (mono ((min_le_right _ _).trans (min_le_left _ _))) bi b1
    have m4 := mean (cf c2 τ y 1) hη.le n4 bp (mono ((min_le_right _ _).trans (min_le_right _ _))) bi b1
    simp only [map_one, mul_one, one_mul] at m1 m2 m3 m4 st
    exact ⟨_, _, _, _, m1, m2, m3, m4, st⟩
  refine ⟨act μ Θ₁, hCΘ, by rw [w1]; exact mul_ne_zero haS hne, fun τ x y hy => ?_⟩
  have s1 := star τ x y hy
  have s2 := star τ x 1 (map_one _)
  rw [one_mul] at s2
  refine mul_left_cancel₀ hne ?_
  linear_combination (co 1 0 (act μ Θ₁) 1) * s1 - (co 1 0 (act μ Θ₁) y) * s2

end

theorem main : ConverseTheoremPreliminaries.St_base → EigenvectorFromZeros.AdelicBasicFactsHold → RecurrencesAndSeparation.CoefficientTranslationLinearity → EisensteinSums.FourierCoefficientSlowlyIncreasing → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.St_sh → EisensteinSums.WhittakerFactorisationAtPlace → EigenvectorFromZeros.St_uniq → ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → ArchimedeanConverse.RealPlaceWhittakerKernels → ArchimedeanConverse.StabilityUnderRealConvolution → ArchimedeanConverse.GodementJacquetEquationOfWhittaker → ArchimedeanConverse.WhittakerProductOverRealPlaces → ArchimedeanConverse.FactorisableVectorOfFactorisation → LevelCuts.FiniteTranslateCutOperator → LevelCuts.St_fac := by
  intro _ K _ _ hC hsh _ hUq _ hker hJ hW hA hB hcutS k _ _ _ _ A S M hg hD hU m a β Φ₀ hΦ hL
  obtain ⟨ω, r, Θ₁, ai, hC1, hne, hE⟩ := exists_whittaker_factorisation K hC hker hJ A S hΦ hL
  have h0 : ∀ u ∉ S, (0 : ℂ) ∉ a u := fun u hu => (hΦ.1.sat u hu).2
  have hM' : IsModulus₂ S (M ^ 5 ^ m) := GeneralLinearForms.Proofs₂.L_c69.isModulus_pow₂ hD.2.1 _
  obtain ⟨μ, aS, hμ, haS, hcut⟩ := hcutS k A S M hg hD hU m
  obtain ⟨Θ, hC', hne', hF⟩ := exists_whittaker_factorisation_after_cut K hC hsh hUq hker hJ hW A S hU h0 hM' hC1 hne hE hμ haS hcut
  obtain ⟨r', κ, w, hf, hk, hw⟩ := hA k A (m + 1) S _ a β ω r Θ hC' hne' hF
  obtain ⟨w', Θ', h, h'⟩ := hB k A m S _ a β ω r r' κ w Θ hM' h0 hC' hf hk hw
  exact ⟨κ, w', Θ', h, h'⟩

end GeneralLinearForms.Proofs₂.LevelWhittakerFactorisation
