import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.InductiveIdentity
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

namespace GeneralLinearForms.Proofs₂.LocalOrderOfZero
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem entryBound_mul₉ {g y : GL (Fin n) 𝕜} {C D : ℝ} (hg : HasEntriesBoundedBy C g) (hy : HasEntriesBoundedBy D y) (hC : 0 ≤ C) (hD : 0 ≤ D) : HasEntriesBoundedBy (((n : ℝ) + 1) * C * D) (g * y) := by
  have key : ∀ (P Q : Matrix (Fin n) (Fin n) 𝕜) (c d : ℝ), 0 ≤ c → 0 ≤ d → (∀ a b, ‖P a b‖ ≤ c) → (∀ a b, ‖Q a b‖ ≤ d) → ∀ a b, ‖(P * Q) a b‖ ≤ ((n : ℝ) + 1) * c * d := by
    intro P Q c d hc hd hP hQ a b
    rw [Matrix.mul_apply]
    calc ‖∑ j, P a j * Q j b‖ ≤ ∑ j : Fin n, ‖P a j * Q j b‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, c * d := Finset.sum_le_sum fun j _ => by rw [norm_mul]; exact mul_le_mul (hP a j) (hQ j b) (norm_nonneg _) hc
      _ = (n : ℝ) * (c * d) := by simp
      _ ≤ ((n : ℝ) + 1) * c * d := by nlinarith [mul_nonneg hc hd]
  intro a b
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]; exact key _ _ C D hC hD (fun a b => (hg a b).1) (fun a b => (hy a b).1) a b
  · have e : (g * y).inv = y.inv * g.inv := rfl
    rw [e]
    have := key y.inv g.inv D C hD hC (fun a b => (hy a b).2) (fun a b => (hg a b).2) a b
    calc _ ≤ ((n : ℝ) + 1) * D * C := this
      _ = ((n : ℝ) + 1) * C * D := by ring

theorem wt_tr {c : 𝕜} {W : GL (Fin n) 𝕜 → ℂ} (h : IsWhittakerTypeWithGauges c W) (y : GL (Fin n) 𝕜) : IsWhittakerTypeWithGauges c fun g => W (g * y) := by
  obtain ⟨h1, h2, r, B, M, h3⟩ := h
  refine ⟨h1.comp (continuous_mul_const y), fun u g hu => by show W (u * g * y) = _ * W (g * y); rw [mul_assoc]; exact h2 u _ hu, r, fun N => B N * (((n : ℝ) + 1) * bn y) ^ M N, M, ?_⟩
  intro g C hC hg
  have hy : HasEntriesBoundedBy (bn y) y := by
    intro a b
    have t : ‖y.val a b‖ + ‖y.inv a b‖ ≤ ∑ a, ∑ b, (‖y.val a b‖ + ‖y.inv a b‖) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖y.val a b‖ + ‖y.inv a b‖)) (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ a))
      exact Finset.single_le_sum (f := fun b => ‖y.val a b‖ + ‖y.inv a b‖) (fun j _ => by positivity) (Finset.mem_univ b)
    unfold bn
    constructor <;> nlinarith [norm_nonneg (y.val a b), norm_nonneg (y.inv a b)]
  have hb1 : 1 ≤ bn y := by
    unfold bn
    have : 0 ≤ ∑ a, ∑ b, (‖y.val a b‖ + ‖y.inv a b‖) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hbn := entryBound_mul₉ hg hy (by linarith) (by linarith)
  have h1' : 1 ≤ ((n : ℝ) + 1) * C * bn y := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    nlinarith [mul_le_mul this hC (by norm_num) (by linarith)]
  have := h3 (g * y) _ h1' hbn
  have e1 : (fun N => B N * (((n : ℝ) + 1) * C * bn y) ^ M N) = fun N => B N * (((n : ℝ) + 1) * bn y) ^ M N * C ^ M N := by
    funext N; rw [show ((n : ℝ) + 1) * C * bn y = ((n : ℝ) + 1) * bn y * C by ring, mul_pow]; ring
  have e2 : (fun x => W (x * (g * y))) = fun x => W (x * g * y) := by funext x; rw [mul_assoc]
  rw [e1, e2] at this
  exact this

theorem cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : E → ℝ) (h : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ fun z => (Φ z : ℂ) :=
  Complex.ofRealCLM.contDiff.comp h
theorem cs {E : Type} [TopologicalSpace E] (Φ : E → ℝ) (h : HasCompactSupport Φ) : HasCompactSupport fun z => (Φ z : ℂ) :=
  h.comp_left Complex.ofReal_zero

theorem main : St_bas → RankinSelbergPoleInductionStep → PoleAfterRemovingTestFunction → ArchimedeanParameters.St_fam → ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → ArchimedeanWhittaker.St_wf → LocalIntegralPole := by
  intro hbas hstp hunP hfam hgg hnuk hwf 𝕜 _ _ _ μ hμ hk n m h ν hν β L₁ X W s₁ p hβ hm hX hWT hGG hne hER hp
  have hGGt : ∀ y, GG μ (MonoidHom.id _) β fun g => W (g * y) := fun y => (hgg 𝕜 μ hμ n _ (MonoidHom.id _) β W hGG).2.1 y
  have A : ∀ (L : List CharacterEntry) (m : ℕ) (_ : (L ++ X).length = m) (hmn : m < n) (ν : Measure (GL (Fin m) 𝕜)), NuK ν →
      ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := m) (L ++ X), ∃ y, Pol (ze μ ν hmn.le (fun g => W (g * y)) (Wf μ (-1) (L ++ X) f)) s₁ p := by
    intro L
    induction L with
    | nil =>
      intro m hm hmn ν hν
      exact hbas 𝕜 μ hμ hk n m hmn ν hν β X W s₁ p hβ hm hWT hGG hne hER hp
    | cons x₁ L ih =>
      intro m hm hmn ν hν
      have hm' : (L ++ X).length + 1 = m := by simpa using hm
      subst hm'
      obtain ⟨ν₀, hν₀⟩ := hnuk 𝕜 (L ++ X).length
      obtain ⟨f', hf', y, hP⟩ := ih _ rfl (Nat.lt_of_succ_lt hmn) ν₀ hν₀
      obtain ⟨f, hf, Φ, c1, c2, _, hP2⟩ := hstp 𝕜 μ hμ (L ++ X).length n hmn.le ν₀ ν hν₀ hν β (L ++ X) x₁ (fun g => W (g * y)) s₁ p hβ rfl (wt_tr hWT y) (hGGt y) f' hf' hP
      obtain ⟨σ, E, hF⟩ := hfam 𝕜 μ hμ n _ hmn ν hν β (x₁ :: (L ++ X)) (fun g => W (g * y)) hβ rfl (wt_tr hWT y) (hGGt y) f hf
      obtain ⟨x, hx⟩ := hunP 𝕜 μ hμ n _ hmn ν hν _ _ _ _ σ E Φ s₁ p hF (wt_tr hWT y) ((hwf 𝕜 μ _ (-1) hμ (neg_ne_zero.2 one_ne_zero) _).1 f hf).1 c1 c2 hP2
      refine ⟨f, hf, RankinSelbergDefinitions.col _ x * y, ?_⟩
      have e : (fun g => W (g * (RankinSelbergDefinitions.col ((L ++ X).length + 1) x * y))) = fun g => W (g * RankinSelbergDefinitions.col ((L ++ X).length + 1) x * y) := by
        funext g; rw [mul_assoc]
      rw [e]; exact hx
  rcases lt_or_eq_of_le h with hlt | heq
  · obtain ⟨f, hf, y, hP⟩ := A L₁ m hm hlt ν hν
    refine ⟨f, hf, y, fun _ => 1, Or.inl ⟨hlt, rfl⟩, ?_⟩
    have e : zetaWithLastRowTest μ ν h (fun g => W (g * y)) (Wf μ (-1) (L₁ ++ X) f) (fun _ => 1) = ze μ ν hlt.le (fun g => W (g * y)) (Wf μ (-1) (L₁ ++ X) f) := by
      funext s; unfold zetaWithLastRowTest ze; simp only [mul_one]
    rw [e]; exact hP
  · subst heq
    cases L₁ with
    | nil => exact absurd hm (ne_of_lt hX)
    | cons x₁ L =>
      have hm' : (L ++ X).length + 1 = m := by simpa using hm
      subst hm'
      obtain ⟨ν₀, hν₀⟩ := hnuk 𝕜 (L ++ X).length
      obtain ⟨f', hf', y, hP⟩ := A L _ rfl (Nat.lt_succ_self _) ν₀ hν₀
      obtain ⟨f, hf, Φ, c1, c2, c3, hP2⟩ := hstp 𝕜 μ hμ (L ++ X).length _ le_rfl ν₀ ν hν₀ hν β (L ++ X) x₁ (fun g => W (g * y)) s₁ p hβ rfl (wt_tr hWT y) (hGGt y) f' hf' hP
      refine ⟨f, hf, y, fun z => (Φ z : ℂ), Or.inr ⟨rfl, cd Φ c1, cs Φ c2, by show ((Φ 0 : ℝ) : ℂ) = 0; rw [c3, Complex.ofReal_zero]⟩, hP2⟩

end GeneralLinearForms.Proofs₂.LocalOrderOfZero
