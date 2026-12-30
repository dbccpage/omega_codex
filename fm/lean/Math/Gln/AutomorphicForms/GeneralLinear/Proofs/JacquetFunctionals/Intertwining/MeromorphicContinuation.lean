import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Estimates.SchwarzLemma
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningMapHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.JacquetTaylorDividedDifference

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem exists_uniform_derivative_bound_on_ball {H : ℂ → GL (Fin n) 𝕜 → ℂ} (hH : Hol H) (w : List (Fin n × Fin n × Bool)) (N : ℕ) (R : ℝ) :
    ∃ B, ∀ σ : ℂ, ‖σ‖ ≤ R → PBk N (wordDerivative w (H σ)) B := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R ×ˢ {x : GL (Fin n) 𝕜 | IsUnitaryGL x}) := (isCompact_closedBall 0 R).prod SmoothIwasawaBounds.cpt
  have : ∀ w' : List (Fin n × Fin n × Bool), ∃ C, ∀ p ∈ Metric.closedBall (0 : ℂ) R ×ˢ {x : GL (Fin n) 𝕜 | IsUnitaryGL x}, ‖wordDerivative (w' ++ w) (H p.1) p.2‖ ≤ C :=
    fun w' => hK.exists_bound_of_continuousOn (hH (w' ++ w)).2.continuousOn
  choose C hC using this
  refine ⟨∑ w' ∈ (List.finite_length_le (Fin n × Fin n × Bool) N).toFinset, |C w'|, ?_⟩
  intro σ hσ w' hw' x hx
  rw [← wordDeriv_append]
  calc _ ≤ C w' := hC w' (σ, x) ⟨by simpa using hσ, hx⟩
    _ ≤ |C w'| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun w' => |C w'|) (fun _ _ => abs_nonneg _) (by simpa using hw')

theorem HS_wdk_of_HS (hs : JacquetFunctionals.St_hs) {F : ℂ → GL (Fin n) 𝕜 → ℂ} (hF : HS F) (w : List (Fin n × Fin n × Bool)) : HS fun s => wordDerivative w (F s) := by
  induction w with
  | nil => exact hF
  | cons p w ih => exact (hs 𝕜 n _ _ (fun _ => 0) ih ih (differentiable_const _)).2.1 (single p.1 p.2.1 (if p.2.2 then RCLike.I else 1))

theorem chi (lst : ExponentListShiftRules) (L : List CharacterEntry) {p q : Fin n} (hne : p ≠ q) (s : ℂ) :
    (parameterCoordinateLine L p s).getD p 0 - (parameterCoordinateLine L p s).getD q 0 = ((L.getD p 0).1 - (L.getD q 0).1, ((L.getD p 0).2 - (L.getD q 0).2) + s * 1) := by
  unfold parameterCoordinateLine
  rw [(lst n L (s • (Pi.single p 1 : Fin n → ℂ)) 0 0 0).2.1 p, (lst n L (s • (Pi.single p 1 : Fin n → ℂ)) 0 0 0).2.1 q]
  refine Prod.ext rfl ?_
  simp only [Prod.snd_sub, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)]
  ring

theorem nr (lst : ExponentListShiftRules) (L : List CharacterEntry) (p : Fin n) (s : ℂ) (R : ℝ) (h : ‖s‖ ≤ R) : IsNearExponentList n L R (parameterCoordinateLine L p s) := by
  intro i hi
  have := (lst n L (s • (Pi.single p 1 : Fin n → ℂ)) 0 0 0).2.1 ⟨i, hi⟩
  simp only at this
  rw [parameterCoordinateLine, this]
  refine ⟨rfl, ?_⟩
  simp only [add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs
  · simpa using h
  · simpa using (norm_nonneg s).trans h

def entryNormSize (g : GL (Fin n) 𝕜) : ℝ := 1 + ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)

theorem continuous_entryNormSize : Continuous (entryNormSize : GL (Fin n) 𝕜 → ℝ) := by
  unfold entryNormSize
  refine continuous_const.add (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_)
  refine (continuous_norm.comp ?_).add (continuous_norm.comp ?_)
  · exact (continuous_apply b).comp ((continuous_apply a).comp (Units.continuous_val : Continuous fun x : GL (Fin n) 𝕜 => x.val))
  · exact (continuous_apply b).comp ((continuous_apply a).comp (Units.continuous_coe_inv : Continuous fun x : GL (Fin n) 𝕜 => (x⁻¹).val))

theorem one_le_entryNormSize (g : GL (Fin n) 𝕜) : 1 ≤ entryNormSize g := by
  have : 0 ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by positivity
  unfold entryNormSize; linarith

theorem Bn_of_entryNormSize_le {g : GL (Fin n) 𝕜} {C : ℝ} (h : entryNormSize g ≤ C) : HasEntriesBoundedBy C g := by
  intro a b
  have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
  unfold entryNormSize at h
  exact ⟨by linarith [norm_nonneg (g.inv a b)], by linarith [norm_nonneg (g.val a b)]⟩

theorem main : InducedSpaceStability → SmoothNormPolynomialGrowth → SmoothNormTranslationLipschitz → JacquetFunctionals.St_hs → ExponentListShiftRules → SimpleRootFunctionalBorelLaw → SimpleRootFunctionalBounded → SimpleRootFunctionalEntire → BorelFunctionalIntertwiningMap → JointContinuityOfEntireFamily → IntertwiningMapHolomorphic := by
  intro k1d k3 _ hs lst bt ellc ellh ind1 jc 𝕜 _ _ _ μ n c p q ρ hμ hpq hρ L h ℓ hh hII hEl
  have hne : p ≠ q := by intro e; rw [e] at hpq; omega
  have hCt : ∀ s, Ctk (NormalisedPrincipalSeries (parameterCoordinateLine L p s)) (ℓ s) := by
    intro s
    set χ := (parameterCoordinateLine L p s).getD p 0 - (parameterCoordinateLine L p s).getD q 0 with hχ
    obtain ⟨N, C, H⟩ := ellc 𝕜 μ n c p q ρ hμ hpq hρ (parameterCoordinateLine L p s) (|(χ.1 : ℝ)| + ‖χ.2‖)
    refine ⟨N, C, fun f hf B hB => ?_⟩
    rw [hEl s f hf.1]
    exact H _ (fun i _ => ⟨rfl, by simp only [sub_self, norm_zero]; positivity⟩) χ (by linarith [norm_nonneg χ.2]) (by linarith [abs_nonneg (χ.1 : ℝ)]) f hf B hB
  have I := fun s => ind1 𝕜 n (parameterCoordinateLine L p s) (swL n p q (parameterCoordinateLine L p s)) (ℓ s) (hCt s) (bt 𝕜 μ n c p q ρ hμ hpq hρ (parameterCoordinateLine L p s) (ℓ s) (hEl s))
  refine ⟨fun w => ?_, fun s => (I s _ (hII s)).1.1⟩
  have e : ∀ s, wordDerivative w (functionalRightTranslate (ℓ s) (h s)) = functionalRightTranslate (ℓ s) (wordDerivative w (h s)) := fun s => (I s _ (hII s)).2.1 w
  simp only [e]
  have hw : ∀ s, wordDerivative w (h s) ∈ NormalisedPrincipalSeries (parameterCoordinateLine L p s) := fun s => (k1d 𝕜 n _ _ _ (hII s) (hII s)).2.2.2.1 w
  have hwg : ∀ s g, (fun x => wordDerivative w (h s) (x * g)) ∈ NormalisedPrincipalSeries (parameterCoordinateLine L p s) := fun s g => (k1d 𝕜 n _ _ _ (hw s) (hw s)).2.2.2.2 g
  set i : ℤ := (L.getD p 0).1 - (L.getD q 0).1 with hi
  set z : ℂ := (L.getD p 0).2 - (L.getD q 0).2 with hz
  have val : ∀ s g, functionalRightTranslate (ℓ s) (wordDerivative w (h s)) g = Ell μ p q ρ (i, z + s * 1) (fun x => wordDerivative w (h s) (x * g)) := by
    intro s g
    show ℓ s _ = _
    rw [hEl s _ (hwg s g).1, chi lst L hne s]
  have hW := HS_wdk_of_HS hs hh w
  have d : ∀ g, Differentiable ℂ fun s => functionalRightTranslate (ℓ s) (wordDerivative w (h s)) g := by
    intro g
    simp only [val]
    exact ellh 𝕜 μ n c p q ρ hμ hpq hρ L (Pi.single p 1) (fun s x => wordDerivative w (h s) (x * g))
      ((hs 𝕜 n _ _ (fun _ => 0) hW hW (differentiable_const _)).2.2.2.1 g) (fun s => hwg s g) i z 1
  refine ⟨d, jc _ (fun s g => functionalRightTranslate (ℓ s) (wordDerivative w (h s)) g) d (fun s => continuous_of_smooth_generalLinearGroup (I s _ (hw s)).1.1) ?_⟩
  intro s₀ g₀
  set R : ℝ := ‖s₀‖ + 1 + |(i : ℝ)| + ‖z‖ with hR
  obtain ⟨N, C, H⟩ := ellc 𝕜 μ n c p q ρ hμ hpq hρ L R
  obtain ⟨A, r, h3⟩ := k3 𝕜 n L R N
  obtain ⟨B, hB⟩ := exists_uniform_derivative_bound_on_ball hh.1 w N R
  refine ⟨C * (A * (entryNormSize g₀ + 1) ^ r * B), ?_⟩
  have ev1 : ∀ᶠ x : ℂ × GL (Fin n) 𝕜 in 𝓝 (s₀, g₀), ‖x.1‖ < ‖s₀‖ + 1 :=
    (continuous_fst.norm.tendsto (s₀, g₀)).eventually_lt_const (by simp)
  have ev2 : ∀ᶠ x : ℂ × GL (Fin n) 𝕜 in 𝓝 (s₀, g₀), entryNormSize x.2 < entryNormSize g₀ + 1 :=
    ((continuous_entryNormSize.comp continuous_snd).tendsto (s₀, g₀)).eventually_lt_const (by simp)
  filter_upwards [ev1, ev2] with x h1 h2
  have hs' : ‖x.1‖ ≤ R := by linarith [abs_nonneg (i : ℝ), norm_nonneg z]
  show ‖functionalRightTranslate (ℓ x.1) (wordDerivative w (h x.1)) x.2‖ ≤ _
  rw [val]
  refine H _ (nr lst L p x.1 R hs') _ (by show |(i : ℝ)| ≤ R; linarith [norm_nonneg s₀, norm_nonneg z]) ?_ _ (hwg x.1 x.2) _
    ((h3 _ (nr lst L p x.1 R hs') _ (hw x.1)).2 B x.2 _ (by linarith [one_le_entryNormSize g₀]) (Bn_of_entryNormSize_le h2.le) (hB x.1 hs'))
  show ‖z + x.1 * 1‖ ≤ R
  rw [mul_one]
  linarith [norm_add_le z x.1, abs_nonneg (i : ℝ)]

end GeneralLinearForms.Proofs₂.IntertwiningMapHolomorphy
