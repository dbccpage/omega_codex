import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Estimates.SchwarzLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedMapSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.JacquetTaylorDividedDifference

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem tay (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (k3 : SmoothNormPolynomialGrowth) (k6 : FirstOrderTaylorSmoothNorm) {L' : List CharacterEntry} {ℓ : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ}
    (hc : Ctk (NormalisedPrincipalSeries L') ℓ) {h : GL (Fin n) 𝕜 → ℂ} (hh : h ∈ NormalisedPrincipalSeries L') (g : GL (Fin n) 𝕜) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ y : GL (Fin n) 𝕜, (∀ a b, ‖(y.val - 1) a b‖ ≤ δ) →
      ‖functionalRightTranslate ℓ h (g * y) - functionalRightTranslate ℓ h g - ∑ a, ∑ b, ((RCLike.re ((y.val - 1) a b) : ℝ) * functionalRightTranslate ℓ (fld (a, b, false) h) g
        + (RCLike.im ((y.val - 1) a b) : ℝ) * functionalRightTranslate ℓ (fld (a, b, true) h) g)‖ ≤ C * (∑ a, ∑ b, ‖(y.val - 1) a b‖) ^ 2 := by
  obtain ⟨N, C0, hC⟩ := hc
  obtain ⟨A, δ6, hδ, h6⟩ := k6 𝕜 n L' 0 N
  obtain ⟨A3, r, h3⟩ := k3 𝕜 n L' 0 N
  obtain ⟨A3', r', h3'⟩ := k3 𝕜 n L' 0 (N + 2)
  have nr : IsNearExponentList n L' 0 L' := fun i _ => ⟨rfl, by simp⟩
  obtain ⟨B, hB⟩ := (h3' L' nr h hh).1
  have hs0 : 0 ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by positivity
  have hBn : HasEntriesBoundedBy (1 + ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) g := by
    intro a b
    have h1 : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
      (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun _ _ => by positivity) (Finset.mem_univ a))
    exact ⟨by linarith [norm_nonneg (g.inv a b)], by linarith [norm_nonneg (g.val a b)]⟩
  set Cg := 1 + ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) with hCg
  refine ⟨C0 * (A3 * Cg ^ r * (A * B)), δ6 / (n * n + 1), by positivity, ?_⟩
  intro y hy
  set ε := ∑ a, ∑ b, ‖(y.val - 1) a b‖ with hεd
  have hε0 : 0 ≤ ε := by positivity
  have hε : ε ≤ δ6 := by
    have h1 : ε ≤ ∑ a : Fin n, ∑ b : Fin n, δ6 / (n * n + 1) := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hy a b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    refine h1.trans ?_
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hent : ∀ a b, ‖(y.val - 1) a b‖ ≤ ε := fun a b =>
    (Finset.single_le_sum (f := fun b => ‖(y.val - 1) a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖(y.val - 1) a b‖) (fun _ _ => by positivity) (Finset.mem_univ a))
  have hl : li (y.val - 1) h ∈ NormalisedPrincipalSeries L' := (k1d 𝕜 n _ _ _ hh hh).2.1 _
  have hr : (fun x => h (x * y)) ∈ NormalisedPrincipalSeries L' := (k1d 𝕜 n _ _ _ hh hh).2.2.2.2 y
  have hφ : (fun x => h (x * y) - h x - li (y.val - 1) h x) ∈ NormalisedPrincipalSeries L' := by
    have e1 := (k1d 𝕜 n _ _ _ hh hr).1 (-1)
    have e2 := (k1d 𝕜 n _ _ _ hl e1).1 (-1)
    convert e2 using 1
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have t6 := h6 _ nr _ hh B y ε hε0 hε hent hB
  have t3 := (h3 L' nr _ hφ).2 _ g Cg (by linarith) hBn t6
  have tc := hC _ ((k1d 𝕜 n _ _ _ hφ hφ).2.2.2.2 g) _ t3
  have key : (fun x => h (x * g * y) - h (x * g) - li (y.val - 1) h (x * g)) = (fun x => h (x * (g * y))) - (fun x => h (x * g))
      - ∑ a, ∑ b, (((RCLike.re ((y.val - 1) a b) : ℝ) : ℂ) • (fun x => fld (a, b, false) h (x * g))
        + ((RCLike.im ((y.val - 1) a b) : ℝ) : ℂ) • (fun x => fld (a, b, true) h (x * g))) := by
    funext x
    rw [lieDeriv_eq_sum_basisField k1b hh.1]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Pi.sub_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp [add_comm]
  rw [key] at tc
  simp only [map_sub, map_sum, map_add, map_smul, smul_eq_mul] at tc
  calc _ ≤ C0 * (A3 * Cg ^ r * (A * ε ^ 2 * B)) := tc
    _ = _ := by ring

theorem main : LieDerivativeRules → InducedSpaceStability → SmoothNormPolynomialGrowth → FirstOrderTaylorSmoothNorm → SmoothOfTaylorClosedFamily → BorelFunctionalIntertwiningMap := by
  intro k1b k1d k3 k6 smo 𝕜 _ n L' L ℓ hc hbt f hf
  have hw : ∀ w, wordDerivative w f ∈ NormalisedPrincipalSeries L' := fun w => (k1d 𝕜 n _ _ _ hf hf).2.2.2.1 w
  have S := smo 𝕜 n (List (Fin n × Fin n × Bool)) (fun w => functionalRightTranslate ℓ (wordDerivative w f)) (fun w p => p :: w)
    (by
      intro hI w a b
      have : wordDerivative ((a, b, true) :: w) f = 0 := by
        show lie (MonoidHom.id _) (single a b (if true then (RCLike.I : 𝕜) else 1)) (wordDerivative w f) = 0
        simp only [if_true, hI, single_zero]
        exact lie_zero' _
      funext g
      show ℓ (fun x => wordDerivative ((a, b, true) :: w) f (x * g)) = 0
      rw [this]
      exact map_zero ℓ)
    (fun w g => tay k1b k1d k3 k6 hc (hw w) g)
  refine ⟨⟨(S []).1, ?_⟩, ?_, ?_⟩
  · intro y t g hy
    have := hbt _ ((k1d 𝕜 n _ _ _ hf hf).2.2.2.2 g) y t hy
    rw [← show functionalRightTranslate ℓ f g = ℓ (fun x => f (x * g)) from rfl] at this
    rw [← this]
    show ℓ _ = ℓ _
    congr 1
    funext x
    simp only [mul_assoc]
  · intro w
    induction w with
    | nil => rfl
    | cons p w ih =>
      show fld p (wordDerivative w (functionalRightTranslate ℓ f)) = _
      rw [ih]
      exact (S w).2 p
  · intro g
    funext x
    show ℓ _ = ℓ _
    congr 1
    funext z
    simp only [mul_assoc]

end GeneralLinearForms.Proofs₂.InducedMapSmoothness
