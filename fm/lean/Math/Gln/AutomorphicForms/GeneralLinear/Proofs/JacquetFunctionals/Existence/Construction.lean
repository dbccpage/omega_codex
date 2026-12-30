import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem getD_hat (lst : ExponentListShiftRules) (m : ℕ) (M : List CharacterEntry) (i : ℕ) (hi : i < m) : (auxiliaryItem₄ M (0 : Fin m → ℂ)).getD i 0 = M.getD i 0 := by
  have := (lst m M 0 0 0 0).2.1 ⟨i, hi⟩
  simpa using this

theorem shiftExponents_congr {m : ℕ} {M M' : List CharacterEntry} (h : ∀ i < m, M'.getD i 0 = M.getD i 0) (z : Fin m → ℂ) : auxiliaryItem₄ M' z = auxiliaryItem₄ M z := by
  unfold auxiliaryItem₄
  congr 1; funext i; rw [h i i.2]

theorem l_congr [MeasurableSpace 𝕜] {μ : Measure 𝕜} {c : 𝕜} {l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ} (hl : IsLam μ c l) {M M' : List CharacterEntry}
    (h : ∀ i < n, M'.getD i 0 = M.getD i 0) : l M' = l M := by
  rw [hl.nrm M', hl.nrm M, shiftExponents_congr h]

theorem Sit_congr (lst : ExponentListShiftRules) {ι : Type} [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ) {M M' : List CharacterEntry}
    (h : M'.getD n 0 = M.getD n 0) (A : ℕ) : (LoweringIterate w k p M' A : (GL (Fin (n + 1)) 𝕜 → ℂ) → _) = LoweringIterate w k p M A := by
  induction A with
  | zero => rfl
  | succ A ih =>
    funext f
    simp only [LoweringIterate, ih, kap, (lst n M 0 0 _ 0).2.2.2.1, (lst n M' 0 0 _ 0).2.2.2.1, h]

theorem res_lin (a : ℂ) (G G' : GL (Fin (n + 1)) 𝕜 → ℂ) (x : Fin n → 𝕜) : JacquetFunctionals.res (a • G + G') x = a • JacquetFunctionals.res G x + JacquetFunctionals.res G' x := by
  ext h; simp [JacquetFunctionals.res]; ring

theorem tau_re (A : ℕ) : ((-(A : ℤ)) • tau 𝕜).2.re = -((A : ℝ) / dd 𝕜) := by
  simp [tau, div_eq_mul_inv]
  left
  have : (dd 𝕜 : ℝ) ≠ 0 := by
    have : 0 < dd 𝕜 := Module.finrank_pos
    positivity
  field_simp

section
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜} {c : 𝕜} {ι : Type} [Fintype ι] {w : ι → List (Fin (n + 1) × Fin (n + 1))} {k : ι → Fin (n + 1)} {p : ι → Polynomial ℂ}
  {l : List CharacterEntry → (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ}

theorem one (k1d : InducedSpaceStability) (lst : ExponentListShiftRules) (ext : St_ext) (Jb : JacquetFunctionalDecay) (sit : LoweringOperatorIterate) (Jc : FirstRowIntegralConvergence) (hμ : IsSelfDualMeasure μ) (hS : IsExponentLoweringOperator (c0 c) w k p 𝕜) (hl : IsLam μ c l) (P : List CharacterEntry) :
    ∃ (J : (GL (Fin (n + 1)) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (a : ℝ) (A : ℕ), Gd l P 1 a ∧ (P.getD n 0).2.re + a ≤ (A : ℝ) / dd 𝕜 ∧ ∀ f ∈ NormalisedPrincipalSeries P, J f = LoweredFirstRowIntegral μ c l w k p P A f := by
  obtain ⟨N, C, a, ha⟩ := Jb 𝕜 μ n c l hl P 1 (DegreeMulRankAddOne 𝕜 n)
  have d0 : (0 : ℝ) < dd 𝕜 := by
    have : 0 < dd 𝕜 := Module.finrank_pos
    exact_mod_cast this
  obtain ⟨A, hA⟩ := exists_nat_ge ((dd 𝕜 : ℝ) * ((P.getD n 0).2.re + a))
  have hA' : (P.getD n 0).2.re + a ≤ (A : ℝ) / dd 𝕜 := by
    rw [le_div_iff₀ d0]; linarith
  obtain ⟨s1, s2, -, -⟩ := sit 𝕜 n (c0 c) ι w k p hS P A
  set P' := sh1 P n (-(A : ℤ) • tau 𝕜) with hP'
  have g1 : ∀ i < n, P'.getD i 0 = P.getD i 0 := (lst n P 0 0 _ 0).2.2.2.2.1
  have lP : l P' = l P := l_congr hl g1
  have dc : HasRestrictionDecay (l P) (NormalisedPrincipalSeries (n := n + 1) P') (DegreeMulRankAddOne 𝕜 n) := by
    refine ⟨N, C, fun f hf B hB x => ?_⟩
    rw [← lP]
    refine ha P' (fun i hi => by rw [g1 i hi]; simp) ?_ f hf B hB x
    rw [hP', (lst n P 0 0 _ 0).2.2.2.1, Prod.snd_add, Complex.add_re, tau_re]
    linarith
  have ck : Ctk (NormalisedPrincipalSeries P') (l P) := by
    obtain ⟨N1, C1, h1⟩ := hl.cts P 0
    refine ⟨N1, C1, fun f hf B hB => ?_⟩
    have := h1 0 (by simp) f (by
      rw [(lst n P' 0 0 0 0).2.2.2.2.2.2 𝕜 (auxiliaryItem₄ P 0) (fun i hi => by rw [getD_hat lst n P i hi, g1 i hi])]; exact hf) B hB
    rwa [← hl.nrm] at this
  have hi := (Jc 𝕜 μ n c P' (l P) hμ ck dc).1
  obtain ⟨J, hJ⟩ := ext _ (NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) P) (LoweredFirstRowIntegral μ c l w k p P A) (fun f hf f' hf' b => by
    refine ⟨(k1d 𝕜 (n + 1) P f f' hf hf').1 b, ?_⟩
    simp only [LoweredFirstRowIntegral, FirstRowIntegral, s2 f f' hf hf' b, res_lin, map_add, map_smul, smul_eq_mul, add_mul, mul_assoc]
    rw [integral_add ((hi _ (s1 f hf)).const_mul b) (hi _ (s1 f' hf')), integral_const_mul])
  exact ⟨J, a, A, ⟨N, C, ha⟩, hA', hJ⟩

end

theorem main : InducedSpaceStability → SmoothNormPolynomialGrowth → ExponentListShiftRules → St_ext → JacquetFunctionalDecay → LoweringOperatorIterate → FirstRowIntegralConvergence → St_stab → ExistsExtendedJacquetFamily := by
  intro k1d _ lst ext Jb sit Jc stab 𝕜 _ _ _ μ n c ι _ w k p l hμ hc hS hl
  choose J a A h1 h2 h3 using one (w := w) (k := k) (p := p) k1d lst ext Jb sit Jc hμ hS hl
  refine ⟨fun L => J (auxiliaryItem₄ L (0 : Fin (n + 1) → ℂ)), fun L => ?_, fun L R a' hG M hM A' hA' f hf => ?_⟩
  · simp only [(lst (n + 1) L 0 0 0 0).1, add_zero]
  · have g : ∀ i < n + 1, (auxiliaryItem₄ M (0 : Fin (n + 1) → ℂ)).getD i 0 = M.getD i 0 := getD_hat lst (n + 1) M
    have eII : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) (auxiliaryItem₄ M (0 : Fin (n + 1) → ℂ)) = NormalisedPrincipalSeries M := (lst (n + 1) M 0 0 0 0).2.2.2.2.2.2 𝕜 _ g
    have hf' : f ∈ NormalisedPrincipalSeries (auxiliaryItem₄ M (0 : Fin (n + 1) → ℂ)) := by rw [eII]; exact hf
    have eIA : ∀ B, LoweredFirstRowIntegral μ c l w k p (auxiliaryItem₄ M (0 : Fin (n + 1) → ℂ)) B f = LoweredFirstRowIntegral μ c l w k p M B f := by
      intro B
      rw [LoweredFirstRowIntegral, LoweredFirstRowIntegral, Sit_congr lst w k p (g n (Nat.lt_succ_self n)), l_congr hl fun i hi => g i (by omega)]
    show J _ f = _
    rw [h3 _ f hf', ← stab 𝕜 μ n c ι w k p l hμ hc hS hl _ 1 _ (h1 _) _ (fun i _ => by simp) _ (h2 _) (max (A (auxiliaryItem₄ M (0 : Fin (n + 1) → ℂ))) A') (le_max_left _ _) f hf',
      eIA, stab 𝕜 μ n c ι w k p l hμ hc hS hl L R a' hG M hM A' hA' _ (le_max_right _ _) f hf]

end GeneralLinearForms.Proofs₂.JacquetFunctionalConstruction
