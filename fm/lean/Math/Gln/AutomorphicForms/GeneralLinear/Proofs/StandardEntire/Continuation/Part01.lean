import Gln.AutomorphicForms.GeneralLinear.StandardLFunctions.Continuation
import Gln.AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.TrivialExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.StandardContinuationFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WeightedTestVectors GeneralLinearForms.Proofs₂.TestVectorTrivialExtension

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_dif → AdelicAnalysis.St_char → AdelicAnalysis.TrivialExtensionDatumExists → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → RankinSelbergIntegrals.ExistsPreparedData → RankinSelbergIntegrals.RankinSelbergAuxiliaryStatement →
    UniformDecay.TestFamilyWithUniformDecay → UniformDecay.UnfoldedIntegralContinuation → RankinSelbergIntegrals.PairIntegrandLocalFactors → GeneralLinearForms.StandardEntire.St_c1 := by
  intro hbas hdif hchar hdat1 hmat hco1 hprep hfit hfamE hconE hLocP k _ _ _ f S a ε hn hpar hε
  obtain ⟨n, hpos, φf, hcusp⟩ := f
  simp only at hn
  subst hn
  have B := hbas k
  obtain ⟨X, hXι, hXc, -⟩ := hdat1 k
  obtain ⟨D, hD⟩ := hdif k
  have co1 := hco1 k 1 X.c
  have hcoT : ∀ φ : G k 1 → ℂ, co X.c 0 φ = φ := fun φ => co1.top 0 φ le_rfl
  have hc : X.c ≠ 0 := by rw [hXc]; exact one_ne_zero
  set t : Fin 1 → (Ad k)ˣ := fun _ => 1 with ht
  have hιt : X.ιu ∘ t = t := funext fun _ => map_one _
  obtain ⟨η, M₁, φ, hP, hW, hprod⟩ := hprep k k X ⟨1, hpos, φf, hcusp⟩ S a X.c D t hc hD
    (parUp _ S a hpar) (base_const_one _ _ _)
  obtain ⟨v, ε', M₀, K, e, hvs, hvc, hv0, hε', hfam⟩ :=
    hfamE k k 1 X η S a M₁ φ t D D ε (by norm_num) hε hD hD hP (fun i _ => rfl)
  obtain ⟨C, hC⟩ := hfit k k X D M₁ 1 S (by norm_num) hP.md
  obtain ⟨M, hFit, -⟩ := hC S subset_rfl
  obtain ⟨T, -, hDk, hTin, -, hΦ⟩ := hfam S subset_rfl 1 M hFit (by rw [hιt]; exact base_const_one _ _ _)
  set Φ : (Fin 1 → Ad k) → AdelicBoundedContinuous k 1 := fun x => if cut (M ^ e) x then T (v (pinf ∘ x)) else 0 with hΦdef
  obtain ⟨hΦc, -, hFam, hWhi⟩ := hΦ Φ (fun x => rfl)
  set A : ℕ → G k 1 → ℂ := fun p g => co X.c p (Φ (lastRow₄ g)) (X.j le_rfl g) with hAdef
  have hj : ∀ g, X.j le_rfl g = g := j_id (hmat (Ad k) 1) X hXι
  have hA0 : ∀ g, A 0 g = Φ (lastRow₄ g) g := fun g => by
    simp only [hAdef]; rw [hcoT, hj]
  have hA0c : Continuous (A 0) := by
    have : A 0 = fun g => Φ (lastRow₄ g) g := funext hA0
    rw [this]
    exact continuous_eval.comp ((hΦc.comp continuous_lrow).prodMk continuous_id)
  have hW₀ : co X.c 0 φ (dg (X.ιu ∘ t)) ≠ 0 := by rw [hιt]; exact hW
  obtain ⟨u, hu⟩ := (hchar k).2 η hP.ch
  refine ⟨t, ε', M, M ^ e, M₀, K, co X.c 0 φ (dg (X.ιu ∘ t)), 1 + u * I, A, hε', hW₀, by simp,
    modulus_pow₆ hFit.md e, hFam, hA0c.measurable, ?_, ?_⟩
  · have hA1 : A 0 (dg t) ≠ 0 := by
      have := hFam.low 1 (near_one _ hε'.le _)
      rw [mul_one] at this
      intro h0; rw [h0, norm_zero] at this
      exact hW₀ (norm_eq_zero.1 (by linarith [norm_nonneg (co X.c 0 φ (dg (X.ιu ∘ t)))]))
    set φ' : AdelicBoundedContinuous k 1 := BoundedContinuousFunction.const (G k 1) (1 : ℂ) with hφ'
    have hφ'co : ∀ g, co (-1) 0 (⇑φ') g = 1 := fun g => by rw [(hco1 k 1 (-1)).top 0 _ le_rfl]; rfl
    have hIn' : In (1 : (Ad k)ˣ →* ℂ) (S : Set (Pl k)) SatakeSystemBackground.one φ' :=
      ⟨⟨fun γ g _ => rfl, fun i h1 h2 => absurd h2 (by omega)⟩, fun z g => by simp [φ'], fun v _ => sat_one v⟩
    have hL := hLocP k 1 1 le_rfl X η 1 1 S a SatakeSystemBackground.one t (X.ιu ∘ t) D (fun _ => 1) (A 0) φ' (by norm_num) hXι hD
      hWhi hIn' (by rw [hιt]; exact base_const_one _ _ _) (base_const_one _ _ _)
      (fun v hv => ⟨fun _ _ _ => by simp, hprod v fun h => hv (Finset.mem_coe.1 ((mem_ov_self_iff _ _).1 h)),
        by simp [SatakeSystemBackground.one]⟩) hA1 (by rw [hφ'co]; exact one_ne_zero)
    intro v hv
    obtain ⟨ϖ, c, hU, h1, h2⟩ := hL v hv
    refine ⟨ϖ, c, hU, fun g l hg => ?_, fun X' L hX hsum => ?_⟩
    · have := h1 g l hg
      simpa [hφ'co] using this
    · have := h2 X' L hX (by simpa using hsum)
      simpa [SatakeSystemBackground.one, eul_one'] using this
  · have hTow : Tow A := by
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp h0 => absurd hp (by omega)⟩
      · obtain rfl : p = 0 := by omega
        exact hA0c.measurable
      · obtain rfl : p = 0 := by omega
        intro γ g hγ
        rw [qs0 hγ, map_one, one_mul]
      · obtain rfl : p = 0 := by omega
        intro y g hy
        rw [zs1 hy, one_mul]
    have hHasAllGauges : HasAllGauges A := by
      intro p hp N
      obtain rfl : p = 0 := by omega
      exact ⟨M₀, K N, fun y t' o hy ho => hFam.ga N y t' o hy ho⟩
    have hLx : ∀ x, IsInvariantRationalUnipotentFromRow 1 (T (v x)) ∧ ∀ y g, T (v x) (blockScalarDiagonal 1 (zr k y) * g) =
        exp (-((1 : ℕ) * u * y) * I) * T (v x) g := by
      intro x
      have hI := hTin x
      refine ⟨fun γ g hγ => hI.1.1 γ g hγ, fun y g => ?_⟩
      simp only [hI.2.1, hu, Nat.cast_one, one_mul]
    have hform : ∀ g, A (1 - 1) g = if cut (M ^ e) (lastRow₄ g) then T (v (pinf ∘ lastRow₄ g)) g else 0 := by
      intro g
      show A 0 g = _
      rw [hA0]
      simp only [hΦdef]
      split_ifs <;> simp
    obtain ⟨J, P, hJ, hJP⟩ := hconE k 1 (AdelicBoundedContinuous k 1) v (M ^ e) T u A (by norm_num) hvs hvc hv0
      (modulus_univ₂ (modulus_pow₆ hFit.md e)) hLx hDk hTow hHasAllGauges hform
    intro N
    refine ⟨J, P, hJ.differentiableOn, fun s hs => ?_⟩
    have := hJP s (by simpa using hs)
    simpa using this

end GeneralLinearForms.Proofs₂.StandardContinuationFirstPart
