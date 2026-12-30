import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGeneric.DualIntegral
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.PureTensorDivisibility
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeLFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ProductRegrouping
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ENNReal
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (scA aI G1 Γ1)
open RankinSelbergTheory (G ArchimedeanGL₃ GF RightDerivativesBounded₂ Fix IsRationalFundamentalDomain IsSmoothBoundedCuspidal EqualRankIntegral₂ pureTensor₃ lr ad RapidDecayWithFourier Bd nd FT)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace TwoVectorContinuationBounds
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem norm_int_le {μ : Measure (G K n)} {DP : Set (G K n)} {F : G K n → ℂ} {Ψ : RankinSelbergTheory.AdelicRowVector K (Fin n) → ℂ} {s : ℂ} {T : ℝ}
    (T0 : 0 ≤ T) (hI : IntegrableOn (fun g => F g * (Ψ (lr g) * (ad g : ℂ) ^ s)) DP μ)
    (h : ∫⁻ g in DP, ‖F g‖ₑ * ‖Ψ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ s.re) ∂μ ≤ ENNReal.ofReal T) :
    ∫ g in DP, ‖F g * (Ψ (lr g) * (ad g : ℂ) ^ s)‖ ∂μ ≤ T := by
  rw [integral_norm_eq_lintegral_enorm hI.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal T0 (le_trans (le_of_eq ?_) h)
  refine lintegral_congr fun g => ?_
  rw [enorm_mul, enorm_mul, mul_assoc, ← ofReal_norm ((ad g : ℂ) ^ s), Complex.norm_cpow_eq_rpow_re_of_pos (RankinSelbergTheory.ad_pos g)]

theorem cont_alg {J E₀ : ℂ → ℂ} {R a b : ℂ} {N : ℝ} (hN : N ≠ 0) (dE : Differentiable ℂ E₀)
    (h : ∀ s : ℂ, 1 < s.re → J s = E₀ s + R * (a / (N * (s - 1) + 0) - b / (N * s + 0))) :
    Cont (fun s => s * (s - 1) * E₀ s + R * (s * a - (s - 1) * b) / N) J := by
  refine ⟨((differentiable_id.mul (differentiable_id.sub_const 1)).mul dE).add
    (((((differentiable_id.mul_const a).sub ((differentiable_id.sub_const 1).mul_const b)).const_mul R)).div_const _), fun s hs => ?_⟩
  have s0 : s ≠ 0 := fun e => by simp [e] at hs; linarith
  have s1 : s - 1 ≠ 0 := fun e => by
    have : s = 1 := sub_eq_zero.1 e
    simp [this] at hs
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [h s hs]
  field_simp
  ring

theorem e_bd {s E R a b : ℂ} {N M' c D A : ℝ} (h1 : ‖s‖ ≤ M') (h2 : ‖s - 1‖ ≤ M') (c0 : 0 ≤ c) (D0 : 0 ≤ D) (A0 : 0 ≤ A)
    (hE : ‖E‖ ≤ c * D * A) (hR : ‖R‖ ≤ c * D) :
    ‖s * (s - 1) * E + R * (s * a - (s - 1) * b) / N‖ ≤ (M' * M' * (c * A) + c * (M' * (‖a‖ + ‖b‖)) / |N|) * D := by
  have M0 : 0 ≤ M' := (norm_nonneg _).trans h1
  have p1 : ‖s * (s - 1) * E‖ ≤ M' * M' * (c * A) * D := by
    rw [norm_mul, norm_mul]
    calc _ ≤ M' * M' * (c * D * A) := by gcongr
      _ = _ := by ring
  have p2 : ‖s * a - (s - 1) * b‖ ≤ M' * (‖a‖ + ‖b‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add]
    gcongr
  have p3 : ‖R * (s * a - (s - 1) * b) / N‖ ≤ c * (M' * (‖a‖ + ‖b‖)) / |N| * D := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ c * D * (M' * (‖a‖ + ‖b‖)) / |N| := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add p1 p3
    _ = _ := by ring

theorem re_gap (C₀ : Set ℂ) (hC : IsCompact C₀) : ∃ x : ℝ, 1 < x ∧ ((∀ s ∈ C₀, 1 < s.re) → ∀ s ∈ C₀, x ≤ s.re) := by
  by_cases h : (∀ s ∈ C₀, 1 < s.re) ∧ C₀.Nonempty
  · obtain ⟨s₀, h₀, hm⟩ := hC.exists_isMinOn h.2 Complex.continuous_re.continuousOn
    exact ⟨s₀.re, h.1 _ h₀, fun _ s hs => hm hs⟩
  · refine ⟨2, by norm_num, fun a s hs => ?_⟩
    exact absurd ⟨a, ⟨s, hs⟩⟩ h

end TwoVectorContinuationBounds

theorem TwoVectorContinuationBounds.continuation_bound_holds : BoundedContinuation := by
  intro K _ _ n μ DP U Φ Φv hn hμ hP hU hΦv
  have finiteSchwartzBruhat_prod₂ : RankinSelbergTheory.D.FiniteSchwartzBruhat (RankinSelbergTheory.EqualRankIntegral.PhF Φv) := (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible hΦv).finiteSchwartzBruhat_prod₂
  have sb : RapidDecayWithFourier (pureTensor₃ (⇑Φ) (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) := RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor Φ finiteSchwartzBruhat_prod₂
  refine ⟨sb.1.1, fun C₀ hC₀ => ?_⟩
  set Ψ := pureTensor₃ (⇑Φ) (RankinSelbergTheory.EqualRankIntegral.PhF Φv) with hΨ
  obtain ⟨N₁, p₁, b₁⟩ := sb.1.2
  obtain ⟨N₂, p₂, b₂⟩ := sb.2.2
  set L := N₁ * N₂ with hL
  have L0 : 0 < L := Nat.mul_pos p₁ p₂
  obtain ⟨M, hM⟩ := hC₀.isBounded.exists_norm_le
  obtain ⟨x', x1, hx'⟩ := TwoVectorContinuationBounds.re_gap C₀ hC₀
  let μ₁ : Measure (G1 K (Fin n)) := Measure.haar
  obtain ⟨D₁, -, hD₁⟩ := RankinSelbergTheory.L2.exists_fd (Γ1 K (Fin n))
  obtain ⟨c, k₁, C₁, c0, hJE⟩ := RankinSelbergTheory.D.je RankinSelbergTheory.A2.decay K n μ DP μ₁ D₁ U L (-M) M hn hμ hP inferInstance (hD₁ μ₁) hU L0
  obtain ⟨k₂, C₂, hJL⟩ := RankinSelbergTheory.D.jl RankinSelbergTheory.A2.decay K n μ DP U L x' M hn hμ hP hU L0 x1
  set k := max k₁ k₂ with hk
  obtain ⟨A₁, a₁⟩ := b₁ (k : ℝ)
  obtain ⟨A₂, a₂⟩ := b₂ (k : ℝ)
  have A₁0 := a₁.nonneg
  have A₂0 := a₂.nonneg
  set A := A₁ + A₂ with hA
  have A0 : 0 ≤ A := by positivity
  have e₁ : ∀ k' : ℕ, k' ≤ k → Bd L k' A Ψ := fun k' e =>
    a₁.mono (Nat.cast_le.2 e) (by linarith) N₂
  have e₂ : ∀ k' : ℕ, k' ≤ k → Bd L k' A (FT Ψ) := fun k' e => by
    have := a₂.mono (Nat.cast_le.2 e) (show A₂ ≤ A by linarith) N₁
    rwa [mul_comm] at this
  have nd0 : nd K (Fin n) ≠ 0 := by
    have : NeZero n := ⟨hn.ne'⟩
    exact RankinSelbergTheory.archimedeanDimension_pos.ne'
  set M' := |M| + 1 with hM'
  have M'0 : 0 ≤ M' := by positivity
  set T := ‖FT Ψ 0‖ + ‖Ψ 0‖ with hT
  have T0 : 0 ≤ T := by positivity
  set Q := M' * M' * (|C₁| * A) + |C₁| * (M' * T) / |nd K (Fin n)| with hQ
  have Q0 : 0 ≤ Q := by positivity
  have C0 : 0 ≤ |C₂| * A := by positivity
  refine ⟨k, Q + |C₂| * A, by positivity, fun φ φ' B B' hφ hf hB hφ' hB' ha => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (RankinSelbergTheory.D.norm_le_of_seminormBound hB 1)
  have B0' : 0 ≤ B' := (norm_nonneg _).trans (RankinSelbergTheory.D.norm_le_of_seminormBound hB' 1)
  have ha0 : ∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (0 * τ) * (φ g * φ' g) := fun τ g => by
    simpa using ha τ g
  obtain ⟨E₀, dE, bE, R, hR, hs⟩ : ∃ E₀ : ℂ → ℂ, Differentiable ℂ E₀ ∧ (∀ s : ℂ, -M ≤ s.re → s.re ≤ M → ‖E₀ s‖ ≤ C₁ * B * B' * A) ∧
      ∃ R : ℂ, ‖R‖ ≤ C₁ * B * B' ∧ ∀ s : ℂ, 1 < s.re →
        IntegrableOn (fun g => φ g * φ' g * (Ψ (lr g) * (ad g : ℂ) ^ s)) DP μ ∧ EqualRankIntegral₂ μ DP φ φ' Ψ s =
          E₀ s + R * (FT Ψ 0 / (nd K (Fin n) * (s - 1) + 0) - Ψ 0 / (nd K (Fin n) * s + 0)) := by
    obtain ⟨E₀, dE, bE, h⟩ := hJE φ φ' B B' Ψ A 0 hφ hf
      (RankinSelbergTheory.D.rightDerivativesBounded_mono hB (le_max_left _ _)) hφ' (RankinSelbergTheory.D.rightDerivativesBounded_mono hB' (Nat.zero_le _)) sb (e₁ _ (le_max_left _ _))
      (e₂ _ (le_max_left _ _)) rfl ha0
    exact ⟨E₀, dE, bE, _, h.1, fun s hs => (h.2 s).1 hs⟩
  have D0 : 0 ≤ B * B' := by positivity
  refine ⟨⟨_, TwoVectorContinuationBounds.cont_alg nd0 dE fun s h => (hs s h).2, fun s hsC => ?_⟩, fun s hsC h1 hall => ⟨(hs s h1).1, ?_⟩⟩
  · have m1 : ‖s‖ ≤ M := hM s hsC
    have m2 : ‖s‖ ≤ M' := by have := le_abs_self M; linarith
    have m3 : ‖s - 1‖ ≤ M' := by
      have := norm_sub_le s 1
      have := le_abs_self M
      simp only [norm_one] at *
      linarith
    have r := abs_le.1 ((Complex.abs_re_le_norm s).trans m1)
    have := TwoVectorContinuationBounds.e_bd (A := A) m2 m3 (a := FT Ψ 0) (b := Ψ 0) (N := nd K (Fin n)) (c := |C₁|) (D := B * B') (E := E₀ s) (R := R)
      (abs_nonneg _) D0 A0 (by
        refine (bE s r.1 r.2).trans ?_
        have := le_abs_self C₁
        have : 0 ≤ B * B' * A := by positivity
        nlinarith)
      (by
        refine hR.trans ?_
        have := le_abs_self C₁
        nlinarith)
    refine this.trans ?_
    have : 0 ≤ |C₂| * A * (B * B') := by positivity
    rw [mul_assoc (Q + _)]
    nlinarith
  · have := hJL φ φ' B B' Ψ A 0 hφ hf (RankinSelbergTheory.D.rightDerivativesBounded_mono hB (le_max_right _ _)) hφ' (RankinSelbergTheory.D.rightDerivativesBounded_mono hB' (Nat.zero_le _))
      (e₁ _ (le_max_right _ _)) rfl ha0 s.re (hx' hall s hsC) ((Complex.re_le_norm s).trans (hM s hsC))
    refine TwoVectorContinuationBounds.norm_int_le (F := fun g => φ g * φ' g) (by positivity) (hs s h1).1 (this.trans (ENNReal.ofReal_le_ofReal ?_))
    have := le_abs_self C₂
    have e : 0 ≤ B * B' * A := by positivity
    have e2 : 0 ≤ Q * (B * B') := by positivity
    rw [mul_assoc (Q + _)]
    nlinarith
end DedekindConjecture
end
end
section
namespace DedekindConjecture

theorem pureTensorZetaDivisibility_of (h1 : UnfoldingPureTensors) (h2 : FiniteIntegralsEntireMultiple) (h3 : ArchimedeanIntegralHolomorphic) (h4 : GaugeG) (h5 : SmoothVectorsInfinitesimalChar) : PureTensorZetaDivisibility := TwoVectorContinuationBounds.pureTensorZetaDivisibility_of_unfolding h1 h2 h3 h4 h5

theorem boundedContinuation_holds : BoundedContinuation := TwoVectorContinuationBounds.continuation_bound_holds

end DedekindConjecture
end
section
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace DedekindConjecture.zk
open AutomorphicRepresentationsGL CharactersWithLocalConditions

theorem zeta_diff (K : Type) [Field K] [NumberField K] : DifferentiableOn ℂ (dedekindZeta K) {t | 1 < t.re} := by
  have hab : LSeries.abscissaOfAbsConv (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) ≤ ((1 : ℝ) : EReal) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
    have := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (Complex.ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))
    obtain ⟨x, h1, h2⟩ := (this.and (Ioo_mem_nhdsGT hy)).exists
    refine LSeriesSummable.of_re_le_re (s := x) (by simpa using h2.2.le) ?_
    by_contra h
    exact h1 (by rw [dedekindZeta, LSeries.eq_zero_of_not_LSeriesSummable _ _ h, mul_zero])
  refine (LSeries_differentiableOn _).mono fun t ht => lt_of_le_of_lt hab ?_
  exact_mod_cast ht

theorem zeta_tr {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (e : K ≃+* K') {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = dedekindZeta K' s := by
  have h1 := ArtinSatoTate.eulerZ K s hs
  have h2 := ArtinSatoTate.eulerZ K' s hs
  let ev := ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv e)
  refine h1.unique ?_
  have h3 := (Equiv.hasProd_iff ev).2 h2
  convert h3 using 2 with v
  simp only [Function.comp]
  rw [ArtinSatoTate.Tr.norm_tr e (v' := ev v) rfl]

theorem ex_fld (K : Type) [Field K] [NumberField K] : ∃ (k : Fld) (_ : NumberField k), Nonempty (K ≃+* k) := by
  let φ : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let e := AlgEquiv.ofInjectiveField φ
  haveI : FiniteDimensional ℚ φ.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  exact ⟨φ.fieldRange, ⟨⟩, ⟨e.toRingEquiv⟩⟩

theorem eq_mul_dedekindZeta_of_eval_eq_one_sub {k : Fld} [NumberField k] {P : RankinSelbergTheory.Pl k → Polynomial ℂ} (hP : ∀ v y, (P v).eval y = 1 - y) {Q f : ℂ → ℂ}
    (h : RankinSelbergTheory.HasEulerProductFarRight P Q f) : ∃ x : ℝ, ∀ s : ℂ, x < s.re → f s = Q s * dedekindZeta k s := by
  obtain ⟨x₀, hx⟩ := h
  refine ⟨max x₀ 1, fun s hs => ?_⟩
  obtain ⟨a, ha, e⟩ := hx s ((le_max_left _ _).trans_lt hs)
  have h1 : 1 < s.re := (le_max_right _ _).trans_lt hs
  have := ArtinSatoTate.eulerZ k s h1
  have e2 : (fun v : RankinSelbergTheory.Pl k => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) =
      fun v => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := funext fun v => by
    rw [hP]; simp [SymplecticTransfer.qv]
  rw [e2] at ha
  rw [e, ha.unique this]

theorem van {Z fG g Q a b E R : ℂ → ℂ} {c : ℂ} (dZ : Differentiable ℂ Z) (dQ : Differentiable ℂ Q) (db : Differentiable ℂ b)
    (cE : Continuous E) (cR : Continuous R) (Q0 : Q ≠ 0) (b0 : b ≠ 0)
    (h1 : ∀ s, (s - 1) * fG s = Q s * Z s) (h2 : ∀ s, (s - 1) * g s = Q (1 - s) * Z s)
    (fe : ∀ s, fG s * b s = a s * E s * g (1 - s)) (gj : ∀ s, a s * R (1 - s) = c * b s * R s) (z : ℂ) :
    z * Z z * R (1 - z) + (z - 1) * E z * c * R z * Z (1 - z) = 0 := by
  have d1 : Continuous fun s : ℂ => 1 - s := continuous_const.sub continuous_id
  let F : ℂ → ℂ := fun s => s * Z s * R (1 - s) + (s - 1) * E s * c * R s * Z (1 - s)
  have cF : Continuous F := ((continuous_id.mul dZ.continuous).mul (cR.comp d1)).add
    (((((continuous_id.sub continuous_const).mul cE).mul continuous_const).mul cR).mul (dZ.continuous.comp d1))
  have key : ∀ s, Q s * (b s * F s) = 0 := fun s => by
    have A := h1 s
    have B := h2 (1 - s)
    rw [sub_sub_cancel] at B
    have C := fe s
    have D := gj s
    simp only [F]
    linear_combination (-s * b s * R (1 - s)) * A + s * (s - 1) * R (1 - s) * C + s * (s - 1) * E s * g (1 - s) * D -
      (s - 1) * b s * E s * c * R s * B
  have k1 : ∀ z, b z * F z = 0 := fun z => BaseChangeAndInduction.CharacterGammaInduction.cancel (F := fun z => b z * F z) dQ Q0 (db.continuous.mul cF).continuousAt (Eventually.of_forall key)
  have k2 : F z = 0 := BaseChangeAndInduction.CharacterGammaInduction.cancel (F := F) db b0 cF.continuousAt (Eventually.of_forall k1)
  exact k2

def RR (k : Type) [Field k] [NumberField k] (s : ℂ) : ℂ := (∏ _w : RP k, (Gammaℝ s)⁻¹) * ∏ _w : CP k, (Gammaℂ s)⁻¹

theorem continuous_RR (k : Type) [Field k] [NumberField k] : Continuous (RR k) := by
  have c1 : Continuous fun s : ℂ => (Gammaℝ s)⁻¹ := differentiable_Gammaℝ_inv.continuous
  have c2 : Continuous fun s : ℂ => (Gammaℂ s)⁻¹ := by
    have : (fun s : ℂ => (Gammaℂ s)⁻¹) = fun s => (Gammaℝ s)⁻¹ * (Gammaℝ (s + 1))⁻¹ := funext fun s => by
      rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    rw [this]
    exact c1.mul (c1.comp (continuous_id.add continuous_const))
  exact (continuous_finsetProd _ fun _ _ => c1).mul (continuous_finsetProd _ fun _ _ => c2)

theorem RR_neg_even_eq_zero (k : Type) [Field k] [NumberField k] (j : ℕ) : RR k (-2 * (j + 1)) = 0 := by
  have hr : Gammaℝ (-2 * (j + 1)) = 0 := Gammaℝ_eq_zero_iff.2 ⟨j + 1, by push_cast; ring⟩
  have hc : Gammaℂ (-2 * (j + 1)) = 0 := by rw [← Gammaℝ_mul_Gammaℝ_add_one, hr, zero_mul]
  obtain ⟨w⟩ : Nonempty (InfinitePlace k) := inferInstance
  rcases w.isReal_or_isComplex with h | h
  · exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ (⟨w, h⟩ : RP k)) (by rw [hr, inv_zero])) _
  · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (⟨w, h⟩ : CP k)) (by rw [hc, inv_zero]))

theorem RR_ne_zero_of_re_pos (k : Type) [Field k] [NumberField k] {s : ℂ} (h : 0 < s.re) : RR k s ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h))
    (Finset.prod_ne_zero_iff.2 fun _ _ => inv_ne_zero (by
      rw [← Gammaℝ_mul_Gammaℝ_add_one]
      exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos h) (Gammaℝ_ne_zero_of_re_pos (by simpa using by linarith))))

theorem ev_one {k : Fld} [NumberField k] (w : AutomorphicTensorProduct.Pl k) (y : ℂ) : (BaseChangeAndInduction.QuadraticCharacterInduction.Lc (x := WeilDeligneTheory.ptV k w) 1).eval y = 1 - y := by
  rw [BaseChangeAndInduction.QuadraticCharacterInduction.Lc, if_pos ⟨0, BaseChangeAndInduction.nu_zero.symm⟩]
  simp

end DedekindConjecture.zk
end
end
section
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace DedekindConjecture.zk
open AutomorphicRepresentationsGL CharactersWithLocalConditions

theorem ex_k (k : Fld) [NumberField k] : ∃ Z, IsDedekindZetaContinuation k Z := by
  haveI : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have u : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J⟩ := BaseChangeAndInduction.TateHarmonicGaussians.exists_rankinSelberg_data_gl_one (Hecke.one k).cusp (Hecke.one k).cusp
  have hL := fun w => BaseChangeAndInduction.QuadraticCharacterInduction.jpssFactors_eq_characterLPolynomial J w
  have l1 : ∀ v : RankinSelbergTheory.Pl k, BaseChangeAndInduction.lch (Hecke.one k) v = 1 := fun v =>
    show (Hecke.one k).loc v = 1 from MonoidHom.ext fun a => by rw [Hecke.loc_apply]; rfl
  have hP : ∀ v y, (P v).eval y = 1 - y := fun v y => by
    rw [(hL v).1, l1]; exact ev_one v y
  have hPd : ∀ v y, (Pd v).eval y = 1 - y := fun v y => by
    rw [(hL v).2, l1, inv_one (G := BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV k v))]; exact ev_one v y
  obtain ⟨Z, dZ, -, -, lZ⟩ := (RankinSelbergTheory.Main.ent k 1 1 _ _ P Pd ε one_pos one_pos u u J).2 0
    ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero, Hecke.one_dual]⟩
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 1 1 (Hecke.one k).cusp (Hecke.one k).cusp one_pos one_pos u u
  have hG := hab _ _ u u (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨da, db, a0, b0, h5⟩ := id hG
  obtain ⟨fG, g, Q, dfG, dg, dQ, Q0, lG, lg, feq⟩ := h5 P Pd ε J
  obtain ⟨-, i1⟩ := ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd k (Hecke.one k) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun x => by simp [Hecke.one])
    (fun x => by simp [Hecke.one, chR, chC])
  obtain ⟨c, c0, hc⟩ := RankinSelbergTheory.Main.gj0 k 1 _ _ _ _ _ _ _ _ _ _ a b one_pos u u i1 i1 hG
  obtain ⟨x1, e1⟩ := eq_mul_dedekindZeta_of_eval_eq_one_sub hP lZ
  obtain ⟨x2, e2⟩ := eq_mul_dedekindZeta_of_eval_eq_one_sub hP lG
  obtain ⟨x3, e3⟩ := eq_mul_dedekindZeta_of_eval_eq_one_sub hPd lg
  have h1 : ∀ s, (s - 1) * fG s = Q s * Z s := ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.ent_eq (X := max x1 x2) (((differentiable_id.sub_const 1)).mul dfG) (dQ.mul dZ)
    fun t ht => by
      rw [e1 t ((le_max_left _ _).trans_lt ht), e2 t ((le_max_right _ _).trans_lt ht)]
      simp; ring
  have d1 : Differentiable ℂ fun s : ℂ => 1 - s := (differentiable_const 1).sub differentiable_id
  have h2 : ∀ s, (s - 1) * g s = Q (1 - s) * Z s := ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.ent_eq (X := max x1 x3) (((differentiable_id.sub_const 1)).mul dg)
    ((dQ.comp d1).mul dZ) fun t ht => by
      rw [e1 t ((le_max_left _ _).trans_lt ht), e3 t ((le_max_right _ _).trans_lt ht)]
      simp; ring
  obtain ⟨S', s1, sc⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.eps_fin RankinSelbergTheory.Main.sha one_pos one_pos J
  have hE' : (fun s => ∏ᶠ v, ε v s) = fun s => ∏ v ∈ S', ε v s := funext fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra h; exact hv (by show ε v s = 1; rw [s1 v h]; rfl)
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    rw [hE']; exact continuous_finsetProd S' fun v _ => sc v
  have gj : ∀ s, a s * RR k (1 - s) = c * b s * RR k s := fun s => by
    simpa [RR, RankinSelbergTheory.iR, RankinSelbergTheory.iC] using hc s
  have fz := van dZ dQ db cE (continuous_RR k) Q0 b0 h1 h2 feq gj
  refine ⟨Z, dZ, fun s hs => ?_, fun j => ?_⟩
  · have hd : DifferentiableOn ℂ (fun t => Z t - (t - 1) * dedekindZeta k t) {t | 1 < t.re} :=
      dZ.differentiableOn.sub (((differentiable_id.sub_const 1).differentiableOn).mul (zeta_diff k))
    have := ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.half_zero (X := 1) (X' := max 1 x1) hd (fun t ht => by
      rw [e1 t ((le_max_right _ _).trans_lt ht)]
      simp) s hs
    exact sub_eq_zero.1 this
  · have hz := fz (-2 * (j + 1))
    rw [RR_neg_even_eq_zero k j] at hz
    have hr : 0 < (1 - (-2 * ((j : ℂ) + 1))).re := by
      simp
      positivity
    have hn : (-2 * ((j : ℂ) + 1)) ≠ 0 := by
      refine mul_ne_zero (by norm_num) ?_
      exact_mod_cast Nat.succ_ne_zero j
    simp only [mul_zero, zero_mul, add_zero] at hz
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 hz).resolve_right (RR_ne_zero_of_re_pos k hr))).resolve_left hn)

end DedekindConjecture.zk
namespace DedekindConjecture
theorem dedekindZetaContinuationExists_holds : DedekindZetaContinuationExists := by
  intro K _ _
  obtain ⟨k, _, ⟨e⟩⟩ := zk.ex_fld K
  obtain ⟨Z, dZ, h1, h2⟩ := zk.ex_k k
  exact ⟨Z, dZ, fun s hs => by rw [h1 s hs, zk.zeta_tr e hs], h2⟩
end DedekindConjecture
end
end
