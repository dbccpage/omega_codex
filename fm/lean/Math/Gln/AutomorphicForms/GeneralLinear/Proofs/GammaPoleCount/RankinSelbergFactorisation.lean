import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.Integrand
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GlobalIntegral
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.LocalIntegralConvergence
import Gln.AutomorphicForms.GeneralLinear.GammaPoleCount.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaSplitting
open GeneralLinearForms.Proofs₂.GlobalZetaIntegrand (co_facts continuous_exp_mul_logNormDet H_int H_inv continuous_of_dfin tensor_card rel)
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

def Zone : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (ν : Measure (GL (Fin m) ℝ)) (c : ℤ) (S : Finset (Pl k)) (M : (Ad k)ˣ) (a b : Sys k)
    (κ' : G k m → ℂ) (sh : G k (m + 1) → ℂ) (a₁ : G k m → ℂ), 0 < m → (c = 1 ∨ c = -1) → (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → NuK ν → WhittakerRays.IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff c S a sh → IsWhittakerTypeWeight S (c : k) a₁ →
  (∀ u ∉ S, (b u).card = m ∧ (0 : ℂ) ∉ b u) → (∃ C : ℝ, ∀ u ∉ S, ∀ z ∈ b u, ‖z‖ ≤ q u ^ C) →
  ∃ Z z : ℂ → ℂ, (∃ σ : ℝ, ContinuousOn Z {s | σ < s.re}) ∧ IsFiniteExponentialSum z ∧
    (∀ Λ, GammaPoleCount.EuR S (fun u => ten (a u) (b u)) Λ → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Z s = z s * Λ s) ∧
    ∀ (v : G k m → ℂ) W' w, Continuous v → (∃ C, ∀ g, ‖v g‖ ≤ C) → IsInvariantRationalUnipotentFromRow m v → Lev Set.univ M v → (∀ u ∉ S, Sat u v (b u)) → WhittakerFactorsAtInfinity A (-c) v κ' W' → (∀ τ, IsWhittakerTypeWithGauges ((-c : ℤ) : ℝ) (W' τ)) → (∀ τ, IsWhittakerModerateUnderCentre (c : ℝ) (w τ)) →
      IsGaugeDominated (rs (ArchimedeanConverse.WhittakerProduct₂ w sh) a₁) → IsUnipotentEquivariant₃ (c : k) (rs (ArchimedeanConverse.WhittakerProduct₂ w sh) a₁) →
      ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → (∀ τ, INi volume ν (archZetaIntegrand m.le_succ (w τ) (W' τ) s)) ∧
        zt ((-c : ℤ) : k) (rs (ArchimedeanConverse.WhittakerProduct₂ w sh) a₁) v (s - 1 / 2) = Z s * ∏ τ, ze volume ν m.le_succ (w τ) (W' τ) s

theorem norm_le_of_mem_tensorMultiset (a b : Multiset ℂ) (Q C : ℝ) (hQ : 0 < Q) (ha : ∀ z ∈ a, ‖z‖ ≤ Q ^ 2) (hb : ∀ z ∈ b, ‖z‖ ≤ Q ^ C) : ∀ z ∈ ten a b, ‖z‖ ≤ Q ^ (2 + C) := by
  intro z hz
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_mul, Real.rpow_add hQ, Real.rpow_two]
  exact mul_le_mul (ha x hx) (hb y hy) (norm_nonneg _) (pow_pos hQ 2).le

theorem zone : ConverseTheoremPreliminaries.St_base → GammaMultiplicativity.GaugeIntegrableFarRight → GammaMultiplicativity.WhittakerProductIntegrable → RankinSelbergEulerFactorisation → EulerProductConvergesRightHalfPlane → RankinSelbergUnramifiedComputation → RestrictedIntegralExponentialSum → RealLocalIntegralConverges → Zone := by
  intro hb hL1 hwh heZ heC hloc hnk hcv k _ _ _ _ A m ν c S M a b κ' sh a₁ h0 hc hA hν hU hsh ha1 hbb ⟨Cb, hCb⟩
  obtain ⟨z, dz, hz⟩ := hnk k A m ν c S M a κ' sh a₁ h0 hc hA hν hU hsh ha1
  obtain ⟨σE, mE, cE⟩ := heC k S (fun u => ten (a u) (b u)) ((m + 1) * m) (2 + Cb) (fun u hu =>
    ⟨by rw [tensor_card, (hsh.sat u hu).1.1, (hbb u hu).1],
      norm_le_of_mem_tensorMultiset _ _ _ _ (lt_trans one_pos (GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality.one_lt_q u)) (fun z hz => ((hsh.sat u hu).2 z hz).2) (hCb u hu)⟩)
  refine ⟨fun s => z s * ∏' u : {u // u ∉ S}, (eulerFactorPolynomial (ten (a u) (b u)) (qs u.1 s))⁻¹, z, ⟨σE, (continuous_of_dfin dz).continuousOn.mul cE⟩, dz,
    fun Λ ⟨σ, hΛ⟩ => ⟨σ, fun s hs => congrArg (z s * ·) (hΛ s hs).tprod_eq⟩, ?_⟩
  intro v W' w hvc ⟨C0, hC0⟩ hq hlev hsat hF hW' hw hG hN
  obtain ⟨σ0, hσ0⟩ := hL1 k m _ 0 hG
  choose σf hσf using fun τ => hcv m ν hν (c : ℝ) (w τ) (W' τ) (hw τ).1 (by simpa using hW' τ) (by rcases hc with rfl | rfl <;> simp)
  obtain ⟨σ1, hσ1⟩ := (Finset.univ.image σf).exists_le
  refine ⟨max (max σE (σ0 + 1 / 2)) σ1, fun s hs => ?_⟩
  have s1 : σ1 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have s2 : σE < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
  have s3 : σ0 + 1 / 2 < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
  have i1 : ∀ τ, INi volume ν (archZetaIntegrand m.le_succ (w τ) (W' τ) s) := fun τ =>
    hσf τ s (lt_of_le_of_lt (hσ1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ τ))) s1)
  refine ⟨i1, ?_⟩
  have nk := hz v W' w s hvc ⟨C0, hC0⟩ hq hlev (fun u hu => (hsat u hu).2.1) hF hW' hw hG hN i1
  unfold zt
  by_cases hne : ∃ g, co ((-c : ℤ) : k) 0 v g ≠ 0
  · have cf := co_facts hb ((-c : ℤ) : k) v hvc C0 hC0 hq
    have ec : ((-c : ℤ) : k) = -(c : k) := Int.cast_neg c
    have hint : Integrable (fun h => rs (ArchimedeanConverse.WhittakerProduct₂ w sh) a₁ h * co ((-c : ℤ) : k) 0 v h * exp ((s - 1 / 2) * lnd h)) (qm k m 0) := by
      rw [ec]
      refine H_int hb hwh (c : k) _ v (s - 1 / 2) hG.1 hN hvc C0 hC0 hq ?_
      have := hσ0 (s.re - 1 / 2) (by linarith)
      simpa using this
    have := heZ k m S (fun h => rs (ArchimedeanConverse.WhittakerProduct₂ w sh) a₁ h * co ((-c : ℤ) : k) 0 v h * exp ((s - 1 / 2) * lnd h)) (fun u => eulerFactorPolynomial (ten (a u) (b u)) (qs u s)) _
      ((hG.1.mul cf.1).mul (continuous_exp_mul_logNormDet hb _)).measurable (H_inv hb (c : k) _ _ _ hN (ec ▸ cf.2)) hint (fun u hu => ?_) (mE s s2).hasProd
    · rw [this, nk]; ring
    · obtain ⟨ϖ, c0, hϖ, r1, r2⟩ := hloc k m c S a sh v h0 hc hU hsh hvc hq hne u hu (b u) (hsat u hu) (hbb u hu).2
      exact ⟨ϖ, fun l => c0 l * exp ((s - 1 / 2) * lnd (finitePlaceEmbedding u (dg fun j => ϖ ^ l j) : G k m)), hϖ,
        fun g l hg => rel hb A hA S (c : k) a₁ ha1 w sh _ _ u hu _ g (c0 l) (r1 g l hg), fun L hL => r2 s L hL⟩
  · push Not at hne
    simp only [hne, mul_zero, zero_mul, integral_zero] at nk ⊢
    rw [mul_right_comm, ← nk, zero_mul]

end GeneralLinearForms.Proofs₂.ZetaSplitting
