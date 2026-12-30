import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.CoefficientFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctional.CompactMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffWhittakerCoefficient
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.ClosurePreservation (act_eq comm bound act_cont moderateGrowth_act avg_sum co_cont)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (dec ty co_lev near_on near_one near_mono o_lev)

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]

theorem z00 (K : AdelicBasicFactsHold) (hC : EisensteinSums.MirabolicCoefficientProperties) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {c : k} {S : Finset (Pl k)} {M₀ : (Ad k)ˣ}
    {μ : G k (m + 1) →₀ ℂ} {Θ₁ : G k (m + 1) → ℂ} (hc : Continuous Θ₁) (hi : IsInvariantRationalUnipotentFromRow (m + 1) Θ₁) (hl : Lev S M₀ Θ₁)
    (hΛ : ∀ Λ : G k (m + 1) → ℂ, Lev S M₀ Λ → ∀ g x, IsTrivialOffPlaces S g → IsUnipotentFromRow m g → Ofs S x →
      ∀ p, 0 < p → p ≤ m → IsPartialWhittakerType c S p Λ → act μ Λ (g * x) = 0) :
    ColumnMeansVanishOn c {g | ∀ u ∈ S, HasLastRowZeroOffDiagonal (gv u g)} (act μ Θ₁) := by
  intro p hp0 hpm g hg
  obtain ⟨q, x, z, hq, hqs, hx, hz, hzc, rfl⟩ := dec K.cmp K.mat hg
  obtain ⟨h1, h2, h3, _⟩ := hC k (m + 1) c Θ₁ (m + 1) hc hi p (by omega)
  rw [hL k (m + 1) c p μ Θ₁ hc]
  refine (avg_sum K.avg μ.support μ (fun y x' => co c p Θ₁ (col p x' * (q * x * z) * y)) fun y _ =>
    h1.comp (((GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_col p).mul continuous_const).mul continuous_const)).trans ?_
  have := hΛ (fun g => avg fun x' : Fin p → Ad k => co c p Θ₁ (col p x' * (g * z))) ?_ q x hq hqs hx p hp0 hpm ?_
  · rw [act_eq] at this
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2
    funext x'
    rw [mul_assoc (col p x'), mul_assoc (q * x) z y, hzc y, ← mul_assoc (q * x)]
  · intro y g hy
    show avg _ = avg _
    congr 1
    funext x'
    rw [mul_assoc g y z, ← hzc y, ← mul_assoc g, ← mul_assoc, co_lev hL c p hc hl y _ hy]
  · intro y g hy _
    show avg _ = _ * avg _
    simp only [mul_assoc y g z]
    exact ty K.mat K.avg h1 h2 h3 y (g * z) hy

theorem whittaker_coefficient_act_eq_mul (K : AdelicBasicFactsHold) (hC : EisensteinSums.MirabolicCoefficientProperties) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {c : k} {S : Finset (Pl k)} {M₀ : (Ad k)ˣ}
    {μ : G k (m + 1) →₀ ℂ} {U : Set (G k (m + 1))} {Θ₁ : G k (m + 1) → ℂ}
    (hc : Continuous Θ₁) (hi : IsInvariantRationalUnipotentFromRow (m + 1) Θ₁) (hl : Lev S M₀ Θ₁) (hU : ∀ η ∈ U, Near S 0 M₀ η)
    (hΛ : ∀ Λ : G k (m + 1) → ℂ, Lev S M₀ Λ → ∀ g x, IsTrivialOffPlaces S g → IsUnipotentFromRow m g → Ofs S x → IsPartialWhittakerType c S 0 Λ →
      (∀ b, ∀ η ∈ U, IsUnipotentFromRow 0 b → g = b * η → act μ Λ (g * x) = Λ (b * x)) ∧
      ((∀ b, ∀ η ∈ U, IsUnipotentFromRow 0 b → g ≠ b * η) → act μ Λ (g * x) = 0))
    (h : G k m) (y : G k (m + 1)) (hh : IsTrivialOffPlaces S h) (hy : Ofs S y) :
    co c 0 (act μ Θ₁) (uh h * y) = EigenvectorFromZeros.aS c U h * co c 0 Θ₁ y := by
  have hm := K.mat (Ad k) (m + 1)
  obtain ⟨_, _, h3, _⟩ := hC k (m + 1) c Θ₁ (m + 1) hc hi 0 (by omega)
  have ty0 : IsPartialWhittakerType c S 0 (co c 0 Θ₁) := fun y g hy _ => h3 y g ((hm.z0 y).2.2.1.1 ((hm.z0 y).2.1.2 hy))
  have ho : IsTrivialOffPlaces S (uh h : G k (m + 1)) := ⟨by rw [archComponent_adelicBlockEmbed, hh.1, map_one], fun v hv => by rw [localComponent_adelicBlockEmbed₂, hh.2 v hv, map_one]⟩
  obtain ⟨h1, h2⟩ := hΛ _ (co_lev hL c 0 hc hl) (uh h) y ho
    (((hm.up m m.le_succ h).2.1 m le_rfl).2 ((K.mat (Ad k) m).z0 h).2.2.2.2.1) hy ty0
  rw [hL k (m + 1) c 0 μ Θ₁ hc]
  by_cases E : ∃ b : G k (m + 1), Uni b ∧ ∃ η ∈ U, uh h = b * η
  · obtain ⟨hb, η, hη, eq⟩ := E.choose_spec
    have hη' := near_on (hU η hη)
    have hbo : IsTrivialOffPlaces S E.choose := by
      refine ⟨?_, fun v hv => ?_⟩
      · have := congrArg glInfiniteComponent eq
        rw [map_mul, ho.1, hη'.1, mul_one] at this
        exact this.symm
      · have := congrArg (gv v) eq
        rw [map_mul, ho.2 v hv, hη'.2 v hv, mul_one] at this
        exact this.symm
    rw [h1 _ η hη ((hm.z0 _).1.1 hb) eq, ty0 _ _ ((hm.z0 _).2.1.1 hb) hbo, EigenvectorFromZeros.aS, dif_pos E]
  · rw [h2 fun b η hη hb eq => E ⟨b, (hm.z0 b).1.2 hb, η, hη, eq⟩, EigenvectorFromZeros.aS, dif_neg E, zero_mul]

theorem main : ConverseTheoremPreliminaries.St_base → EigenvectorFromZeros.AdelicBasicFactsHold → MirabolicExpansion.St_co1 → RecurrencesAndSeparation.CoefficientTranslationLinearity → WhittakerRays.St_cut → EisensteinSums.MirabolicCoefficientProperties → RamifiedCutoffCombinationExists := by
  intro _ K _ hL hcut hC k _ _ _ _ m S M hS hM
  obtain ⟨μ, M', U, hM', hμ, hU, hU4, hΛ⟩ := hcut k (m + 1) 1 S M 0 m one_ne_zero (Nat.zero_le _) (Nat.lt_succ_self m) hS hM
  have hon : ∀ y ∈ μ.support, IsTrivialOffPlaces S y := fun y hy => (hμ y hy).1
  refine ⟨μ, M', EigenvectorFromZeros.aS 1 U, hM', hon, ?_, fun Θ hc hi hlv => ?_⟩
  · obtain ⟨b, η', hη', hb, _, e⟩ := hU4 1 (near_one _ _) ((K.mat _ _).qs m).1
    have E : ∃ b : G k (m + 1), Uni b ∧ ∃ η ∈ U, uh (1 : G k m) = b * η :=
      ⟨b, ((K.mat _ _).z0 b).1.2 hb, η', hη', by rw [map_one]; exact e⟩
    rw [EigenvectorFromZeros.aS, dif_pos E]
    intro h0
    have := GeneralLinearForms.Proofs₂.UnipotentMeanFiniteSum.norm_psi (k := k) (algebraMap k _ 1 * sup 0 E.choose)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · have hl : Lev S M Θ := fun y g hy => hlv y g (near_mono hy (Set.subset_univ _) fun u => le_rfl)
    exact ⟨o_lev K.cmp hon hc hM hM' hlv (hΛ Θ hl).1,
      z00 K hC hL hc hi hl fun Λ h g x hg hq hx => ((hΛ Λ h).2 g x hg hq hx).1,
      fun h y hh hy => whittaker_coefficient_act_eq_mul K hC hL hc hi hl hU (fun Λ h g x hg hq hx => ((hΛ Λ h).2 g x hg hq hx).2) h y hh hy⟩

end GeneralLinearForms.Proofs₂.CutoffWhittakerCoefficient
