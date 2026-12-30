import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Unfolding.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFourierIntegrand
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.WhittakerCoefficientIntegral

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem invariant_rational_unipotent (hm : St_mat) (hp : St_psi) (c : k) (A : G k m → ℂ) (hA : IsUnipotentEquivariant₃ c A) (y : GL (Fin m) k) (hy : Uni y) (g : G k m) :
    A (rat y * g) = A g := by
  have hq : IsUnipotentFromRow 0 (rat y : G k m) := ((hm k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 y |>.2.2.1 0 (((hm k m).z0 y).1.1 hy)
  have hu : Uni (rat y : G k m) := ((hm (Ad k) m).z0 _).1.2 hq
  have hs : sup 0 (rat y : G k m) = algebraMap k (Ad k) (sup 0 y) :=
    (((hm k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 y).2.1 0
  rw [hA _ _ hu, hs, ← map_mul, (hp k).2.2.2.1, one_mul]

theorem psi_zero' (hp : St_psi) : psi (0 : Ad k) = 1 := by
  have := (hp k).2.2.2.1 0
  rwa [map_zero] at this

theorem psi_neg' (hp : St_psi) (y : Ad k) : psi (-y) = conj (psi y) := by
  have hψ := hp k
  have h1 : psi (-y) * psi y = 1 := by rw [← hψ.1, neg_add_cancel, psi_zero' hp]
  have h2 : psi y * conj (psi y) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ.2.1]; simp
  calc psi (-y) = psi (-y) * (psi y * conj (psi y)) := by rw [h2, mul_one]
    _ = conj (psi y) := by rw [← mul_assoc, h1, one_mul]

theorem inf_le (K : ℝ) (hK : 0 ≤ K) (r : ℕ) {ι : Type} [Nonempty ι] (g : ι → ℝ) (h1 : ∀ i, 1 ≤ g i) (a : ℝ) (h : ∀ i, a ≤ K * g i ^ r) :
    a ≤ K * (⨅ i, g i) ^ r := by
  have mono : Monotone fun t : ℝ => K * (max t 0) ^ r := fun x y hxy =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hxy) r) hK
  have cont : Continuous fun t : ℝ => K * (max t 0) ^ r := by fun_prop
  have e := Monotone.map_ciInf_of_continuousAt (f := fun t : ℝ => K * (max t 0) ^ r) (g := g) cont.continuousAt mono
    ⟨1, by rintro _ ⟨i, rfl⟩; exact h1 i⟩
  have h0 : (0 : ℝ) ≤ ⨅ i, g i := zero_le_one.trans (le_ciInf h1)
  simp only [max_eq_left h0] at e
  rw [e]
  refine le_ciInf fun i => ?_
  rw [max_eq_left (zero_le_one.trans (h1 i))]
  exact h i

variable [AdeleTopologyProperties k]

theorem norm_fourierCoeff_le_height_pow (hm : St_mat) (hcoM : EisensteinSums.FourierCoefficientSlowlyIncreasing) (hC : EisensteinSums.MirabolicCoefficientProperties) (hNk : St_hNk) (hht : St_ht) (r : ℕ) (c : k) (Ξ : G k m → ℂ) (p : ℕ) (hp : p ≤ m)
    (hMG : HasModerateGrowthOfOrder r Ξ) (hInv : IsInvariantRationalUnipotentFromRow m Ξ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ g, ‖co c p Ξ g‖ ≤ K * hN g ^ r := by
  obtain ⟨-, C₁, h1⟩ := (hcoM k m r c Ξ p hMG).1
  obtain ⟨C, h2⟩ := hNk k m
  refine ⟨|C₁| * |C| ^ r, by positivity, fun g => ?_⟩
  haveI : Nonempty {y : G k m // Uni y} := ⟨⟨1, ((hm (Ad k) m).z0 1).2.1.2 ((hm (Ad k) m).zs 0).1⟩⟩
  unfold hN
  refine inf_le _ (by positivity) r _ (fun y => ((hht k m).one _).1) _ fun y => ?_
  obtain ⟨γ, hγ, h3⟩ := h2 g y.1 y.2
  have hh0 : ∀ x : G k m, 0 ≤ hh x := fun x => zero_le_one.trans ((hht k m).one x).1
  rw [← (hC k m c Ξ m hMG.1 hInv p hp).2.1 γ g (fun a b _ hba => hγ a b hba), mul_assoc, ← mul_pow]
  refine (h1 _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (hh0 _) (h3.trans ?_) r) (pow_nonneg (hh0 _) _) (abs_nonneg _))
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (hh0 _)

def StageIntegrand (c : k) (A Ξ : G k m → ℂ) (p : ℕ) (g : G k m) : ℂ := A g * co (-c) p Ξ g

theorem measurable_Fq (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (A Ξ : G k m → ℂ) (hA : Measurable A) (h1 : Continuous Ξ) (h2 : IsInvariantRationalUnipotentFromRow m Ξ) (p : ℕ) (hp : p ≤ m) :
    Measurable (StageIntegrand c A Ξ p) := hA.mul (hC k m (-c) Ξ m h1 h2 p hp).1.measurable

theorem integrable_stageIntegrand (hm : St_mat) (hcoM : EisensteinSums.FourierCoefficientSlowlyIncreasing) (hC : EisensteinSums.MirabolicCoefficientProperties) (hNk : St_hNk) (hht : St_ht) (r : ℕ) (c : k) (A Ξ : G k m → ℂ) (hA : Measurable A)
    (hMG : HasModerateGrowthOfOrder r Ξ) (hInv : IsInvariantRationalUnipotentFromRow m Ξ) (hf : ∫⁻ h, ‖A h‖ₑ * ENNReal.ofReal (hN h ^ r) ∂qm k m 0 < ⊤) (p : ℕ) (hp : p ≤ m) :
    Integrable (StageIntegrand c A Ξ p) (qm k m 0) := by
  obtain ⟨K, hK, hb⟩ := norm_fourierCoeff_le_height_pow hm hcoM hC hNk hht r (-c) Ξ p hp hMG hInv
  refine ⟨(measurable_Fq hC c A Ξ hA hMG.1 hInv p hp).aestronglyMeasurable, ?_⟩
  have : ∫⁻ h, ‖StageIntegrand c A Ξ p h‖ₑ ∂qm k m 0 ≤ ENNReal.ofReal K * ∫⁻ h, ‖A h‖ₑ * ENNReal.ofReal (hN h ^ r) ∂qm k m 0 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun h => ?_
    show ‖A h * co (-c) p Ξ h‖ₑ ≤ _
    rw [enorm_mul, mul_left_comm, ← ENNReal.ofReal_mul hK]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb h)
  exact lt_of_le_of_lt this (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

end GeneralLinearForms.Proofs₂.WhittakerFourierIntegrand
