import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCoefficientIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem superdiagSum_zero_eq {R : Type} [CommRing R] {n p : ℕ} {y : GL (Fin n) R} (hy : IsUnipotentTrivialColumns₂ (p + 1) y) : sup 0 y = sup p y := by
  unfold sup
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : p ≤ a.val
  · simp [h1]
  · by_cases h2 : a.val + 1 = b.val
    · have hne : a ≠ b := fun e => by rw [e] at h2; omega
      rw [if_pos ⟨Nat.zero_le _, h2⟩, if_neg (fun h => h1 h.1), hy.2 a b (by omega) hne]
    · rw [if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.2)]

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem apply_rat_unipotent_mul_of_equivariant (hb : St_base) (c : k) (A : G k m → ℂ) (hA : IsUnipotentEquivariant₃ c A) (y : GL (Fin m) k) (hy : Uni y) (g : G k m) :
    A (rat y * g) = A g := by
  have hq : IsUnipotentFromRow 0 (rat y : G k m) := ((hb.mat k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 y |>.2.2.1 0 (((hb.mat k m).z0 y).1.1 hy)
  have hu : Uni (rat y : G k m) := ((hb.mat (Ad k) m).z0 _).1.2 hq
  have hs : sup 0 (rat y : G k m) = algebraMap k (Ad k) (sup 0 y) :=
    (((hb.mat k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 y).2.1 0
  rw [hA _ _ hu, hs, ← map_mul, (hb.psi k).2.2.2.1, one_mul]

theorem psi_zero (hb : St_base) : psi (0 : Ad k) = 1 := by
  have := (hb.psi k).2.2.2.1 0
  rwa [map_zero] at this

theorem psi_neg (hb : St_base) (y : Ad k) : psi (-y) = conj (psi y) := by
  have hψ := hb.psi k
  have h1 : psi (-y) * psi y = 1 := by rw [← hψ.1, neg_add_cancel, psi_zero hb]
  have h2 : psi y * conj (psi y) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ.2.1]; simp
  calc psi (-y) = psi (-y) * (psi y * conj (psi y)) := by rw [h2, mul_one]
    _ = conj (psi y) := by rw [← mul_assoc, h1, one_mul]

variable [AdeleTopologyProperties k]

theorem avg_smul {ι : Type} [Fintype ι] (C : ℂ) (F : (ι → Ad k) → ℂ) : avg (fun x => C * F x) = C * avg F := by
  unfold avg; exact integral_const_mul _ _

def CoefficientStageIntegrand (c : k) (A : G k m → ℂ) (φ : AdelicBoundedContinuous k m) (p : ℕ) (g : G k m) : ℂ := A g * co (-c) p ⇑φ g

theorem exists_boundedContinuous_coefficient (hb : St_base) (c : k) (φ : AdelicBoundedContinuous k m) (p : ℕ) : ∃ w : AdelicBoundedContinuous k m, co (-c) p ⇑φ = ⇑w := by
  obtain ⟨L, -, hL⟩ := (hb.co1 k m (-c)).clm p
  exact ⟨L φ, (hL φ).symm⟩

theorem fp_meas (hb : St_base) (c : k) (A : G k m → ℂ) (φ : AdelicBoundedContinuous k m) (hA : Measurable A) (p : ℕ) :
    Measurable (CoefficientStageIntegrand c A φ p) := by
  obtain ⟨w, hw⟩ := exists_boundedContinuous_coefficient hb c φ p
  have e : CoefficientStageIntegrand c A φ p = fun g => A g * w g := by funext g; simp only [CoefficientStageIntegrand, hw]
  rw [e]; exact hA.mul w.continuous.measurable

theorem fp_int (hb : St_base) (c : k) (A : G k m → ℂ) (φ : AdelicBoundedContinuous k m) (hI : Integrable A (qm k m 0)) (p : ℕ) :
    Integrable (CoefficientStageIntegrand c A φ p) (qm k m 0) := by
  obtain ⟨w, hw⟩ := exists_boundedContinuous_coefficient hb c φ p
  have e : CoefficientStageIntegrand c A φ p = fun g => A g * w g := by funext g; simp only [CoefficientStageIntegrand, hw]
  rw [e]
  exact hI.mul_bdd w.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun g => w.norm_coe_le_norm g)

theorem fp_q (hb : St_base) (c : k) (A : G k m → ℂ) (φ : AdelicBoundedContinuous k m) (hA : IsUnipotentEquivariant₃ c A) (hφ : IsInvariantRationalUnipotentFromRow m ⇑φ) (p : ℕ) :
    IsInvariantRationalUnipotentFromRow 0 (CoefficientStageIntegrand c A φ p) := by
  intro γ g hγ
  have hu : Uni γ := ((hb.mat k m).z0 γ).1.2 hγ
  unfold CoefficientStageIntegrand
  rw [apply_rat_unipotent_mul_of_equivariant hb c A hA γ hu, ((hb.co2 k m (-c) φ hφ) p).1 γ g (fun a b _ hba => hγ a b (Nat.zero_le _) hba)]

theorem fp_z (hb : St_base) (c : k) (A : G k m → ℂ) (φ : AdelicBoundedContinuous k m) (hA : IsUnipotentEquivariant₃ c A) (hφ : IsInvariantRationalUnipotentFromRow m ⇑φ) (p : ℕ) :
    IsInvariantUnipotentTrivialColumns (p + 1) (CoefficientStageIntegrand c A φ p) := by
  intro y g hy
  have hψ := hb.psi k
  unfold CoefficientStageIntegrand
  rw [hA y g hy.1, ((hb.co2 k m (-c) φ hφ) p).2.1 y g hy, superdiagSum_zero_eq hy]
  have e : psi (algebraMap k (Ad k) c * sup p y) * psi (algebraMap k (Ad k) (-c) * sup p y) = 1 := by
    rw [← hψ.1, map_neg, neg_mul, add_neg_cancel, psi_zero hb]
  calc _ = (psi (algebraMap k (Ad k) c * sup p y) * psi (algebraMap k (Ad k) (-c) * sup p y)) *
        (A g * co (-c) p ⇑φ g) := by ring
    _ = _ := by rw [e, one_mul]

theorem fp_avg (hb : St_base) (c : k) (A : G k m → ℂ) (φ : AdelicBoundedContinuous k m) (hA : IsUnipotentEquivariant₃ c A) {p : ℕ} (h0 : 0 < p) (hp : p < m)
    (g : G k m) : avg (fun x : Fin p → Ad k => CoefficientStageIntegrand c A φ p (col p x * g)) = CoefficientStageIntegrand c A φ (p - 1) g := by
  have hM := hb.mat (Ad k) m
  have e : ∀ x : Fin p → Ad k, CoefficientStageIntegrand c A φ p (col p x * g) =
      A g * (co (-c) p ⇑φ (col p x * g) * conj (psi (algebraMap k (Ad k) (-c) * lastEntry x))) := by
    intro x
    have hz := (hM.col p x x).1
    unfold CoefficientStageIntegrand
    rw [hA _ _ hz.1, (hM.col p x x).2.2 0, if_pos ⟨h0, hp⟩, map_neg, neg_mul, psi_neg hb, Complex.conj_conj]
    ring
  simp only [e]
  rw [avg_smul]
  unfold CoefficientStageIntegrand
  rw [(hb.co1 k m (-c)).step p ⇑φ h0 hp]
  rfl

theorem main : St_base → UnipotentCosetIntegralAveraging → WhittakerReplacementInIntegral := by
  intro hb hav k _ _ _ m c A φ hAm hA hφ hI
  have key : ∀ p, p < m → ∫ g, CoefficientStageIntegrand c A φ p g ∂qm k m 0 = ∫ g, CoefficientStageIntegrand c A φ 0 g ∂qm k m 0 := by
    intro p
    induction p with
    | zero => intro _; rfl
    | succ p ih =>
      intro hp
      rw [hav k m (p + 1) _ hp (fp_meas hb c A φ hAm _) (fp_q hb c A φ hA hφ _) (fp_z hb c A φ hA hφ _)
        (fp_int hb c A φ hI _)]
      simp only [fp_avg hb c A φ hA (Nat.succ_pos p) hp]
      exact ih (by omega)
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · have := (hb.co1 k m (-c)).top 0 ⇑φ (by omega)
    simp only [this]
  · have htop := (hb.co1 k m (-c)).top (m - 1) ⇑φ (by omega)
    have := key (m - 1) (by omega)
    simp only [CoefficientStageIntegrand, htop] at this
    exact this

end GeneralLinearForms.Proofs₂.WhittakerCoefficientIntegral
