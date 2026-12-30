import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Adjoint.MeasureAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

variable {k : Type} [Field k] [NumberField k] {n : ℕ} (v : Pl k)

structure AdjointnessHypotheses : Prop where
  ho : ReductionTheory.ReductionTheoryDef3
  hb : AdelicAnalysis.St_bas
  hc : AdelicAnalysis.St_cmp
  sm : ∃ t₁ : v.adicCompletion k, t₁ ≠ 0 ∧ ‖t₁‖ < 1

def IsSmoothInducedLocal (L : List ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := Ind (IwahoriForms.chU v L) F ∧ IsRightSmoothLocal v F

variable {v}

theorem IsSmoothInducedLocal.zero (L : List ℂ) : IsSmoothInducedLocal v L (0 : GL (Fin n) (v.adicCompletion k) → ℂ) := ⟨fun _ _ _ _ => by simp, IsRightSmoothLocal.zero⟩

theorem IsSmoothInducedLocal.add {L : List ℂ} {F F' : GL (Fin n) (v.adicCompletion k) → ℂ} (h : IsSmoothInducedLocal v L F) (h' : IsSmoothInducedLocal v L F') : IsSmoothInducedLocal v L (F + F') :=
  ⟨fun y t g hy => by simp only [Pi.add_apply, h.1 y t g hy, h'.1 y t g hy, mul_add], h.2.add h'.2⟩

theorem IsSmoothInducedLocal.smul {L : List ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (h : IsSmoothInducedLocal v L F) (c : ℂ) : IsSmoothInducedLocal v L (fun g => c * F g) :=
  ⟨fun y t g hy => by simp only [h.1 y t g hy]; ring, h.2.smul c⟩

theorem IsSmoothInducedLocal.tr (A : AdjointnessHypotheses v) {L : List ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (h : IsSmoothInducedLocal v L F) (x : GL (Fin n) (v.adicCompletion k)) :
    IsSmoothInducedLocal v L (fun g => F (g * x)) := by
  obtain ⟨t₁, t0, t1⟩ := A.sm
  exact ⟨fun y t g hy => by simp only [mul_assoc _ g x, h.1 y t (g * x) hy], h.2.tr A.hb A.hc t0 t1 x⟩

theorem IsSmoothInducedLocal.act (A : AdjointnessHypotheses v) {L : List ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (h : IsSmoothInducedLocal v L F) (μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ) :
    IsSmoothInducedLocal v L (act μ F) := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [act_zero]; exact IsSmoothInducedLocal.zero L
  | add a b ha hb => rw [act_add]; exact ha.add hb
  | single x c => rw [act_single]; exact (h.tr A x).smul c

variable [AdeleTopologyProperties k]

variable (v) in
def P (F E : GL (Fin n) (v.adicCompletion k) → ℂ) : ℂ := mK v fun κ => F κ * conj (E κ)

theorem pairing_add_left₂ (A : AdjointnessHypotheses v) {F F' E : GL (Fin n) (v.adicCompletion k) → ℂ} (h : IsRightSmoothLocal v F) (h' : IsRightSmoothLocal v F') (hE : IsRightSmoothLocal v E) : P v (F + F') E = P v F E + P v F' E := by
  unfold P
  rw [← compactMean_add A.ho A.hb A.hc (h.mul hE.conj) (h'.mul hE.conj)]
  congr 1; funext κ; simp [add_mul]

theorem pairing_add_right₂ (A : AdjointnessHypotheses v) {F E E' : GL (Fin n) (v.adicCompletion k) → ℂ} (h : IsRightSmoothLocal v F) (hE : IsRightSmoothLocal v E) (hE' : IsRightSmoothLocal v E') : P v F (E + E') = P v F E + P v F E' := by
  unfold P
  rw [← compactMean_add A.ho A.hb A.hc (h.mul hE.conj) (h.mul hE'.conj)]
  congr 1; funext κ; simp [mul_add]

theorem pairing_const_mul_left (c : ℂ) (F E : GL (Fin n) (v.adicCompletion k) → ℂ) : P v (fun g => c * F g) E = c * P v F E := by
  unfold P
  rw [← compactMean_const_mul]
  congr 1; funext κ; ring

theorem pairing_const_mul_right (c : ℂ) (F E : GL (Fin n) (v.adicCompletion k) → ℂ) : P v F (fun g => c * E g) = conj c * P v F E := by
  unfold P
  rw [← compactMean_const_mul]
  congr 1; funext κ; rw [map_mul]; ring

theorem pairing_zero_left₃ (E : GL (Fin n) (v.adicCompletion k) → ℂ) : P v 0 E = 0 := by
  have := pairing_const_mul_left (v := v) 0 0 E
  simp only [zero_mul] at this
  exact this

theorem pairing_zero_right₂ (F : GL (Fin n) (v.adicCompletion k) → ℂ) : P v F 0 = 0 := by
  have := pairing_const_mul_right (v := v) 0 F 0
  simp only [zero_mul, map_zero] at this
  exact this

theorem pk (hpk : PrincipalSeriesPairingInvariant) {L : List ℂ} (h0 : (0 : ℂ) ∉ L) {F E : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : IsSmoothInducedLocal v L F)
    (hE : IsSmoothInducedLocal v (L.map fun z => (conj z)⁻¹) E) (x : GL (Fin n) (v.adicCompletion k)) : P v (fun g => F (g * x)) (fun g => E (g * x)) = P v F E := by
  obtain ⟨t, ht, -, a, b⟩ := hF.2.common hE.2
  exact hpk k v n L t F E h0 ht ⟨hF.1, a⟩ ⟨hE.1, b⟩ x

theorem pk' (A : AdjointnessHypotheses v) (hpk : PrincipalSeriesPairingInvariant) {L : List ℂ} (h0 : (0 : ℂ) ∉ L) {F E : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : IsSmoothInducedLocal v L F)
    (hE : IsSmoothInducedLocal v (L.map fun z => (conj z)⁻¹) E) (x : GL (Fin n) (v.adicCompletion k)) : P v (fun g => F (g * x⁻¹)) E = P v F (fun g => E (g * x)) := by
  have := pk hpk h0 (hF.tr A x⁻¹) hE x
  simpa using this.symm

theorem adj (A : AdjointnessHypotheses v) (hpk : PrincipalSeriesPairingInvariant) {L : List ℂ} (h0 : (0 : ℂ) ∉ L) {F E : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : IsSmoothInducedLocal v L F)
    (hE : IsSmoothInducedLocal v (L.map fun z => (conj z)⁻¹) E) (μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ) : P v (act (ClassAdmissibility.ad μ) F) E = P v F (act μ E) := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [ad_zero, act_zero, act_zero, pairing_zero_left₃, pairing_zero_right₂]
  | add a b ha hb =>
    rw [ad_add, act_add, act_add, pairing_add_left₂ A (hF.act A _).2 (hF.act A _).2 hE.2, pairing_add_right₂ A hF.2 (hE.act A _).2 (hE.act A _).2, ha, hb]
  | single x c => rw [ad_single, act_single, act_single, pairing_const_mul_left, pairing_const_mul_right, pk' A hpk h0 hF hE x]

end GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint
