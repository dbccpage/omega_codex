import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerFunctions.RootDecay

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealWhittakerFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}

def GG (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (L : X → ℂ) (q K : ℝ) (N0 m : ℕ) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ u ∈ 𝒱, ∀ B, 𝔑 (N0 + m) u B → ‖L u‖ * q * D ≤ 3 ^ m * (K * B)

theorem decayBound_succ (hR : SmoothVectorSpace R 𝒱 𝔑) {L : X → ℂ} {q K : ℝ} {N0 m : ℕ} {D a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a)
    (st : ∃ p p', ∀ u ∈ 𝒱, a * ‖L u‖ ≤ ‖L (vectorDerivative R p u)‖ + ‖L (vectorDerivative R p' u)‖) (h : GG 𝒱 𝔑 L q K N0 m D) :
    GG 𝒱 𝔑 L q K N0 (m + 1) (D * (1 + a)) := by
  obtain ⟨hD, h⟩ := h
  refine ⟨mul_nonneg hD (by linarith), fun u hu B hB => ?_⟩
  obtain ⟨p, p', hs⟩ := st
  have h0 := h u hu B (hR.nm (N0 + m) u B B hB le_rfl).1
  have h1 := h _ (hR.fl u hu p) B (hR.nd u hu (N0 + m) B p hB)
  have h2 := h _ (hR.fl u hu p') B (hR.nd u hu (N0 + m) B p' hB)
  have h3 := mul_le_mul_of_nonneg_right (hs u hu) (mul_nonneg hq hD)
  have e : ‖L u‖ * q * (D * (1 + a)) = ‖L u‖ * q * D + a * ‖L u‖ * (q * D) := by ring
  rw [e, pow_succ]
  linarith

theorem GG_mul_one_add_pow (hR : SmoothVectorSpace R 𝒱 𝔑) {L : X → ℂ} {q K : ℝ} {N0 m : ℕ} {D a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a)
    (st : ∃ p p', ∀ u ∈ 𝒱, a * ‖L u‖ ≤ ‖L (vectorDerivative R p u)‖ + ‖L (vectorDerivative R p' u)‖) (h : GG 𝒱 𝔑 L q K N0 m D) (N : ℕ) :
    GG 𝒱 𝔑 L q K N0 (m + N) (D * (1 + a) ^ N) := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    have := decayBound_succ hR hq ha st ih
    rwa [mul_assoc, ← pow_succ] at this

theorem GG_prod_one_add_pow (hR : SmoothVectorSpace R 𝒱 𝔑) {L : X → ℂ} {q K : ℝ} {N0 : ℕ} (hq : 0 ≤ q) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (S : Finset (Fin n))
    (st : ∀ i ∈ S, ∃ p p', ∀ u ∈ 𝒱, a i * ‖L u‖ ≤ ‖L (vectorDerivative R p u)‖ + ‖L (vectorDerivative R p' u)‖)
    (base : ∀ u ∈ 𝒱, ∀ B, 𝔑 N0 u B → ‖L u‖ * q ≤ K * B) (N : ℕ) :
    GG 𝒱 𝔑 L q K N0 (N * S.card) (∏ i ∈ S, (1 + a i) ^ N) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp, fun u hu B hB => by simpa using base u hu B hB⟩
  | insert i s hi ih =>
    have h := GG_mul_one_add_pow hR hq (ha i) (st i (Finset.mem_insert_self i s)) (ih fun j hj => st j (Finset.mem_insert_of_mem hj)) N
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.mul_succ, mul_comm ((1 + a i) ^ N)]
    exact h

theorem det_uni (y : GL (Fin n) 𝕜) (h : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun a b hab => by rw [h a b (le_of_lt hab)]; exact if_neg (ne_of_gt hab))]
  exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, if_pos rfl]

theorem norm_addChar₂ (x : 𝕜) : ‖ek x‖ = 1 := by
  unfold ek
  rw [Complex.norm_exp]
  simp

theorem Wv_mul_left_eq_ek_mul {ℓ : X →ₗ[ℂ] ℂ} (z : ℂ) (tr : ∀ v ∈ 𝒱, ∀ g, R g v ∈ 𝒱) (ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin n) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v)
    (v : X) (hv : v ∈ 𝒱) (y g : GL (Fin n) 𝕜) (hy : Uni y) : TwistedWhittakerCoefficient R ℓ z v (y * g) = ek (1 * sup 0 y) * TwistedWhittakerCoefficient R ℓ z v g := by
  unfold TwistedWhittakerCoefficient
  rw [map_mul, Units.val_mul, Matrix.det_mul, det_uni y hy, one_mul, one_mul]
  show ℓ (R y (R g v)) * _ = _
  rw [ty _ (tr v hv g) y hy, mul_assoc]

end GeneralLinearForms.Proofs₂.RealWhittakerFunctions
