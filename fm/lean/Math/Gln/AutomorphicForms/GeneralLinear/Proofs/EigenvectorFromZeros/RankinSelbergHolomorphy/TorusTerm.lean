import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.TorusTerm
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RadiusFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃

variable {k : Type} [Field k] [NumberField k] {J n : ℕ}

theorem logNormDet_eq_zero_of_mem_maximalCompact₂ [IsTotallyReal k] (K : AdelicBasicFacts) (u : Pl k) (κ : GL (Fin n) (u.adicCompletion k)) (hκ : κ ∈ KO u n) :
    lnd (finitePlaceEmbedding u κ : G k n) = 0 := by
  have A := K.cmp k n
  refine ((K.kk k n).2.1 (finitePlaceEmbedding u κ) ⟨?_, fun v => ?_⟩).2.1
  · rw [(A.jF u κ).1]
    exact Units.ext (by show ((1 : Matrix (Fin n) (Fin n) (EE k)))ᵀ = 1; exact transpose_one)
  · by_cases h : v = u
    · subst h; rw [(A.jF v κ).2.1]; exact hκ
    · rw [(A.jF u κ).2.2 v h]; exact one_mem _

theorem sum_snoc (lam : Fin n → ℤ) : ∑ i, (Fin.snoc lam 0 : Fin (n + 1) → ℤ) i = ∑ i, lam i := by
  rw [Fin.sum_univ_castSucc]; simp

theorem twoRho_snoc_zero (lam : Fin n → ℤ) : twoRhoPairing (Fin.snoc lam 0 : Fin (n + 1) → ℤ) = twoRhoPairing lam + ∑ i, lam i := by
  unfold twoRhoPairing
  rw [Fin.sum_univ_castSucc, ← Finset.sum_add_distrib]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, Fin.val_castSucc]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

theorem snoc_nonneg {lam : Fin n → ℤ} (h : 0 ≤ lam) : 0 ≤ (Fin.snoc lam 0 : Fin (n + 1) → ℤ) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simpa using h j

theorem snoc_anti {lam : Fin n → ℤ} (h : Antitone (Fin.snoc lam 0 : Fin (n + 1) → ℤ)) : Antitone lam ∧ 0 ≤ lam := by
  constructor
  · intro a b hab
    have := h (Fin.castSucc_le_castSucc_iff.2 hab)
    simpa using this
  · intro a
    have := h (Fin.le_last a.castSucc)
    simpa using this

theorem zpow_sqrt_torus_identity (Q : ℝ) (hQ : 0 < Q) (R L : ℤ) (z : ℂ) :
    (Q : ℂ) ^ R * (((√Q : ℝ) : ℂ) ^ (R + L))⁻¹ * (((√Q : ℝ) : ℂ) ^ R)⁻¹ * (((Q ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z) ^ L = z ^ L := by
  rw [← Real.sqrt_eq_rpow]
  have hw : ((√Q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hQ).ne'
  have hQw : (Q : ℂ) = ((√Q : ℝ) : ℂ) * ((√Q : ℝ) : ℂ) := by exact_mod_cast (Real.mul_self_sqrt hQ.le).symm
  rw [hQw, mul_zpow, mul_zpow, zpow_add₀ hw]
  field_simp

theorem pw [IsTotallyReal k] [AdeleTopologyProperties k] (K : AdelicBasicFacts) (c : k) (F : G k (J + 1 + 1) → ℂ) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (hϖ : Unif u ϖ)
    (g' : G k (J + 1 + 1)) (x : Fin (J + 1) → u.adicCompletion k) (φ : G k (J + 1) → ℂ) (s : (Fin (J + 1 + 1) → ℤ) → ℂ) (M' : (Ad k)ˣ)
    (T : Finset (GL (Fin (J + 1)) (u.adicCompletion k))) (N : ℕ) (e : Fin N → G k (J + 1) → ℂ) (β : (Fin (J + 1) → ℤ) → Fin N → ℂ)
    (lam : Fin (J + 1) → ℤ) (s' : ℂ)
    (hinvK : ∀ h, ∀ κ ∈ KO u (J + 1), RestrictedWhittakerTranslate c F g' (h * finitePlaceEmbedding u κ) = RestrictedWhittakerTranslate c F g' h)
    (hform : ∀ h : G k (J + 1), gv u h ∈ KO u (J + 1) →
      RestrictedWhittakerTranslate c F (g' * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * h) =
      psi (algebraMap k _ c * ev u ((ϖ ^ lam (Fin.last J) : (u.adicCompletion k)ˣ).val * ((gv u h).val *ᵥ x) (Fin.last J))) *
        (s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) * ((√(q u) : ℂ) ^ twoRhoPairing (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ))⁻¹) * RestrictedWhittakerTranslate c F g' h)
    (hTK : ∀ κ ∈ T, κ ∈ KO u (J + 1))
    (hW : s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) ≠ 0 → ∀ y : G k (J + 1), K1 u M' (gv u y) →
      (∑ κ ∈ T, psi (algebraMap k _ c * ev u ((ϖ ^ lam (Fin.last J) : (u.adicCompletion k)ˣ).val * ((gv u y * κ⁻¹).val *ᵥ x) (Fin.last J))) *
        co (-c) 0 φ (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹))) * (√(q u) : ℂ) ^ twoRhoPairing lam = ∑ r, β lam r * co (-c) 0 (e r) y)
    (y : G k (J + 1)) (hy : K1 u M' (gv u y)) :
    ∑ κ ∈ T, RestrictedWhittakerTranslate c F (g' * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹)) *
        co (-c) 0 φ (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹)) * exp ((s' - 1 / 2) * lnd (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹))) =
      ∑ r, (s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) * ((√(q u) : ℂ) ^ twoRhoPairing (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ))⁻¹ * ((√(q u) : ℂ) ^ twoRhoPairing lam)⁻¹ *
        (((q u ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (q u : ℂ) ^ (-s')) ^ (∑ i, lam i) * β lam r) * (RestrictedWhittakerTranslate c F g' y * co (-c) 0 (e r) y * exp ((s' - 1 / 2) * lnd y)) := by
  have A := K.cmp k (J + 1)
  have hq := q_pos K u
  have hw : ((√(q u) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  have t1 : ∀ κ ∈ T, RestrictedWhittakerTranslate c F (g' * finitePlaceEmbedding u (RankinSelbergDefinitions.col (J + 1) x)) (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹)) *
        co (-c) 0 φ (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹)) * exp ((s' - 1 / 2) * lnd (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹))) =
      (s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) * ((√(q u) : ℂ) ^ twoRhoPairing (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ))⁻¹ * RestrictedWhittakerTranslate c F g' y *
        ((((q u ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (q u : ℂ) ^ (-s')) ^ (∑ i, lam i) * exp ((s' - 1 / 2) * lnd y))) *
      (psi (algebraMap k _ c * ev u ((ϖ ^ lam (Fin.last J) : (u.adicCompletion k)ˣ).val * ((gv u y * κ⁻¹).val *ᵥ x) (Fin.last J))) *
        co (-c) 0 φ (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹))) := by
    intro κ hκ
    have hk' : κ⁻¹ ∈ KO u (J + 1) := inv_mem (hTK κ hκ)
    have g1 : gv u (y * finitePlaceEmbedding u κ⁻¹) = gv u y * κ⁻¹ := by rw [map_mul, (A.jF u κ⁻¹).2.1]
    have l1 : lnd (finitePlaceEmbedding u (dg fun j => ϖ ^ lam j) * (y * finitePlaceEmbedding u κ⁻¹)) = -((∑ j, lam j : ℤ) : ℝ) * Real.log (q u) + lnd y := by
      rw [logDet_mul₄ K.ln, logDet_mul₄ K.ln, logDet_diagonal_uniformiser K u ϖ hϖ, logNormDet_eq_zero_of_mem_maximalCompact₂ K u _ hk', add_zero]
    rw [hform _ (by rw [g1]; exact mul_mem hy.1 hk'), g1, hinvK _ _ hk', l1, exp_mul_log_eq_zpow_mul_exp (q u) hq (1 / 2) rfl]
    ring
  rw [Finset.sum_congr rfl t1, ← Finset.mul_sum]
  by_cases h0 : s (Fin.snoc lam 0 : Fin (J + 1 + 1) → ℤ) = 0
  · simp [h0]
  · have := hW h0 y hy
    rw [(eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hw)).2 this, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

end GeneralLinearForms.Proofs₂.RadiusFactorisation
