import Gln.AutomorphicForms.GeneralLinear.Proofs.AdditiveExponents.MultisetIdentities

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TotalAdditiveExponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation GeneralLinearForms.AdditiveExponents
open GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum (eul_map prodE multiset_map_finset_sum₂₇)

theorem eul_add (a b : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (a + b) X = eulerFactorPolynomial a X * eulerFactorPolynomial b X := by simp [eulerFactorPolynomial]
theorem eul_nsmul (p : ℕ) (a : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (p • a) X = eulerFactorPolynomial a X ^ p := by
  induction p with
  | zero => simp [eulerFactorPolynomial]
  | succ p ih => rw [succ_nsmul, eul_add, ih, pow_succ]

variable {k : Type} [Field k] [NumberField k]

def gam (a b : Sys k) (p : ℕ) (e : Pl k → ℂ) : Sys k := fun u => ten (a u + Multiset.replicate p 1) (tw b e u)

theorem hp (S : Finset (Pl k)) {r : ℕ} (ai : Fin r → Sys k) (x : Fin r → ℝ) (a b : Sys k) (p : ℕ) (e : Pl k → ℂ)
    (hab : ∀ v ∉ S, ten (a v) (b v) = ∑ i, (ai i v).map fun z : ℂ => z * (q v ^ (-x i) : ℝ)) (H : Fin r → ℂ → ℂ) (Hd : ℂ → ℂ)
    (hH : ∀ i, IsEuler S (fun v => eulerFactorPolynomial ((ai i v).map (· * e v))) (H i)) (hHd : IsEuler S (fun v => eulerFactorPolynomial ((b v).map (· * e v))) Hd)
    (s : ℂ) (hs : ∀ i, 2 < (s + x i).re) (hs2 : 2 < s.re) :
    HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (gam a b p e v) (qs v.1 s))⁻¹) ((∏ i, H i (s + x i)) * Hd s ^ p) := by
  have h1 := prodE S ai x (fun v => ten (a v) (b v)) e (fun i v => eulerFactorPolynomial ((ai i v).map (· * e v))) H hab (fun i v _ X => eul_map _ _ _) hH s hs
  unfold GammaMultiplicativity.LR at h1
  convert h1.mul ((hHd s hs2).pow p) using 1
  funext u
  simp only [gam, tw]
  rw [tensor_add_left₂, tensor_replicate_one, tensor_map_mul_right, eul_add, eul_nsmul, eul_map, mul_inv, inv_pow]

theorem card_tensor (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by
  simp [ten, Multiset.card_bind]

theorem small (hq : ∀ v : Pl k, 2 ≤ q v) (S : Finset (Pl k)) (a b : Sys k) (p na nb : ℕ) (e : Pl k → ℂ) (he : ∀ v, ‖e v‖ ≤ 1)
    (ha : ∀ v ∉ S, (a v).card ≤ na ∧ ∀ z ∈ a v, ‖z‖ ^ 2 < q v) (hb : ∀ v ∉ S, (b v).card ≤ nb ∧ ∀ z ∈ b v, ‖z‖ ^ 2 < q v) :
    Small S ((na + p) * nb) (gam a b p e) := by
  intro v hv
  refine ⟨?_, fun z hz => ?_⟩
  · simp only [gam, tw]
    rw [card_tensor, Multiset.card_add, Multiset.card_replicate, Multiset.card_map]
    exact Nat.mul_le_mul (Nat.add_le_add_right (ha v hv).1 p) (hb v hv).1
  · simp only [gam, tw, ten, Multiset.mem_bind, Multiset.mem_map, Multiset.mem_add] at hz
    obtain ⟨x, hx, y, ⟨y0, hy0, rfl⟩, rfl⟩ := hz
    have q2 := hq v
    have h1 : ‖x‖ ^ 2 ≤ q v := by
      rcases hx with hx | hx
      · exact ((ha v hv).2 x hx).le
      · rw [Multiset.eq_of_mem_replicate hx]; simp; linarith
    have h2 : ‖y0 * e v‖ ^ 2 ≤ q v := by
      rw [norm_mul, mul_pow]
      have := (hb v hv).2 y0 hy0
      have e1 : ‖e v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (he v)
      nlinarith [sq_nonneg ‖y0‖]
    rw [norm_mul]
    refine (sq_le_sq₀ (by positivity) (by linarith)).1 ?_
    rw [mul_pow, sq (q v)]
    exact mul_le_mul h1 h2 (by positivity) (by linarith)

theorem map_inv_tensor (a b : Multiset ℂ) : (ten a b).map (·⁻¹) = ten (a.map (·⁻¹)) (b.map (·⁻¹)) := by
  simp [ten, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, mul_comm]

theorem gam_inv (a b : Sys k) (p : ℕ) (e : Pl k → ℂ) (u : Pl k) :
    (gam a b p e u).map (·⁻¹) = gam (fun v => (a v).map (·⁻¹)) (fun v => (b v).map (·⁻¹)) p (fun v => (e v)⁻¹) u := by
  simp only [gam, tw]
  rw [map_inv_tensor, Multiset.map_add, Multiset.map_replicate, inv_one]
  simp [Multiset.map_map, mul_comm]

theorem tensor_map_inv_eq_sum (hq : ∀ v : Pl k, 2 ≤ q v) (v : Pl k) {r : ℕ} (ai : Fin r → Sys k) (x : Fin r → ℝ) (a b : Multiset ℂ)
    (hab : ten a b = ∑ i, (ai i v).map fun z : ℂ => z * (q v ^ (-x i) : ℝ)) :
    ten (a.map (·⁻¹)) (b.map (·⁻¹)) = ∑ i, ((ai i v).map (·⁻¹)).map fun z : ℂ => z * (q v ^ (-(-x i)) : ℝ) := by
  rw [← map_inv_tensor, hab, multiset_map_finset_sum₂₇]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  have h0 : (0 : ℝ) ≤ q v := by linarith [hq v]
  simp only [Function.comp, mul_inv]
  rw [Real.rpow_neg h0 (-x i), ofReal_inv]

end GeneralLinearForms.Proofs₂.TotalAdditiveExponents
