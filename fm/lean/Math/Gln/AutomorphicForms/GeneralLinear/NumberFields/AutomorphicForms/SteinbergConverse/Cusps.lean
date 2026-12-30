import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.CuspHeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl)

namespace Cusp
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {v : Pl k} {S : Finset (Pl k)} {a : Sys k} {V : G k (n + 2) → ℂ}

theorem vanish (hV : Series S a V) (hv : v ∉ S) {ϖ} (hϖ : Unif v ϖ) {g : G k (n + 2)} (hg : ‖lastRow₄ (gv v g)‖ ≤ 1) :
    V (g * finitePlaceEmbedding v (D (n + 1) ϖ) * finitePlaceEmbedding v (pm (Equiv.swap 0 1)) * finitePlaceEmbedding v (D (n + 1) ϖ)) = 0 := by
  have h1 : ‖ϖ.val‖ ≤ 1 := by rw [nrm_unif hϖ]; exact inv_le_one_of_one_le₀ (one_le_two.trans (q2 v))
  have hE : Bd 1 (D (n + 1) ϖ * pm (Equiv.swap 0 1) * D (n + 1) ϖ * blockScalarDiagonal (n + 2) ϖ⁻¹) := fun a b => by
    have := Bd.bounded_entries_of_mem_integral (permMatrix_mem_maximalCompact (v := v) (Equiv.swap (0 : Fin (n + 2)) 1)) a b
    simp only [Units.val_mul, D_val, blockScalarDiagonal, mul_diagonal, diagonal_mul, b.2, ite_true, Units.val_inv_eq_inv_val]
    split_ifs with ha hb hb
    · subst ha hb; simp [pm]
    · simpa using this
    · rwa [mul_one, mul_comm, inv_mul_cancel_left₀ ϖ.ne_zero]
    · rw [mul_inv_cancel_right₀ ϖ.ne_zero, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans this
  have := hV.v2 v hv (g * finitePlaceEmbedding v _) (by rw [localComponent_mul_localEmbedding]; exact hE.norm_lastRow_mul_le_one hg) ϖ hϖ (n + 2) le_rfl
  rw [hecke_scalar_apply _ _ (hV.v1.2.2.1 v hv), GeneralLinearForms.Proofs₂.HeckeRecurrence.esymm_big _ (by rw [(hV.unit.2 v hv).1]; omega),
    mul_zero, zero_mul, mul_assoc, ← map_mul, mul_assoc, ← partialScalar_mul₂, inv_mul_cancel, partialScalar_one₂, mul_one, map_mul, map_mul] at this
  simpa only [mul_assoc] using this

theorem norm_le_two_mul_exp_logDet (H : St_ht k) (hV : Series S a V) (hv : v ∉ S) {ϖ} (hϖ : Unif v ϖ) {c : ℂ} {x ρ : ℝ} (hc : 1 ≤ ‖c‖)
    (h3 : ∀ g, lnd g ≤ x → Ready v g → ‖V (g * finitePlaceEmbedding v (D (n + 1) ϖ)) - c * V g‖ ≤ Real.exp (lnd g))
    {g : G k (n + 2)} (hl : lnd g = -((n + 1 : ℕ) * ρ)) (hT : Thick g (Real.exp (-ρ))) (hr : ‖lastRow₄ (gv v g)‖ ≤ 1)
    (hρ : Real.log (q v) ≤ ρ) (hx : lnd g ≤ x) (γ : GL (Fin (n + 2)) k)
    (hγ : ∀ ξ, ξ ≠ 0 ∧ ht (ra ξ ᵥ* g.val) ≤ Real.exp (-ρ + 2 * ((n + 1 : ℕ) * dl (n + 1)) * ρ) →
      ∃ c : Fin (n + 2) → k, ξ = c ᵥ* γ.val ∧ ∀ j, j.val < 2 → c j = 0) : ‖V g‖ ≤ 2 * Real.exp (lnd g) := by
  have hn : 1 ≤ n + 1 := by omega
  obtain ⟨κ, hκ, hf⟩ := flag (gv v (rat γ * g))
  have key (ξ) (h0 : ξ ≠ 0) (h : ht (ra ξ ᵥ* g.val) ≤ Real.exp (-ρ + 2 * ((n + 1 : ℕ) * dl (n + 1)) * ρ)) (j : Fin (n + 2)) (hj : j.val < 2) :
      pv v ((ra ξ ᵥ* (g * finitePlaceEmbedding v κ).val) j) = 0 := by
    obtain ⟨c, rfl, hc⟩ := hγ ξ ⟨h0, h⟩
    rw [rationalVector_vecMul₂, vecMul_vecMul, ← Units.val_mul, ← mul_assoc, pv_vecMul₂, localComponent_mul_localEmbedding]
    simp only [vecMul, dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases e : j < i
    · rw [hf i j e, mul_zero]
    · simp [ra, hc i (by have := Fin.le_def.1 (not_lt.1 e); omega)]
  have b0 {x : AdicGeneralLinear v (n + 2)} (h : x ∈ KO v (n + 2)) : Bd (Real.exp 0) x⁻¹ := Real.exp_zero ▸ Bd.bounded_entries_of_mem_integral (inv_mem h)
  have bD := bd_D (n := n + 1) hϖ 1
  have lD := fun g => logNormDet_mul_diagonal (n := n + 1) hϖ g 1
  simp only [pow_one, Nat.cast_one, one_mul] at bD lD
  have hσ := permMatrix_mem_maximalCompact (v := v) (Equiv.swap (0 : Fin (n + 2)) 1)
  have L := lq0 v
  obtain ⟨d0, -, -, -⟩ := delta_pos_and_le_one_div_eight hn
  have N1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have Nd := mul_pos N1 d0
  have l1 := logNormDet_mul_maximalCompact g hκ
  have l2 : lnd (g * finitePlaceEmbedding v κ * finitePlaceEmbedding v (D (n + 1) ϖ) * finitePlaceEmbedding v (pm (Equiv.swap 0 1))) = -((n + 1 : ℕ) * (ρ + Real.log (q v))) := by
    rw [logNormDet_mul_maximalCompact _ hσ, lD, l1, hl]; ring
  have r1 : ‖lastRow₄ (gv v (g * finitePlaceEmbedding v κ))‖ ≤ 1 := by rw [localComponent_mul_localEmbedding]; exact (Bd.bounded_entries_of_mem_integral hκ).norm_lastRow_mul_le_one hr
  have e1 (t : ℝ) : (1 + dl (n + 1) / 4) * -((n + 1 : ℕ) * t) / (n + 1 : ℕ) = -t - dl (n + 1) * t / 4 := by field_simp; ring
  have e2 (t : ℝ) : (1 / (n + 1 : ℕ) - dl (n + 1)) * -((n + 1 : ℕ) * t) = -t + (n + 1 : ℕ) * dl (n + 1) * t := by field_simp; ring
  have T1 : Thick (g * finitePlaceEmbedding v κ) (Real.exp (-ρ)) := thick_j H hn (b0 hκ) hT (by simp)
  have R1 : Ready v (g * finitePlaceEmbedding v κ) := by
    refine ⟨r1, thick_j H hn (b0 hκ) hT ?_, fun ξ h => key ξ.1 ξ.2 ?_ 0 (by simp)⟩
    · rw [l1, hl, e1]; nlinarith
    · have := ht_le H hn g (b0 hκ) ξ.2
      rw [l1, hl, e2] at h
      rw [Real.exp_zero, one_mul] at this
      exact this.trans (h.trans (Real.exp_le_exp.2 (by nlinarith)))
  have R2 : Ready v (g * finitePlaceEmbedding v κ * finitePlaceEmbedding v (D (n + 1) ϖ) * finitePlaceEmbedding v (pm (Equiv.swap 0 1))) := by
    refine ⟨by rw [localComponent_mul_localEmbedding, localComponent_mul_localEmbedding]; exact (Bd.bounded_entries_of_mem_integral hσ).norm_lastRow_mul_le_one (bD.1.norm_lastRow_mul_le_one r1),
      thick_j H hn (b0 hσ) (thick_j H hn bD.2 T1 (b := -ρ - Real.log (q v)) (by simp)) ?_, fun ξ h => ?_⟩
    · rw [l2, e1]; nlinarith
    · have t1 := ht_le H hn g (b0 hκ) ξ.2
      have t2 := ht_le H hn (g * finitePlaceEmbedding v κ) bD.2 ξ.2
      have t3 := ht_le H hn (g * finitePlaceEmbedding v κ * finitePlaceEmbedding v (D (n + 1) ϖ)) (b0 hσ) ξ.2
      rw [Real.exp_zero, one_mul] at t1 t3
      rw [l2, e2] at h
      have t4 := t1.trans (t2.trans (mul_le_mul_of_nonneg_left (t3.trans h) (Real.exp_pos _).le))
      rw [← Real.exp_add] at t4
      have := key ξ.1 ξ.2 (t4.trans (Real.exp_le_exp.2 (by nlinarith))) 1 (by simp)
      rw [pv_vecMul₂] at this
      rw [pv_vecMul₂, localComponent_mul_localEmbedding, localComponent_mul_localEmbedding, Units.val_mul, Units.val_mul, ← vecMul_vecMul, ← vecMul_vecMul, D_val]
      generalize (pv v ∘ ra ξ.1) ᵥ* (gv v (g * finitePlaceEmbedding v κ)).val = u at this
      simp [vecMul, dotProduct, pm, one_apply, diagonal_apply, this]
  have a1 := h3 _ (l1.trans_le hx) R1
  have l3 : -((n + 1 : ℕ) * (ρ + Real.log (q v))) ≤ lnd g := by rw [hl]; nlinarith
  have a2 := h3 _ (l2.trans_le (l3.trans hx)) R2
  rw [vanish hV hv hϖ r1, hV.v1.2.2.1 v hv _ hσ, zero_sub, norm_neg, norm_mul, l2] at a2
  rw [l1, hV.v1.2.2.1 v hv _ hκ, norm_sub_rev] at a1
  have a3 := (norm_sub_norm_le _ _).trans a1
  rw [norm_mul] at a3
  have := Real.exp_le_exp.2 l3
  nlinarith [norm_nonneg (V g), norm_nonneg (V (g * finitePlaceEmbedding v κ * finitePlaceEmbedding v (D (n + 1) ϖ)))]
end Cusp
open Cusp

theorem s_cusp (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] (H : St_ht k) (R : St_ready k) : St_cusp k := by
  intro n S a V hV v hv ϖ hϖ
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hV.unit.1; omega⟩
  have hn := hV.unit.1
  obtain ⟨c, x, hc, h3⟩ := three R hV hv hϖ
  obtain ⟨c0, c0p, h0⟩ := hV.v3
  obtain ⟨C, Cp, hm⟩ := H.main _ hn
  refine ⟨max C c0⁻¹, ?_⟩
  filter_upwards [big v (-x), big v (Real.log (q v)), big' v C, big' v (2 / c0)] with r r1 r2 r3 r4
  obtain ⟨y, hy, hb⟩ := h0 v hv ϖ hϖ r
  obtain ⟨g, e⟩ : ∃ g, g = y * finitePlaceEmbedding v (blockScalarDiagonal (n + 1) (ϖ ^ r)) := ⟨_, rfl⟩
  obtain ⟨hl, hT, hr, hcol⟩ := gr H hn hϖ r hy e
  rw [← e] at hb
  rw [Real.rpow_def_of_pos (two_pos.trans_le (q2 v)), show Real.log (q v) * (r / 4 : ℝ) = r * Real.log (q v) / 4 by ring]
  have hb' := hb
  rw [sq_pow, Nat.cast_mul, mul_assoc] at hb'
  have L := lq0 v
  generalize r * Real.log (q v) = ρ at *
  have N1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hn
  rcases lin {ξ | ξ ≠ 0 ∧ ht (ra ξ ᵥ* g.val) ≤ Real.exp (-ρ + 2 * ((n + 1 : ℕ) * dl (n + 1)) * ρ)} with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
  swap
  · exfalso
    have := norm_le_two_mul_exp_logDet H hV hv hϖ hc h3 hl hT hr r2 (by rw [hl]; nlinarith) γ hγ
    have t := hb'.trans (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
    rw [hl, mul_left_comm, ← Real.exp_add] at t
    have t' := t.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (show _ ≤ -(ρ / 2) by nlinarith)) zero_le_two)
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_comm₀ c0p (Real.exp_pos _)] at t'
    exact r4.not_ge t'
  have b1 := (hm (rat γ * g) _ (col_ne 1)).2.2.2.2.2.1
  have row (i) : (rat γ * g).val i = ra (γ.val i) ᵥ* g.val := by
    ext1 j; rw [Units.val_mul, mul_apply]; rfl
  have b2 : ∏ i : Fin (n + 1), ht ((rat γ * g).val i.castSucc) ≤ Real.exp (-ρ + 2 * ((n + 1 : ℕ) * dl (n + 1)) * ρ) ^ (n + 1) := by
    simp only [row]
    refine (Finset.prod_le_prod₀ (fun i _ => ((H.prim _ g).1 _ (hγ i).1).2.1.le) fun i _ => (hγ i).2).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have b3 := b1.trans (mul_le_mul_of_nonneg_left b2 (by positivity))
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, logNormDet_mul_eq_add, (reduction_theory_aux_two k _).lnd.2.2, hl,
    show _ + _ = ρ / 4 by linear_combination 2 * ρ * (delta_pos_and_le_one_div_eight hn).2.1, ← inv_inv γ, lastColumn_rat] at b3
  have ne := col_ne γ⁻¹
  generalize (fun i => (γ⁻¹).val i (Fin.last (n + 1))) = ξ at b3 ne
  have hξ : ξ (Fin.last _) ≠ 0 := fun h => by
    have t := ((hcol ξ ne h).trans b3).trans_lt (mul_lt_mul_of_pos_right r3 (Real.exp_pos _))
    rw [← Real.exp_add, Real.exp_lt_exp] at t
    linarith
  obtain ⟨y0, u0, e0⟩ : ∃ y0 : GL (Fin (n + 2)) k, Uni y0 ∧ (fun i => y0.val i (Fin.last _)) = (ξ (Fin.last _))⁻¹ • ξ := by
    refine ⟨col (n + 1) fun i => (ξ (Fin.last _))⁻¹ * ξ i.castSucc, ((reductionTheory_matrix_holds k _).col _ _ 0).1.1, funext fun i => ?_⟩
    induction i using Fin.lastCases
    · rw [GeneralLinearForms.Proofs₂.HermiteNormalFormExistence.col_last_last]; simp [hξ]
    · rw [GeneralLinearForms.Proofs₂.HermiteNormalFormExistence.col_cl]; rfl
  have M := reductionTheory_matrix_holds k (n + 2)
  have M' := reductionTheory_matrix_holds (Ad k) (n + 2)
  have u1 : IsUnipotentFromRow 0 y0⁻¹ := (M.qs 0).2.2 _ ((M.z0 _).1.1 u0)
  refine ⟨rat y0⁻¹ * y, (M'.z0 _).1.2 ((M'.qs 0).2.1 _ _ (((M.map _ _).2.2.2 _).2.2.1 0 u1) ((M'.z0 _).1.1 hy)), ?_, ?_⟩
  · rw [mul_assoc (rat _), ← e, hV.v1.2.1 _ _ fun a b _ h => u1 a b (Nat.zero_le _) h, mul_assoc]
    calc (1 : ℝ) = c0⁻¹ * c0 := (inv_mul_cancel₀ c0p.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) hb c0p.le (Cp.le.trans (le_max_left _ _))
  · rw [mul_assoc, ← e, lastColumn_rat, e0, (hm g ξ ne).2.1 _ (inv_ne_zero hξ)]
    exact b3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end GeneralLinearForms.Steinberg
