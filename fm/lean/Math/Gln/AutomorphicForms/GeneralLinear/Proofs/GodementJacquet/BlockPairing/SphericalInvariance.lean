import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.HeckeRelation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem rp1 (Q : ℝ) (hQ : 0 < Q) (y : ℝ) (l p : ℕ) :
    ((Q ^ (-(y + l / 2) * p) : ℝ) : ℂ) = ((Q ^ (-y) : ℝ) : ℂ) ^ p * (((√Q : ℝ) : ℂ) ^ (l * p))⁻¹ := by
  have h1 : Q ^ (-(y + l / 2) * p) = (Q ^ (-y)) ^ p * ((√Q) ^ (l * p))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hQ.le, ← Real.rpow_mul_natCast hQ.le, ← Real.rpow_neg hQ.le,
      ← Real.rpow_add hQ]
    congr 1; push_cast; ring
  rw [h1]; push_cast; ring

theorem ex1 (Q : ℝ) (hQ : 0 < Q) (i p : ℕ) :
    exp ((i : ℂ) / 2 * ((p * Real.log Q : ℝ) : ℂ)) = ((√Q : ℝ) : ℂ) ^ (i * p) := by
  have h : ((√Q : ℝ) : ℂ) = exp ((Real.log Q / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ]; congr 2; ring
  rw [h, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem coef (Q : ℝ) (hQ : 0 < Q) (y : ℝ) (i l p1 p2 : ℕ) (h1 : p1 ≤ i) (h2 : p2 ≤ l) :
    (Q : ℂ) ^ (p1 * (l - p2)) * (((Q ^ (-(y + l / 2) * p1) : ℝ) : ℂ) * ((√Q : ℝ) : ℂ) ^ (p1 * (i - p1)) *
      (exp ((i : ℂ) / 2 * ((p2 * Real.log Q : ℝ) : ℂ)) * ((√Q : ℝ) : ℂ) ^ (p2 * (l - p2)))) =
    ((Q ^ (-y) : ℝ) : ℂ) ^ p1 * ((√Q : ℝ) : ℂ) ^ ((p1 + p2) * (i + l - (p1 + p2))) := by
  rw [rp1 Q hQ, ex1 Q hQ]
  set s : ℂ := ((√Q : ℝ) : ℂ)
  have hs : s ≠ 0 := by
    simp only [s, ne_eq, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 hQ).ne'
  have hQs : (Q : ℂ) = s ^ 2 := by
    simp only [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt hQ.le]
  have hE : s ^ (2 * (p1 * (l - p2)) + p1 * (i - p1) + i * p2 + p2 * (l - p2)) =
      s ^ (l * p1) * s ^ ((p1 + p2) * (i + l - (p1 + p2))) := by
    rw [← pow_add, expo p1 p2 i l h1 h2]
  rw [hQs]
  calc (s ^ 2) ^ (p1 * (l - p2)) * (((Q ^ (-y) : ℝ) : ℂ) ^ p1 * (s ^ (l * p1))⁻¹ * s ^ (p1 * (i - p1)) *
        (s ^ (i * p2) * s ^ (p2 * (l - p2))))
      = ((Q ^ (-y) : ℝ) : ℂ) ^ p1 * s ^ (2 * (p1 * (l - p2)) + p1 * (i - p1) + i * p2 + p2 * (l - p2)) *
          (s ^ (l * p1))⁻¹ := by
        rw [pow_add, pow_add, pow_add, pow_mul]; ring
    _ = _ := by
        rw [hE]; field_simp

theorem unif_ex {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}

theorem dnK (hB : AllBlockMatrixIdentities) (hL : IdeleLogNormProperties k) (hC : AdelicGLComponentProperties k l) (hb : AdeleComponentProperties k) {w y : ℝ} {e : G k i → ℂ}
    {Θ : G k (i + l) → ℂ} {v : Pl k} (hΘK : ∀ κ ∈ KO v (i + l), ∀ g, Θ (g * finitePlaceEmbedding v κ) = Θ g)
    (κ : GL (Fin l) (v.adicCompletion k)) (hκ : κ ∈ KO v l) (g : G k l) :
    dn w y e Θ (g * finitePlaceEmbedding v κ) = dn w y e Θ g := by
  unfold dn dnI
  have h1 : ∀ a : G k i, Θ (bl a (g * finitePlaceEmbedding v κ)) = Θ (bl a g) := by
    intro a
    have : bl a (g * finitePlaceEmbedding v κ) = bl a g * finitePlaceEmbedding v (bl 1 κ) := by
      rw [finitePlaceEmbedding_blockDiag hB, map_one, ← ((hB (Ad k) i l).mul).2, mul_one]
    rw [this, hΘK _ (blockDiag_mem_maximalCompact₂ hB v (one_mem _) hκ)]
  simp_rw [h1, lnd_mul_eq_add hL, logNormDet_eq_zero_of_mem_maximalCompact hC hL hb κ hκ, add_zero]

end
end GeneralLinearForms.GodementJacquet.PairingSatakeParameters
