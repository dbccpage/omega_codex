import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.TermwiseIntegration
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.BandIdentityComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem esymm_card (s : Multiset ℂ) : s.esymm (Multiset.card s) = s.prod := by
  rw [Multiset.esymm, Multiset.powersetCard_self]; simp

theorem enum (β : Multiset ℂ) (m : ℕ) (hn : β.Nodup) (hc : β.card = m) :
    ∃ γ0 : Fin m → ℂ, Function.Injective γ0 ∧ (Finset.univ : Finset (Fin m)).val.map γ0 = β := by
  have hs : β.toFinset.card = m := (Multiset.toFinset_card_of_nodup hn).trans hc
  let e := (β.toFinset.equivFinOfCardEq hs).symm
  refine ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h), ?_⟩
  have : (Finset.univ : Finset (Fin m)).val.map (fun i => (e i).1) =
      ((Finset.univ : Finset (Fin m)).val.map e).map Subtype.val := by rw [Multiset.map_map]; rfl
  rw [this, Multiset.map_univ_val_equiv, Finset.univ_eq_attach, Finset.attach_val, Multiset.attach_map_val,
    Multiset.toFinset_val, hn.dedup]

theorem fin1 (β : Multiset ℂ) (m : ℕ) (γ0 : Fin m → ℂ) (h : (Finset.univ : Finset (Fin m)).val.map γ0 = β) (c : ℂ) (n : ℕ) :
    hs (fun i => ((Finset.univ : Finset (Fin m)).val.map fun j => c * γ0 j).esymm i) m n = c ^ n * hs (fun i => β.esymm i) m n := by
  have : (Finset.univ : Finset (Fin m)).val.map (fun j => c * γ0 j) = β.map (c * ·) := by rw [← h, Multiset.map_map]; rfl
  simp only [this, esymm_scale]
  exact hs_scale _ _ _ _

theorem fin2 (β : Multiset ℂ) (m : ℕ) (γ0 : Fin m → ℂ) (h : (Finset.univ : Finset (Fin m)).val.map γ0 = β) (c : ℂ) (n : ℕ) :
    hs (fun i => ((Finset.univ : Finset (Fin m)).val.map fun j => (c * γ0 j)⁻¹).esymm i) m n =
      c⁻¹ ^ n * hs (fun i => (β.map (·⁻¹)).esymm i) m n := by
  have : (Finset.univ : Finset (Fin m)).val.map (fun j => (c * γ0 j)⁻¹) = (β.map (·⁻¹)).map (c⁻¹ * ·) := by
    rw [← h, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ => ?_
    simp [mul_comm]
  simp only [this, esymm_scale]
  exact hs_scale _ _ _ _

theorem fin3 (β : Multiset ℂ) (m : ℕ) (hc : β.card = m) (γ0 : Fin m → ℂ) (h : (Finset.univ : Finset (Fin m)).val.map γ0 = β) (c : ℂ) :
    ∏ j, c * γ0 j = c ^ m * β.prod := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← h]
  rfl

theorem cpow_neg_half_sub_eq_exp_mul_inv_sqrt (Q : ℝ) (hQ : 0 < Q) (y : ℂ) : (Q : ℂ) ^ (-(1 / 2 - y)) = exp (y * Real.log Q) * ((√Q : ℝ) : ℂ)⁻¹ := by
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [Complex.cpow_def_of_ne_zero hQc, ← Complex.ofReal_log hQ.le]
  have : ((√Q : ℝ) : ℂ) = exp ((Real.log Q : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [this, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; ring

theorem alg (α sq P : ℂ) (hα : α ≠ 0) (hs : sq ≠ 0) (hP : P ≠ 0) (m j : ℕ) (x : ℂ) :
    ((-α) ^ m)⁻¹ * sq ^ m * (α⁻¹ ^ j * (P⁻¹ * (sq ^ j * x))) = (-1) ^ m / ((α / sq) ^ m * P) * ((α / sq)⁻¹ ^ j * x) := by
  rw [neg_pow, inv_pow, inv_pow, div_pow, div_pow]
  obtain h | h := neg_one_pow_eq_or ℂ m <;> rw [h] <;> field_simp

end GeneralLinearForms.Proofs₂.BandIdentityComparison
