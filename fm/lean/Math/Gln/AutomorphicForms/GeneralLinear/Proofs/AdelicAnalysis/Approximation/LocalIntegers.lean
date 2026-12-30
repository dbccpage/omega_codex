import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicStrongApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {k : Type} [Field k] [NumberField k]

theorem val_coe (v : Pl k) (y : k) : Valued.v (algebraMap k (v.adicCompletion k) y) = v.valuation k y :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v y

theorem val_int (v : Pl k) (r : 𝓞 k) :
    Valued.v (algebraMap k (v.adicCompletion k) (r : k)) = v.intValuation r := by
  rw [val_coe]; exact HeightOneSpectrum.valuation_of_algebraMap v r

theorem norm_le_one_iff_valued_le_one₅ (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) (x : v.adicCompletion k) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := by
  rw [(hb.nrm v x).1, HeightOneSpectrum.mem_adicCompletionIntegers]

theorem val_nat_le (v : Pl k) (N : ℕ) : Valued.v ((N : v.adicCompletion k)) ≤ 1 := by
  have h : ((N : v.adicCompletion k)) = algebraMap k _ (((N : 𝓞 k)) : k) := by simp
  rw [h, val_int]; exact v.intValuation_le_one _

theorem approxE (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) (x : v.adicCompletion k) (hx : Valued.v x ≤ 1)
    (c : v.adicCompletion k) (hc0 : c ≠ 0) (hc : Valued.v c ≤ 1) (e : ℕ) :
    ∃ r : 𝓞 k, Valued.v (x - algebraMap k _ (r : k)) ≤ max (Valued.v c) (WithZero.exp (-(e : ℤ))) := by
  have hδ : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  obtain ⟨y, hy⟩ := (HeightOneSpectrum.denseRange_algebraMap k v).exists_mem_open Metric.isOpen_ball
    ⟨x, Metric.mem_ball_self hδ⟩
  have hy' : Valued.v (algebraMap k (v.adicCompletion k) y - x) ≤ Valued.v c := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact ((hb.nrm v _).2.2 c).1.mp hy.le
  have hy1 : v.valuation k y ≤ 1 := by
    rw [← val_coe]
    calc Valued.v (algebraMap k (v.adicCompletion k) y)
        = Valued.v ((algebraMap k (v.adicCompletion k) y - x) + x) := by rw [sub_add_cancel]
      _ ≤ max (Valued.v (algebraMap k (v.adicCompletion k) y - x)) (Valued.v x) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (hy'.trans hc) hx
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v y hy1
  obtain ⟨f, i, hi, hfi⟩ := (v.isMaximal).exists_inv d.2
  set u : 𝓞 k := f * ∑ j ∈ Finset.range e, i ^ j with hu
  have hgs := geom_sum_mul i e
  have hud : u * (d : 𝓞 k) = 1 - i ^ e := by
    rw [hu]; linear_combination (∑ j ∈ Finset.range e, i ^ j) * hfi - hgs
  refine ⟨n * u, ?_⟩
  have hyr : y - ((n * u : 𝓞 k) : k) = y * ((i ^ e : 𝓞 k) : k) := by
    have h1 : ((u : 𝓞 k) : k) * ((d : 𝓞 k) : k) = 1 - ((i : 𝓞 k) : k) ^ e := by exact_mod_cast hud
    have h2 : y * ((d : 𝓞 k) : k) = ((n : 𝓞 k) : k) := hnd
    push_cast; linear_combination ((u : 𝓞 k) : k) * h2 - y * h1
  have hie : v.intValuation (i ^ e) ≤ WithZero.exp (-(e : ℤ)) :=
    (v.intValuation_le_pow_iff_mem _ _).mpr (Ideal.pow_mem_pow hi e)
  have hv2 : Valued.v (algebraMap k (v.adicCompletion k) y - algebraMap k (v.adicCompletion k) ((n * u : 𝓞 k) : k))
      ≤ WithZero.exp (-(e : ℤ)) := by
    rw [← map_sub, val_coe, hyr, map_mul, ← val_coe, ← val_coe, val_int]
    rw [val_coe] at *
    exact (mul_le_of_le_one_left' hy1).trans hie
  calc Valued.v (x - algebraMap k (v.adicCompletion k) ((n * u : 𝓞 k) : k))
      = Valued.v (-(algebraMap k (v.adicCompletion k) y - x) + (algebraMap k (v.adicCompletion k) y -
          algebraMap k (v.adicCompletion k) ((n * u : 𝓞 k) : k))) := by congr 1; ring
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ ≤ _ := max_le_max (by rw [Valuation.map_neg]; exact hy') hv2

theorem exists_exp (γ : WithZero (Multiplicative ℤ)) (h : γ ≠ 0) : ∃ e : ℕ, WithZero.exp (-(e : ℤ)) ≤ γ := by
  refine ⟨(-(WithZero.log γ)).toNat, ?_⟩
  conv_rhs => rw [← WithZero.exp_log h]
  rw [WithZero.exp_le_exp]
  have := Int.self_le_toNat (-(WithZero.log γ)); omega

end GeneralLinearForms.Proofs₂.AdelicStrongApproximation
