import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.LogarithmOperator.Uniqueness
namespace AbsoluteGrothendieck.ConfigurationProductFibres.LogarithmOperator
open MvPowerSeries
noncomputable section

variable (p : ℕ) [Fact p.Prime] {h : ℕ}

theorem lo_p_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

theorem lo_M_one (hM : LM_Cut p) : lo_M p (1 : MvPowerSeries (Fin h) ℚ_[p]) = 0 := by
  have := lo_M_mul p hM (1 : MvPowerSeries (Fin h) ℚ_[p]) 1 (by simp) (by simp)
  rw [mul_one] at this
  exact left_eq_add.mp this

theorem isUnit_one_sub_prime_pow_succ (n : ℕ) : IsUnit (1 - (p : ℤ_[p]) ^ (n + 1)) := by
  apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
  rw [mem_nonunits_iff, isUnit_pow_iff (Nat.succ_ne_zero n), PadicInt.isUnit_iff, PadicInt.norm_p]
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  intro e
  rw [inv_eq_one] at e
  linarith

def lo_c (n : ℕ) : ℤ_[p] := ((isUnit_one_sub_prime_pow_succ p n).unit⁻¹ : ℤ_[p]ˣ)

theorem lo_c_spec (n : ℕ) : (1 - (p : ℚ_[p]) ^ (n + 1)) * lo_i p (lo_c p n) = 1 := by
  have := congrArg (lo_i p) (isUnit_one_sub_prime_pow_succ p n).mul_val_inv
  simp only [map_mul, map_sub, map_one, map_pow, map_natCast] at this
  exact this

open Classical in
def lo_L (hM : LM_Cut p) (hI : FormalLogarithmIntegrality p) (f : MvPowerSeries (Fin h) ℤ_[p]) : MvPowerSeries (Fin h) ℤ_[p] :=
  if hf : constantCoeff f = 1 then Classical.choose (hI hM h f hf) else 0

theorem lo_L_spec (hM : LM_Cut p) (hI : FormalLogarithmIntegrality p) (f : MvPowerSeries (Fin h) ℤ_[p])
    (hf : constantCoeff f = 1) :
    (p : ℚ_[p]) • (lo_L p hM hI f).map (lo_i p) = lo_M p (f.map (lo_i p)) := by
  rw [lo_L, dif_pos hf]
  exact Classical.choose_spec (hI hM h f hf)

theorem lo_ord_r (hM : LM_Cut p) (hI : FormalLogarithmIntegrality p) (μ f : MvPowerSeries (Fin h) ℤ_[p])
    (hf : constantCoeff f = 1) : (μ - lo_L p hM hI f).order =
      ((p : ℚ_[p]) • μ.map (lo_i p) - lo_M p (f.map (lo_i p))).order := by
  rw [← lo_L_spec p hM hI f hf, ← smul_sub, ← map_sub, lo_ord_smul_iff p (lo_p_ne p), lo_ord_map]

def lo_seq (hM : LM_Cut p) (hI : FormalLogarithmIntegrality p) (μ : MvPowerSeries (Fin h) ℤ_[p]) :
    ℕ → MvPowerSeries (Fin h) ℤ_[p]
  | 0 => 1
  | n + 1 => lo_seq hM hI μ n * (1 + C (lo_c p n) * (μ - lo_L p hM hI (lo_seq hM hI μ n)))

theorem lo_seq_inv (hM : LM_Cut p) (hI : FormalLogarithmIntegrality p) (μ : MvPowerSeries (Fin h) ℤ_[p])
    (hμ : 2 ≤ μ.order) (n : ℕ) :
    constantCoeff (lo_seq p hM hI μ n) = 1 ∧
      ((n + 2 : ℕ) : ℕ∞) ≤ (μ - lo_L p hM hI (lo_seq p hM hI μ n)).order := by
  induction n with
  | zero =>
    have h1 : constantCoeff (lo_seq p hM hI μ 0) = 1 := by simp [lo_seq]
    refine ⟨h1, ?_⟩
    rw [lo_ord_r p hM hI _ _ h1]
    simp only [lo_seq, map_one, lo_M_one p hM, sub_zero, lo_ord_smul_iff p (lo_p_ne p), lo_ord_map]
    exact hμ
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    set f := lo_seq p hM hI μ n with hfdef
    set r := μ - lo_L p hM hI f with hrdef
    have hs : lo_seq p hM hI μ (n + 1) = f * (1 + C (lo_c p n) * r) := rfl
    have hr0 : constantCoeff r = 0 :=
      one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by exact_mod_cast (by omega : 1 ≤ n + 2)) hB)
    have hA' : constantCoeff (lo_seq p hM hI μ (n + 1)) = 1 := by
      rw [hs, map_mul, map_add, map_mul, hr0, hA]
      simp
    refine ⟨hA', ?_⟩
    rw [lo_ord_r p hM hI _ _ hA', hs, map_mul, map_add, map_one, map_mul, map_C]
    set F := f.map (lo_i p)
    set R := r.map (lo_i p)
    set V := C (lo_i p (lo_c p n)) * R with hVdef
    have hRo : ((n + 2 : ℕ) : ℕ∞) ≤ R.order := by rw [lo_ord_map]; exact hB
    have hVo : ((n + 2 : ℕ) : ℕ∞) ≤ V.order := le_trans (le_trans hRo le_add_self) le_order_mul
    have hV0 : constantCoeff V = 0 :=
      one_le_order_iff_constCoeff_eq_zero.mp (le_trans (by exact_mod_cast (by omega : 1 ≤ n + 2)) hVo)
    have hF : constantCoeff F = 1 := by rw [constantCoeff_map, hA, map_one]
    have hTF : (p : ℚ_[p]) • μ.map (lo_i p) - lo_M p F = (p : ℚ_[p]) • R := by
      rw [← lo_L_spec p hM hI f hA, ← smul_sub, ← map_sub]
    have hPV : ((p : ℚ_[p]) - (p : ℚ_[p]) ^ (n + 2)) • V = (p : ℚ_[p]) • R := by
      rw [hVdef, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← map_mul]
      congr 2
      linear_combination (p : ℚ_[p]) * lo_c_spec p n
    rw [lo_M_mul p hM _ _ hF (by rw [map_add, hV0, map_one, add_zero])]
    have e : (p : ℚ_[p]) • μ.map (lo_i p) - (lo_M p F + lo_M p (1 + V)) =
        -(lo_M p (1 + V) - ((p : ℚ_[p]) - (p : ℚ_[p]) ^ (n + 2)) • V) := by
      rw [hPV, ← hTF]
      abel
    rw [e, order_neg]
    exact lo_M_lead p (n + 2) (by omega) V hVo

end
end AbsoluteGrothendieck.ConfigurationProductFibres.LogarithmOperator
