import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.LogarithmOperator.LowOrderTerms
namespace AbsoluteGrothendieck.ConfigurationProductFibres.LogarithmOperator
open MvPowerSeries
noncomputable section

variable (p : ℕ) [Fact p.Prime] {h : ℕ}

def lo_M (F : MvPowerSeries (Fin h) ℚ_[p]) : MvPowerSeries (Fin h) ℚ_[p] :=
  (p : ℚ_[p]) • formalLogarithm p F - formalLogarithm p (frob p F)

theorem hasSubst_one_add_X_pow_sub_one_padic : HasSubst (fun i : Fin h => (1 + X i : MvPowerSeries (Fin h) ℚ_[p]) ^ p - 1) :=
  hasSubst_of_constantCoeff_zero (fun i => by simp)

theorem lo_frob_eq (F : MvPowerSeries (Fin h) ℚ_[p]) :
    frob p F = substAlgHom (hasSubst_one_add_X_pow_sub_one_padic p) F := by
  rw [coe_substAlgHom]
  rfl

theorem lo_frob_mul (F G : MvPowerSeries (Fin h) ℚ_[p]) :
    frob p (F * G) = frob p F * frob p G := by
  simp only [lo_frob_eq, map_mul]

theorem lo_frob_one_add (U : MvPowerSeries (Fin h) ℚ_[p]) :
    frob p (1 + U) = 1 + frob p U := by
  simp only [lo_frob_eq, map_add, map_one]

theorem lo_frob_const (F : MvPowerSeries (Fin h) ℚ_[p]) :
    constantCoeff (frob p F) = constantCoeff F := by
  rw [frob, constantCoeff_subst (hasSubst_one_add_X_pow_sub_one_padic p), finsum_eq_single _ 0]
  · rw [← coeff_zero_eq_constantCoeff_apply, lo_coeff_prod p 0 0 le_rfl, if_pos rfl]
    simp
  · intro d hd
    rw [← coeff_zero_eq_constantCoeff_apply, lo_coeff_prod p d 0 (by simp), if_neg (fun e => hd e.symm),
      smul_zero]

theorem lo_M_mul (hM : LM_Cut p) (F G : MvPowerSeries (Fin h) ℚ_[p]) (hF : constantCoeff F = 1)
    (hG : constantCoeff G = 1) : lo_M p (F * G) = lo_M p F + lo_M p G := by
  have hF' : constantCoeff (frob p F) = 1 := by rw [lo_frob_const, hF]
  have hG' : constantCoeff (frob p G) = 1 := by rw [lo_frob_const, hG]
  simp only [lo_M, lo_frob_mul, hM h F G hF hG, hM h _ _ hF' hG', smul_add]
  abel

theorem lo_ord_add {n : ℕ∞} {F G : MvPowerSeries (Fin h) ℚ_[p]} (hF : n ≤ F.order) (hG : n ≤ G.order) :
    n ≤ (F + G).order :=
  le_trans (le_min hF hG) min_order_le_add

theorem lo_ord_sub {n : ℕ∞} {F G : MvPowerSeries (Fin h) ℚ_[p]} (hF : n ≤ F.order) (hG : n ≤ G.order) :
    n ≤ (F - G).order := by
  rw [sub_eq_add_neg]
  exact lo_ord_add p hF (by rwa [order_neg])

theorem lo_ord_smul {n : ℕ∞} (c : ℚ_[p]) {F : MvPowerSeries (Fin h) ℚ_[p]} (hF : n ≤ F.order) :
    n ≤ (c • F).order :=
  le_trans hF le_order_smul

theorem lo_ord_smul_iff {c : ℚ_[p]} (hc : c ≠ 0) (F : MvPowerSeries (Fin h) ℚ_[p]) :
    (c • F).order = F.order := by
  refine le_antisymm ?_ le_order_smul
  calc (c • F).order ≤ (c⁻¹ • c • F).order := le_order_smul
    _ = F.order := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem lo_M_lead (j : ℕ) (hj : 1 ≤ j) (U : MvPowerSeries (Fin h) ℚ_[p]) (hU : (j : ℕ∞) ≤ U.order) :
    ((j + 1 : ℕ) : ℕ∞) ≤ (lo_M p (1 + U) - ((p : ℚ_[p]) - (p : ℚ_[p]) ^ j) • U).order := by
  have h1 := succ_le_order_flog_one_add_sub p j hj U hU
  have h2 := lo_frob p j U hU
  have hV : (j : ℕ∞) ≤ (frob p U).order := by
    have : frob p U = (frob p U - (p : ℚ_[p]) ^ j • U) + (p : ℚ_[p]) ^ j • U := by abel
    rw [this]
    exact lo_ord_add p (le_trans (by exact_mod_cast Nat.le_succ j) h2) (lo_ord_smul p _ hU)
  have h3 := succ_le_order_flog_one_add_sub p j hj (frob p U) hV
  have e : lo_M p (1 + U) - ((p : ℚ_[p]) - (p : ℚ_[p]) ^ j) • U =
      (p : ℚ_[p]) • (formalLogarithm p (1 + U) - U) - (frob p U - (p : ℚ_[p]) ^ j • U) -
        (formalLogarithm p (1 + frob p U) - frob p U) := by
    simp only [lo_M, lo_frob_one_add, sub_smul, smul_sub]
    abel
  rw [e]
  exact lo_ord_sub p (lo_ord_sub p (lo_ord_smul p _ h1) h2) h3

abbrev lo_i : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom

theorem lo_ord_map (f : MvPowerSeries (Fin h) ℤ_[p]) : (f.map (lo_i p)).order = f.order := by
  refine le_antisymm (le_order fun d hd => ?_) (le_order_map _)
  have := coeff_of_lt_order hd
  rw [coeff_map] at this
  exact (PadicInt.coe_eq_zero).mp this

theorem lo_map_inj {f g : MvPowerSeries (Fin h) ℤ_[p]} (e : f.map (lo_i p) = g.map (lo_i p)) : f = g := by
  ext d
  have := congrArg (coeff d) e
  simp only [coeff_map] at this
  exact Subtype.ext this

end
end AbsoluteGrothendieck.ConfigurationProductFibres.LogarithmOperator
