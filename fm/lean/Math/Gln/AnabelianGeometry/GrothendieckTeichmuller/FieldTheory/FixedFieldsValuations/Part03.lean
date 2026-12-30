import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem isIntegral_of_root_of_monic_of_coeff {S : Subalgebra ℚ RatFuncClosure₂} (p : RatFuncClosure₂[X]) (hm : p.Monic)
    (hc : ∀ n, IsIntegral S (p.coeff n)) {w : RatFuncClosure₂} (hw : eval w p = 0) : IsIntegral S w := by
  have hl : p ∈ lifts (algebraMap (integralClosure S RatFuncClosure₂) RatFuncClosure₂) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hl hm
  have hw' : IsIntegral (integralClosure S RatFuncClosure₂) w := ⟨q, hqm, by rw [eval₂_eq_eval_map, hq, hw]⟩
  exact isIntegral_trans (A := integralClosure S RatFuncClosure₂) w hw'

theorem isIntegral_of_mem_subalgebra {S : Subalgebra ℚ RatFuncClosure₂} {x : RatFuncClosure₂} (hx : x ∈ S) : IsIntegral S x :=
  (isIntegral_algebraMap : IsIntegral S (algebraMap S RatFuncClosure₂ ⟨x, hx⟩))

theorem isIntegral_coe_algebraic (S : Subalgebra ℚ RatFuncClosure₂) (c : Qb) : IsIntegral S (c : RatFuncClosure₂) :=
  IsIntegral.tower_top (A := S) (mem_algebraicClosure_iff'.1 c.2)

theorem isIntegral_eval_of_coeff {S : Subalgebra ℚ RatFuncClosure₂} (p : RatFuncClosure₂[X]) (hc : ∀ n, IsIntegral S (p.coeff n))
    {x : RatFuncClosure₂} (hx : IsIntegral S x) : IsIntegral S (eval x p) := by
  rw [eval_eq_sum_range]
  refine (integralClosure S RatFuncClosure₂).sum_mem fun i _ => ?_
  exact (integralClosure S RatFuncClosure₂).mul_mem (hc i) ((integralClosure S RatFuncClosure₂).pow_mem hx i)

theorem isIntegral_of_isIntegral_adjoin {S : Subalgebra ℚ RatFuncClosure₂} {x w : RatFuncClosure₂} (hx : IsIntegral S x)
    (hw : IsIntegral (Algebra.adjoin ℚ {x}) w) : IsIntegral S w := by
  have hle : Algebra.adjoin ℚ {x} ≤ (integralClosure S RatFuncClosure₂).restrictScalars ℚ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
  obtain ⟨p, hpm, hp⟩ := hw
  refine isIntegral_of_root_of_monic_of_coeff (p.map (algebraMap (Algebra.adjoin ℚ {x}) RatFuncClosure₂)) (hpm.map _) ?_ ?_
  · intro n
    rw [coeff_map]
    exact hle (p.coeff n).2
  · rw [← eval₂_eq_eval_map]; exact hp

theorem fixedFieldValuationFact5_holds : FixedFieldValuationFact5 := by
  intro h u hdeg hu w
  set hO : RatFuncClosure₂[X] := h.map (algebraMap Qb RatFuncClosure₂) with hOdef
  have hev : eval u hO = tt := by rw [hOdef, ← eval₂_eq_eval_map, ← aeval_def, hu]
  have hcO : ∀ (S : Subalgebra ℚ RatFuncClosure₂) n, IsIntegral S (hO.coeff n) := fun S n => by
    rw [hOdef, coeff_map]; exact isIntegral_coe_algebraic S _
  have h1 : IsIntegral (Algebra.adjoin ℚ {tt}) u := by
    have hnd : hO.natDegree = h.natDegree := natDegree_map _
    have hlc : hO.leadingCoeff = algebraMap Qb RatFuncClosure₂ h.leadingCoeff := leadingCoeff_map _
    have hpos : 0 < hO.natDegree := hnd ▸ hdeg
    have hne : h.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hdeg)
    have hdg : degree (C tt) < degree hO :=
      lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.1 hpos)
    have hlq : (hO - C tt).leadingCoeff = hO.leadingCoeff := leadingCoeff_sub_of_degree_lt hdg
    refine isIntegral_of_root_of_monic_of_coeff (C (hO.leadingCoeff)⁻¹ * (hO - C tt)) ?_ ?_ ?_
    · apply monic_C_mul_of_mul_leadingCoeff_eq_one
      rw [hlq, hlc]; exact inv_mul_cancel₀ ((_root_.map_ne_zero _).2 hne)
    · intro n
      rw [coeff_C_mul, coeff_sub, coeff_C]
      refine IsIntegral.mul ?_ (IsIntegral.sub (hcO _ n) ?_)
      · rw [hlc, ← map_inv₀]; exact isIntegral_coe_algebraic _ (h.leadingCoeff⁻¹)
      · split_ifs
        · exact isIntegral_of_mem_subalgebra (Algebra.subset_adjoin rfl)
        · exact isIntegral_zero
    · simp [hev]
  have h2 : IsIntegral (Algebra.adjoin ℚ {u}) tt :=
    hev ▸ isIntegral_eval_of_coeff hO (hcO _) (isIntegral_of_mem_subalgebra (Algebra.subset_adjoin rfl))
  exact ⟨fun hw => isIntegral_of_isIntegral_adjoin h2 hw, fun hw => isIntegral_of_isIntegral_adjoin h1 hw⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
