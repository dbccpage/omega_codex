import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.HeckeOperators.ShintaniRecursion
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.HeckeOperators.BlockEstimates

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl)
open GeneralLinearForms.Arcs.RecursiveChain (mem_max int_det)
namespace Hk
variable {n r : ℕ} {v : Pl ℚ}

lemma mem_maximalCompact_iff_inv {x : AdicGeneralLinear v n} : x ∈ KO v n ↔ IsIntegralAt₂ x ∧ IsIntegralAt₂ x⁻¹ := by
  refine ⟨fun h => ⟨(mem_max.1 h).1, (mem_max.1 (inv_mem h : x⁻¹ ∈ KO v n)).1⟩, fun ⟨a, b⟩ => mem_max.2 ⟨a, (int_det a).antisymm ?_⟩⟩
  have u : ‖x.val.det‖ * ‖x⁻¹.val.det‖ = 1 := by rw [← norm_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, norm_one]
  exact u.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (int_det b))
lemma norm_ite (P : Prop) [Decidable P] : ‖(if P then 1 else 0 : v.adicCompletion ℚ)‖ ≤ 1 := by split_ifs <;> simp
lemma longWeyl_mem_maximalCompact₂ : (wl n : AdicGeneralLinear v n) ∈ KO v n := mem_maximalCompact_iff_inv.2 ⟨fun a b => norm_ite (a.rev = b), fun a b => norm_ite (a = b.rev)⟩

variable {p : Fin (r + 1)} {j : AdicGeneralLinear v r →* AdicGeneralLinear v (r + 1)} {W : AdicGeneralLinear v (r + 1) → ℂ} {a : Multiset ℂ}
lemma Block.mem (B : Block p j) {x} (h : x ∈ KO v r) : j x ∈ KO v (r + 1) := by
  have i : ∀ y, IsIntegralAt₂ y → IsIntegralAt₂ (j y) := fun y m => B.all y (fun _ _ z => ‖z‖ ≤ 1) (fun _ _ _ => norm_ite _) m
  refine mem_maximalCompact_iff_inv.2 ⟨i _ (mem_maximalCompact_iff_inv.1 h).1, ?_⟩
  rw [← map_inv]
  exact i _ (mem_maximalCompact_iff_inv.1 h).2
lemma Block.wh (B : Block p j) (w : IsLocalWhittakerFunction v W) : IsLocalWhittakerFunction v fun h => W (j h) := fun y g u => by
  show W (j (y * g)) = _ * W (j g)
  rw [map_mul, w _ _ (B.uni u), B.sup_eq]
lemma Block.fx (B : Block p j) (k : IsRightMaximalCompactInvariant W) : IsRightMaximalCompactInvariant fun h => W (j h) := fun x m g => by
  show W (j (g * x)) = W (j g)
  rw [map_mul]
  exact k _ (B.mem m) _
lemma cyc_mem : (cyc r : AdicGeneralLinear v (r + 1)) ∈ KO v (r + 1) := mul_mem longWeyl_mem_maximalCompact₂ (block_up.mem longWeyl_mem_maximalCompact₂)

lemma wt_first : (wt fun h => W (up r.le_succ h)) = first √(q v) (wt W) := funext fun l => by
  show W (up r.le_succ _) * Q v ^ _ = W _ * Q v ^ _ / Q v ^ _
  rw [tt_eq, tt_eq, block_up.block_diag_eq (t' := fun i => pr v ^ (Fin.snoc l 0 : Fin (r + 1) → ℤ) i) (by simp) (by simp), twoRho_snoc, zpow_add₀ Q_ne, ← mul_assoc,
    mul_div_cancel_right₀ _ (zpow_ne_zero _ Q_ne)]
lemma wt_second : (wt fun h => W (down r h)) = second √(q v) (wt W) := funext fun l => by
  show W (down r _) * Q v ^ _ = W _ * Q v ^ _ * Q v ^ _
  rw [tt_eq, tt_eq, block_down.block_diag_eq (t' := fun i => pr v ^ (Fin.cons 0 l : Fin (r + 1) → ℤ) i) (by simp) (by simp), twoRho_cons l, zpow_add₀ Q_ne, ← mul_assoc]

lemma schur (L : St_local) (ha : a.card = r + 1) (h1 : ∀ z ∈ a, ‖z‖ = 1) (s : IsSph v a W) : Schur a.toList (wt W) := by
  have P := shintaniFormula_holds ℚ v (r + 1) (pr v) (ch v) W a unif (localCharacter_eq_one_of_mem_integers L) (exists_localCharacter_div_ne_one L) ha (Multiset.prod_ne_zero fun z => by simpa using h1 0 z) (whittaker_unipotent_mul_eq_ch_mul s.1) s.2.1
    fun i hi g => s.2.2 g _ unif i hi
  rw [show (fun l => W (dg fun j => pr v ^ l j) * (√(q v) : ℂ) ^ twoRhoPairing l) = wt W from funext fun l => by rw [wt, tt_eq]; rfl] at P
  refine ⟨P.zero, fun i hi => funext fun l => ?_⟩
  rw [eOp, Multiset.coe_toList, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact P.rule l h i hi
  · rw [P.zero l h, mul_zero]

lemma actUp_apply (μ : AdicGeneralLinear v r →₀ ℂ) (g) (h : AdicGeneralLinear v r) : actUp μ W (g * up r.le_succ h) = act μ (fun x => W (g * up r.le_succ x)) h := by
  rw [actUp, act, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [act, map_mul, mul_assoc]
lemma actUp_up (μ : AdicGeneralLinear v r →₀ ℂ) : (fun h => actUp μ W (up r.le_succ h)) = act μ fun x => W (up r.le_succ x) := funext fun h => by
  simpa only [one_mul] using actUp_apply (W := W) μ 1 h

lemma coef (L : St_local) (K : GodementJacquetKernelStatement) (hr : 1 ≤ r) (c : ℕ → ℂ) (e : ℕ) {F : AdicGeneralLinear v r → ℂ} (h : (fun h => W (up r.le_succ h)) = F) (w : IsLocalWhittakerFunction v F) (k : IsRightMaximalCompactInvariant F) :
    eulerFactorCoeff v c e W = (√(q v) : ℂ) ^ e * chain c (r + 1) e (wt F) 0 := by
  have := congrFun (wt_part L K hr c w k (r + 1) e).2.2 0
  rw [wt_one, part, Pi.smul_apply, smul_eq_mul] at this
  subst h
  simp only [one_mul] at this
  rw [eulerFactorCoeff, this, ← mul_assoc]
  exact congrArg (· * _) (pow_half (one_pos.trans one_lt_q) e)

lemma eq_unit {F : AdicGeneralLinear v n → ℂ} {z : ℂ} (w : IsLocalWhittakerFunction v F) (k : IsRightMaximalCompactInvariant F) (h : wt F = Pi.single 0 z) (g) : F g = z * Steinberg.unit v (KO v n) g := by
  rw [Steinberg.unit]
  split_ifs with e
  · have := w _ (e.choose⁻¹ * g) e.choose_spec.1
    rw [mul_inv_cancel_left, ← one_mul (_⁻¹ * g), k _ e.choose_spec.2, ← wt_one (W := F), h, Pi.single_eq_same] at this
    rw [this, mul_comm]
  · obtain ⟨l, ⟨y, x, u, m, rfl⟩, -⟩ := everyPlace_iwa_holds ℚ v n (pr v) unif g
    have := congrFun h l
    rw [← tt_eq] at e ⊢
    rw [Pi.single_eq_of_ne, wt, mul_eq_zero, or_iff_left (zpow_ne_zero _ Q_ne)] at this
    · rw [k _ m, w _ _ u, this, mul_zero, mul_zero]
    · rintro rfl
      exact e ⟨y, u, by rwa [GeneralLinearForms.Arcs.PieriHermiteIntegrals.tt_zero, mul_one, inv_mul_cancel_left]⟩

lemma one_lt_sqrt : √(q v) > 1 := Real.lt_sqrt_of_sq_lt (by simpa using one_lt_q)
end Hk
open Hk

theorem s_unram (L : St_local) (K : GodementJacquetKernelStatement) (U : St_wUnram) : St_unram := fun r hr => by
  obtain ⟨C, hC⟩ := U r hr
  refine ⟨C, fun v a c ha h1 hc => ?_⟩
  obtain ⟨d, d0, d1, d2, d3⟩ := hC a.toList c (by rwa [Multiset.length_toList]) (by simpa using h1) hc
  refine ⟨d, d0, by rw [d1, Multiset.sum_toList], d2, fun W s j => ?_⟩
  rw [coef L K hr c j rfl (block_up.wh s.1) (block_up.fx s.2.1), wt_first, d3 _ one_lt_sqrt _ (schur L ha h1 s), wt_one]

theorem s_hecke (L : St_local) (K : GodementJacquetKernelStatement) (N : St_wNormal) (M : St_wMain) : St_hecke := fun r hr v a c ha h1 hc ne => by
  have ha' : a.toList.length = r + 1 := by rwa [Multiset.length_toList]
  have h1' : ∀ z ∈ a.toList, ‖z‖ = 1 := by simpa using h1
  obtain ⟨C, hC⟩ := M r hr _ (one_lt_sqrt (v := v)) a.toList (c · v) ha' h1' hc (by rwa [Multiset.coe_toList])
  obtain ⟨ν, hν, -⟩ := exists_actsOnWeightsBy_polynomial (n := r) (v := v) L (.inl rfl) (a.toList.map fun z => conj z / √(q v))
  obtain ⟨μ, hμ, iμ⟩ := exists_actsOnWeightsBy_polynomial (n := r) (v := v) L (.inr rfl) (a.toList.map fun z => z / √(q v))
  obtain ⟨D, hD, le⟩ := le_exp (r := r) (q v) (mass μ) (one_pos.trans one_lt_q).le C
  refine ⟨ν, D, ⟨hν.fx, fun W s h => ?_⟩, ?_⟩
  · have k : Hk.IsRightMaximalCompactInvariant W := s.2.1
    have w' := block_down.wh s.1
    have k' := block_down.fx k
    rw [actUp_apply, show (fun x => W (cyc r * up r.le_succ x)) = fun x => W (down r x) from funext fun x => by rw [← k _ cyc_mem (down r x), cyc, down_mul]]
    refine eq_unit (whittaker_act w') (hν.fx _ k') ?_ h
    rw [hν.wt _ w' k', wt_second, N r hr _ one_lt_sqrt _ ha' h1' _ (schur L ha h1 s), wt_one]
  · filter_upwards [hC, eventually_ge_atTop (r + r * (r + 1))] with j ⟨j', ⟨j1, j2⟩, P, hP, low⟩ hj
    obtain ⟨τ, hτ, iτ, mτ⟩ := exists_actsOnWeightsBy_mass_le (v := v) L hr j'
    have ex : Real.exp (-(D * j)) ≤ Real.exp (-(C * j)) := by gcongr
    refine ⟨conv τ μ, P, fun x m => ?_, mass_conv.trans ((mul_le_mul_of_nonneg_right mτ mass_nonneg).trans (le j j' (by omega) (by omega))),
      fun W s e => ?_, fun s hs => ex.trans (low _ ((near_one one_lt_q hs.1).trans ((sub_le_iff_le_add'.2 hs.2).trans ex)))⟩
    · obtain ⟨i1, i2, i3⟩ := iτ.conv (iμ rfl) x m
      rw [List.length_map, ha', ← Nat.cast_mul] at i3
      exact ⟨i1, by omega, by omega⟩
    · have w := block_up.wh s.1
      have k := block_up.fx s.2.1
      have T := hτ.conv hμ
      rw [coef L K hr _ e ((actUp_up _).trans (congrArg _ (actUp_up ν))) (whittaker_act (whittaker_act w)) (T.fx _ (hν.fx _ k)), T.wt _ (whittaker_act w) (hν.fx _ k), hν.wt _ w k,
        wt_first, hP _ (schur L ha h1 s), wt_one]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
