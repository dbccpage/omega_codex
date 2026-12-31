import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Formal
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
section
open NumberField IsDedekindDomain Filter
open scoped Classical Topology WithZeroTopology
noncomputable section
namespace AutomorphicTensorProduct.InducedTypeExistence
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction WithZero
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (class_eq_of_iso)
open LocalCoefficients (chr)
variable {x : Pt}
theorem v_one {a : x.K} {j : ℕ} (h : Valued.v (a - 1) < exp (-(j : ℤ))) : Valued.v a = 1 := by
  have h1 : Valued.v (a - 1) < 1 := h.trans_le (by
    rw [← exp_zero, exp_le_exp]; omega)
  have := Valuation.map_one_add_of_lt (Valued.v : Valuation x.K _) h1
  simpa using this
def HigherUnitGroup₂ (x : Pt) (j : ℕ) : Subgroup x.Kˣ where
  carrier := {b | Valued.v ((b : x.K) - 1) < exp (-(j : ℤ))}
  one_mem' := by simp
  mul_mem' {a b} h h' := by
    have e : ((a * b : x.Kˣ) : x.K) - 1 = a * ((b : x.K) - 1) + ((a : x.K) - 1) := by
      rw [Units.val_mul]; ring
    rw [Set.mem_ofPred_eq, e]
    refine Valuation.map_add_lt _ ?_ h
    rw [map_mul, v_one h, one_mul]; exact h'
  inv_mem' {a} h := by
    have e : ((a⁻¹ : x.Kˣ) : x.K) - 1 = -((a⁻¹ : x.Kˣ) * ((a : x.K) - 1)) := by
      rw [mul_sub, Units.inv_mul]; ring
    rw [Set.mem_ofPred_eq, e, Valuation.map_neg, map_mul]
    have : Valued.v ((a⁻¹ : x.Kˣ) : x.K) = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, v_one h, inv_one]
    rw [this, one_mul]; exact h
theorem isOpen_higherUnitGroup₂ (x : Pt) (j : ℕ) : IsOpen (HigherUnitGroup₂ x j : Set x.Kˣ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have : {b : x.K | Valued.v b < exp (-(j : ℤ))} ∈ 𝓝 0 :=
    ((WithZeroTopology.isOpen_Iio (a := (exp (-(j : ℤ)) : ℤᵐ⁰))).preimage (F.cont_val x.v)).mem_nhds
      (by simp [Set.mem_preimage, WithZero.exp_pos])
  exact (show Continuous fun b : x.Kˣ => (b : x.K) - 1 by
    fun_prop).continuousAt.preimage_mem_nhds (x := 1) (by simpa using this)
theorem ex_j {y : x.Kˣ} (hy : y ≠ 1) : ∃ j, y ∉ HigherUnitGroup₂ x j := by
  have h0 : Valued.v ((y : x.K) - 1) ≠ 0 := by
    rw [Valuation.ne_zero_iff, sub_ne_zero]
    exact fun e => hy (Units.ext e)
  refine ⟨(-log (Valued.v ((y : x.K) - 1))).toNat, fun h => ?_⟩
  have h' : Valued.v ((y : x.K) - 1) < _ := h
  rw [← exp_log h0] at h'
  rw [log_exp, exp_lt_exp] at h'
  omega
theorem ex_prim {n : ℕ} (h : 0 < n) : ∃ ζ : ℂˣ, IsPrimitiveRoot ζ n :=
  ⟨Units.mk0 _ ((Complex.isPrimitiveRoot_exp n h.ne').ne_zero h.ne'),
    IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp n h.ne')⟩
theorem divC (m : ℕ) (hm : m ≠ 0) : Function.Surjective fun a : ℂˣ => a ^ m := fun x => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (Nat.pos_of_ne_zero hm)
  exact ⟨Units.mk0 z (by rintro rfl; exact x.ne_zero (by rw [← hz, zero_pow hm])), Units.ext (by simpa using hz)⟩
theorem ex_sep_u {y : x.Kˣ} (hy : y ≠ 1) (ho : F.od y = 0) : ∃ ξ : Chr x, Continuous ξ ∧
    (∃ n, 0 < n ∧ ∀ a, ξ a ^ n = 1) ∧ ξ y ≠ 1 := by
  obtain ⟨j, hj⟩ := ex_j hy
  obtain ⟨π, hπ⟩ := F.ex_pi x.v
  obtain ⟨m, m0, hm⟩ := R.exists_pow_units_mem_of_isOpen (isOpen_higherUnitGroup₂ x j)
  let H : Subgroup x.Kˣ := HigherUnitGroup₂ x j ⊔ Subgroup.zpowers π
  have hpow : ∀ z : x.Kˣ, z ^ m ∈ H := fun z => by
    have a : z * π ^ (-F.od z) ∈ F.CompletionUnits x.v := F.mem_completionUnits_iff_ord.2 (by rw [F.completion_ord_mul, F.completion_ord_zpow, hπ]; ring)
    have e : z ^ m = (z * π ^ (-F.od z)) ^ m * (π ^ (F.od z)) ^ m := by rw [← mul_pow]; simp
    rw [e]
    exact H.mul_mem (Subgroup.mem_sup_left (hm _ a))
      (H.pow_mem (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _)) _)
  have hyH : y ∉ H := fun h => by
    obtain ⟨a, ha, b, hb, e⟩ := Subgroup.mem_sup.1 h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
    have ha' : F.od a = 0 := by
      have h1 := F.completion_valued_eq_exp_neg_ord₂ a
      rw [v_one (j := j) ha, ← exp_zero, WithZero.exp_inj] at h1
      omega
    have : F.od y = F.od a + n * F.od π := by rw [← e, F.completion_ord_mul, F.completion_ord_zpow]
    rw [ho, ha', hπ] at this
    obtain rfl : n = 0 := by omega
    exact hj (by simpa [← e] using ha)
  let q : x.Kˣ →* x.Kˣ ⧸ H := QuotientGroup.mk' H
  have hq : ∀ z, q z ^ m = 1 := fun z => by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 (hpow z)
  have f0 : 0 < orderOf (q y) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, hq y⟩)
  have f1 : orderOf (q y) ≠ 1 := fun e => hyH ((QuotientGroup.eq_one_iff _).1 (orderOf_eq_one_iff.1 e))
  obtain ⟨ζ, hζ⟩ := ex_prim f0
  obtain ⟨μ, hμ⟩ := B.extend_div divC (zpowersHom _ (q y)) (zpowersHom ℂˣ ζ) (fun n hn => by
    have hn' : q y ^ n.toAdd = 1 := by simpa [zpowersHom_apply] using hn
    have := orderOf_dvd_iff_zpow_eq_one.2 hn'
    show zpowersHom ℂˣ ζ n = 1
    rw [zpowersHom_apply]
    exact (hζ.zpow_eq_one_iff_dvd _).2 this)
  have hy1 : μ (q y) = ζ := by
    simpa [zpowersHom_apply] using hμ (Multiplicative.ofAdd 1)
  have hk : HigherUnitGroup₂ x j ≤ (μ.comp q).ker := fun a ha => by
    have : q a = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ha)
    simp [MonoidHom.mem_ker, this]
  refine ⟨μ.comp q, ?_, ⟨m, m0, fun a => ?_⟩, ?_⟩
  · have ho' : IsOpen ((μ.comp q).ker : Set x.Kˣ) := Subgroup.isOpen_mono hk (isOpen_higherUnitGroup₂ x j)
    refine continuous_of_continuousAt_one _ (tendsto_const_nhds.congr' ?_)
    filter_upwards [ho'.mem_nhds (one_mem _)] with b hb
    rw [map_one]; exact (MonoidHom.mem_ker.1 hb).symm
  · rw [MonoidHom.comp_apply, ← map_pow, hq, map_one]
  · rw [MonoidHom.comp_apply, hy1]
    exact fun e => f1 (by
      have := hζ.eq_orderOf
      rw [e, orderOf_one] at this
      exact this)
theorem ex_sep {y : x.Kˣ} (hy : y ≠ 1) : ∃ ξ : Chr x, Continuous ξ ∧
    (∃ n, 0 < n ∧ ∀ a, ξ a ^ n = 1) ∧ ξ y ≠ 1 := by
  by_cases ho : F.od y = 0
  · exact ex_sep_u hy ho
  obtain ⟨ζ, hζ⟩ := ex_prim (n := (F.od y).natAbs + 1) (by omega)
  obtain ⟨s, hs⟩ := ClassFieldsTheory.D.exists_normCharacter_eq_zpow x ζ
  refine ⟨E.om x s, E.continuous_normQuasicharacter s, ⟨(F.od y).natAbs + 1, by omega, fun a => ?_⟩, ?_⟩
  · rw [hs, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  · rw [hs]
    intro e
    have := Int.eq_zero_of_abs_lt_dvd ((hζ.zpow_eq_one_iff_dvd _).1 e) (by
      rw [Nat.cast_add, Nat.cast_one, Int.natCast_natAbs]; omega)
    exact ho this
theorem ex_nu (x : Pt) {n : ℕ} (h : 1 < n) : ∃ z, nu x z ≠ 1 ∧ nu x z ^ n = 1 ∧ ∀ a, F.od a = 0 → nu x z a = 1 := by
  obtain ⟨ζ, hζ⟩ := ex_prim (n := n) (by omega)
  obtain ⟨s, hs⟩ := ClassFieldsTheory.D.exists_normCharacter_eq_zpow x ζ
  obtain ⟨π, hπ⟩ := F.ex_pi x.v
  refine ⟨s, fun e => ?_, MonoidHom.ext fun a => ?_, fun a ha => ?_⟩
  · have := DFunLike.congr_fun e π
    rw [MonoidHom.one_apply, hs, hπ, zpow_one] at this
    exact hζ.ne_one h this
  · rw [MonoidHom.pow_apply, MonoidHom.one_apply, hs, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hζ.pow_eq_one, one_zpow]
  · rw [hs, ha, zpow_zero]
theorem pull_character {x y : Pt} (f : y.K →+* x.K) (θ : Chr x) :
    pull f (ch θ) = ch (θ.comp (Units.map f.toMonoidHom)) := by
  show pull f (cl (chr x θ)) = _
  rw [BaseChangeAndInduction.pull_cl f (chr x θ)]
  refine class_eq_of_iso (AutomorphicRepresentationsGL.ZelevinskyClassification.iso_of fun g => ?_)
  show ((θ (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f g)) : ℂˣ) : ℂ) • (1 : Module.End ℂ ℂ) =
    ((θ (Units.map f.toMonoidHom (Matrix.GeneralLinearGroup.det g)) : ℂˣ) : ℂ) • (1 : Module.End ℂ ℂ)
  congr 3
  exact Units.ext (RingHom.map_det f g.val).symm
theorem localComponentClass_hecke {K : Fld} [NumberField K] (χ : Hecke K) (v : Pl K) : localComponentClass χ.cusp v = ch (lch χ v) := by
  have i : AutomorphicRepresentationsGL.IsIsomorphicRep (χ.cusp.loc v) (LocalCoefficients.chr (ptV K v) (χ.loc v)) :=
    AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalCoefficients.locF_holds _ _ _ v).2.2.1 _ (χ.isLoc v))
  exact LocalHarmonicAnalysis.LinkedSegments.cl_eq_of_rIso (x := ptV K v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good _ v) i
end AutomorphicTensorProduct.InducedTypeExistence
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Topology WithZeroTopology
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction WithZero
open AutomorphicTensorProduct.InducedTypeExistence
variable {x : Pt}
theorem ex_lvl {y : x.Kˣ} {j : ℕ} (hj : y ∉ HigherUnitGroup₂ x j) (ho : F.od y = 0) : ∃ ξ : Chr x, Continuous ξ ∧
    (∃ n, 0 < n ∧ ∀ a, ξ a ^ n = 1) ∧ ξ y ≠ 1 ∧ ∀ a ∈ HigherUnitGroup₂ x j, ξ a = 1 := by
  obtain ⟨π, hπ⟩ := F.ex_pi x.v
  obtain ⟨m, m0, hm⟩ := R.exists_pow_units_mem_of_isOpen (isOpen_higherUnitGroup₂ x j)
  let H : Subgroup x.Kˣ := HigherUnitGroup₂ x j ⊔ Subgroup.zpowers π
  have hpow : ∀ z : x.Kˣ, z ^ m ∈ H := fun z => by
    have a : z * π ^ (-F.od z) ∈ F.CompletionUnits x.v := F.mem_completionUnits_iff_ord.2 (by rw [F.completion_ord_mul, F.completion_ord_zpow, hπ]; ring)
    have e : z ^ m = (z * π ^ (-F.od z)) ^ m * (π ^ (F.od z)) ^ m := by rw [← mul_pow]; simp
    rw [e]
    exact H.mul_mem (Subgroup.mem_sup_left (hm _ a))
      (H.pow_mem (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers _ _)) _)
  have hyH : y ∉ H := fun h => by
    obtain ⟨a, ha, b, hb, e⟩ := Subgroup.mem_sup.1 h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
    have ha' : F.od a = 0 := by
      have h1 := F.completion_valued_eq_exp_neg_ord₂ a
      rw [v_one (j := j) ha, ← exp_zero, WithZero.exp_inj] at h1
      omega
    have : F.od y = F.od a + n * F.od π := by rw [← e, F.completion_ord_mul, F.completion_ord_zpow]
    rw [ho, ha', hπ] at this
    obtain rfl : n = 0 := by omega
    exact hj (by simpa [← e] using ha)
  let q : x.Kˣ →* x.Kˣ ⧸ H := QuotientGroup.mk' H
  have hq : ∀ z, q z ^ m = 1 := fun z => by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 (hpow z)
  have f0 : 0 < orderOf (q y) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, hq y⟩)
  have f1 : orderOf (q y) ≠ 1 := fun e => hyH ((QuotientGroup.eq_one_iff _).1 (orderOf_eq_one_iff.1 e))
  obtain ⟨ζ, hζ⟩ := ex_prim f0
  obtain ⟨μ, hμ⟩ := B.extend_div divC (zpowersHom _ (q y)) (zpowersHom ℂˣ ζ) (fun n hn => by
    have hn' : q y ^ n.toAdd = 1 := by simpa [zpowersHom_apply] using hn
    have := orderOf_dvd_iff_zpow_eq_one.2 hn'
    show zpowersHom ℂˣ ζ n = 1
    rw [zpowersHom_apply]
    exact (hζ.zpow_eq_one_iff_dvd _).2 this)
  have hy1 : μ (q y) = ζ := by
    simpa [zpowersHom_apply] using hμ (Multiplicative.ofAdd 1)
  have hk : HigherUnitGroup₂ x j ≤ (μ.comp q).ker := fun a ha => by
    have : q a = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ha)
    simp [MonoidHom.mem_ker, this]
  refine ⟨μ.comp q, ?_, ⟨m, m0, fun a => ?_⟩, ?_, fun a ha => hk ha⟩
  · have ho' : IsOpen ((μ.comp q).ker : Set x.Kˣ) := Subgroup.isOpen_mono hk (isOpen_higherUnitGroup₂ x j)
    refine continuous_of_continuousAt_one _ (tendsto_const_nhds.congr' ?_)
    filter_upwards [ho'.mem_nhds (one_mem _)] with b hb
    rw [map_one]; exact (MonoidHom.mem_ker.1 hb).symm
  · rw [MonoidHom.comp_apply, ← map_pow, hq, map_one]
  · rw [MonoidHom.comp_apply, hy1]
    exact fun e => f1 (by
      have := hζ.eq_orderOf
      rw [e, orderOf_one] at this
      exact this)
theorem ex_even (x : Pt) (N : ℕ) : ∃ ξ : Chr x, Continuous ξ ∧ (∃ n, 0 < n ∧ ∀ a, ξ a ^ n = 1) ∧
    Even (cond x ξ) ∧ N ≤ cond x ξ := by
  obtain ⟨π, hπ⟩ := F.ex_pi x.v
  have hv : Valued.v ((π : x.K) ^ (2 * N + 1)) = exp (-((2 * N + 1 : ℕ) : ℤ)) := by
    rw [map_pow, F.completion_valued_eq_exp_neg_ord₂, hπ, ← WithZero.exp_nsmul]; simp
  have h1 : Valued.v ((π : x.K) ^ (2 * N + 1)) < 1 := by
    rw [hv, ← exp_zero, exp_lt_exp]; omega
  have hvy : Valued.v (1 + (π : x.K) ^ (2 * N + 1)) = 1 := Valuation.map_one_add_of_lt _ h1
  have hy0 : 1 + (π : x.K) ^ (2 * N + 1) ≠ 0 := fun e => by simp [e] at hvy
  let y : x.Kˣ := Units.mk0 _ hy0
  have e : (y : x.K) - 1 = (π : x.K) ^ (2 * N + 1) := by simp [y]
  have hvy' : Valued.v (y : x.K) = 1 := hvy
  have ho : F.od y = 0 := F.completion_ord_eq_iff.2 (by simpa using hvy')
  have hj : y ∉ HigherUnitGroup₂ x (2 * N + 1) := fun h => by
    have h' : Valued.v ((y : x.K) - 1) < exp (-((2 * N + 1 : ℕ) : ℤ)) := h
    rw [e, hv] at h'; exact lt_irrefl _ h'
  obtain ⟨ξ, c, f, hy, hU⟩ := ex_lvl hj ho
  have hle : cond x ξ ≤ 2 * N + 2 := ClassFieldsTheory.D.cond_le fun u hu => hU u (by
    show Valued.v ((u : x.K) - 1) < _
    exact hu.2.trans_lt (exp_lt_exp.2 (by push_cast; omega)))
  have hge : 2 * N + 2 ≤ cond x ξ := by
    by_contra hlt
    exact hy (ClassFieldsTheory.D.cond_spec c y ⟨hvy', by rw [e, hv]; exact exp_le_exp.2 (by push_cast; omega)⟩)
  have e2 : cond x ξ = 2 * N + 2 := le_antisymm hle hge
  exact ⟨ξ, c, f, by rw [e2]; exact ⟨N + 1, by ring⟩, by omega⟩
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
theorem exists_ramified_quadratic_character (x : Pt) : ∃ η : Chr x, Continuous η ∧ η ^ 2 = 1 ∧ ∃ u : x.Kˣ, WeilDeligneTheory.F.od u = 0 ∧ η u ≠ 1 := by
  have n1 : (-1 : x.Kˣ) ≠ 1 := fun e => by
    have e1 : (-1 : x.K) = 1 := congrArg Units.val e
    have e2 : (2 : x.K) = 0 := by linear_combination -e1
    exact two_ne_zero e2
  have o1 : WeilDeligneTheory.F.od (-1 : x.Kˣ) = 0 := WeilDeligneTheory.F.completion_ord_eq_iff.2 (by simp)
  obtain ⟨ξ, c, ⟨n, n0, hn⟩, h1⟩ := InducedTypeExistence.ex_sep_u n1 o1
  have s1 : ((ξ (-1 : x.Kˣ) : ℂˣ) : ℂ) = -1 := by
    have e : ((ξ (-1 : x.Kˣ) : ℂˣ) : ℂ) ^ 2 = 1 := by
      have : ξ (-1 : x.Kˣ) ^ 2 = 1 := by rw [← map_pow]; simp
      simpa using congrArg Units.val this
    have e' : (((ξ (-1 : x.Kˣ) : ℂˣ) : ℂ) - 1) * (((ξ (-1 : x.Kˣ) : ℂˣ) : ℂ) + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.1 e' with h | h
    · exact (h1 (Units.ext (by simpa using sub_eq_zero.1 h))).elim
    · exact eq_neg_of_add_eq_zero_left h
  let G := WeilDeligneTheory.F.CompletionUnits x.v
  let r : G →* ℂˣ := ξ.comp G.subtype
  have rv : ∀ (j : ℕ) (b : x.Kˣ) (hb : WeilDeligneTheory.F.od b = 0), (r ^ j) ⟨b, WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 hb⟩ = ξ b ^ j := fun j b hb => rfl
  have hr : r ^ n = 1 := MonoidHom.ext fun u => hn _
  have fo : 0 < orderOf r := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, hr⟩)
  have hp : r ^ orderOf r = 1 := pow_orderOf_eq_one r
  have hv : ∀ (b : x.Kˣ), WeilDeligneTheory.F.od b = 0 → ξ b ^ orderOf r = 1 := fun b hb => by
    rw [← rv _ b hb, hp]; rfl
  have ev : Even (orderOf r) := by
    have e := congrArg Units.val (hv _ o1)
    rw [Units.val_pow_eq_pow_val, s1, Units.val_one] at e
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 e
  obtain ⟨m, hm⟩ := ev
  have m0 : m ≠ 0 := by omega
  have ne : r ^ m ≠ 1 := pow_ne_one_of_lt_orderOf m0 (show m < orderOf r by omega)
  obtain ⟨⟨u₀, hu₀⟩, hu⟩ : ∃ u, (r ^ m) u ≠ 1 := by
    by_contra hc
    push Not at hc
    exact ne (MonoidHom.ext hc)
  have ou : WeilDeligneTheory.F.od u₀ = 0 := WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hu₀
  have sq : ∀ b : x.Kˣ, WeilDeligneTheory.F.od b = 0 → (ξ b ^ m) ^ 2 = 1 := fun b hb => by
    have := hv b hb
    rw [hm, pow_add] at this
    rw [sq]; exact this
  obtain ⟨π, hπ⟩ := WeilDeligneTheory.F.ex_pi x.v
  obtain ⟨s, hs⟩ := ClassFieldsTheory.D.exists_normCharacter_eq_zpow x ((ξ π ^ m)⁻¹)
  have ev1 : ∀ a : x.Kˣ, (ξ ^ m * E.om x s) a = ξ a ^ m * (ξ π ^ m)⁻¹ ^ WeilDeligneTheory.F.od a := fun a => by
    rw [MonoidHom.mul_apply, MonoidHom.pow_apply, hs]
  have epi : (ξ ^ m * E.om x s) π = 1 := by
    rw [ev1, hπ, zpow_one, mul_inv_cancel]
  refine ⟨ξ ^ m * E.om x s, ?_, ?_, u₀, ou, ?_⟩
  · exact (c.pow m).mul (E.continuous_normQuasicharacter s)
  · refine MonoidHom.ext fun a => ?_
    let b : x.Kˣ := a * π ^ (-WeilDeligneTheory.F.od a)
    have ob : WeilDeligneTheory.F.od b = 0 := by
      simp only [b]; rw [WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, hπ]; ring
    have e1 : a = b * π ^ (WeilDeligneTheory.F.od a) := by
      simp only [b]; rw [mul_assoc, ← zpow_add]; simp
    have e2 : (ξ ^ m * E.om x s) a = ξ b ^ m := by
      conv_lhs => rw [e1]
      rw [map_mul, map_zpow, epi, one_zpow, mul_one, ev1, ob, zpow_zero, mul_one]
    rw [MonoidHom.pow_apply, e2, sq b ob]; rfl
  · rw [ev1, ou, zpow_zero, mul_one]
    exact hu
end AutomorphicTensorProduct
end
end
