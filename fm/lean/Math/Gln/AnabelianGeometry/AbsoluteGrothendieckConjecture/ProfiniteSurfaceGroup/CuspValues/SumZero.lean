import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CuspValues.CosetOrbits

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
open Classical AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CrossedProductTowers.CP MulAction
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {U : Subgroup F}
  [Finite (F ⧸ U)] {m : ℕ} {l : F → ZMod m}

theorem character_map_one (hl : CurveSurfaceGroup.IsLocallyConstantCharacter m U l) : l 1 = 0 := by
  have := hl.2 1 U.one_mem 1 U.one_mem
  simpa using this

theorem character_map_inv (hl : CurveSurfaceGroup.IsLocallyConstantCharacter m U l) {u : F} (hu : u ∈ U) : l u⁻¹ = -l u := by
  have := hl.2 u hu u⁻¹ (U.inv_mem hu)
  rw [mul_inv_cancel, character_map_one hl] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem character_map_conj (hl : CurveSurfaceGroup.IsLocallyConstantCharacter m U l) {u w : F} (hu : u ∈ U) (hw : w ∈ U) : l (u * w * u⁻¹) = l w := by
  rw [hl.2 _ (U.mul_mem hu hw) _ (U.inv_mem hu), hl.2 _ hu _ hw, character_map_inv hl hu]; abel

def characterMulHom (hl : CurveSurfaceGroup.IsLocallyConstantCharacter m U l) : U →* Multiplicative (ZMod m) where
  toFun u := Multiplicative.ofAdd (l u)
  map_one' := by simp [character_map_one hl]
  map_mul' u v := by simp only [Subgroup.coe_mul, hl.2 _ u.2 _ v.2, ofAdd_add]

theorem transfer_characterMulHom (hU : IsOpen (U : Set F)) (hl : CurveSurfaceGroup.IsLocallyConstantCharacter m U l) (g : F) :
    haveI : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    Multiplicative.toAdd (MonoidHom.transfer (characterMulHom hl) g) =
      ∑ q : zpowersCosetOrbits U g, l ((cosetOrbitRepresentativeInv q * g * (cosetOrbitRepresentativeInv q)⁻¹) ^ U.relIndex (Cyc (cosetOrbitRepresentativeInv q * g * (cosetOrbitRepresentativeInv q)⁻¹))) := by
  haveI : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, toAdd_prod]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : ((q.out.out : F) : F ⧸ U) = q.out := QuotientGroup.out_eq' _
  have hm := minimalPeriod_smul_coset_eq_relIndex_cyc U hU g q.out.out
  rw [e1] at hm
  simp only [characterMulHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, cosetOrbitRepresentativeInv, inv_inv]
  rw [hm, inv_mul_mul_pow_eq_inv_mul_pow_mul]

theorem sum_character_cuspOrbits_eq_zero {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hU : IsOpen (U : Set F)) (hr : rel α β x = 1)
    (hl : CurveSurfaceGroup.IsLocallyConstantCharacter m U l) : ∑ i : subgroupCusps U x, l (subgroupCuspGenerator U x i) = 0 := by
  haveI : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let T := MonoidHom.transfer (characterMulHom hl)
  have h1 := congrArg T hr
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, map_one] at h1
  rw [List.prod_ofFn, List.prod_ofFn] at h1
  have hc : ∀ i, (T ∘ fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹) i = 1 := fun i => by
    simp only [Function.comp, map_mul, map_inv]
    rw [mul_right_comm (T (α i)), mul_inv_cancel_right, mul_inv_cancel]
  simp only [hc, Finset.prod_const_one, one_mul] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_prod, toAdd_one] at h2
  rw [Fintype.sum_sigma, ← h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Function.comp_apply, transfer_characterMulHom hU hl (x c)]
  rfl

theorem relIndex_zpowers_conj {v : F} (hv : v ∈ U) (y : F) :
    U.relIndex (Subgroup.zpowers (v * y * v⁻¹)) = U.relIndex (Subgroup.zpowers y) := by
  rw [relIndex_zpow, relIndex_zpow, Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  rw [isPeriodicPt_smul_coset_iff_conj_pow_mem, isPeriodicPt_smul_coset_iff_conj_pow_mem]
  simp only [inv_one, one_mul, mul_one, conj_pow]
  constructor
  · intro h
    have := U.mul_mem (U.mul_mem (U.inv_mem hv) h) hv
    convert this using 1; group
  · intro h
    exact U.mul_mem (U.mul_mem hv h) (U.inv_mem hv)

end
end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CuspValues
