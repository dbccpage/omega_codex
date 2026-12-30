import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Topology.Instances.AddCircle.Defs
set_option autoImplicit false
noncomputable section

namespace ArtinGaloisProofs.GrunwaldWangCharacter

theorem exists_hom_zmod {A : Type} [CommGroup A] {m : ℕ} (hm : 0 < m) (hexp : ∀ a : A, a ^ m = 1)
    (t : A) (ht : orderOf t = m) : ∃ ψ : A →* Multiplicative (ZMod m), ψ t = Multiplicative.ofAdd 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  set t' : Additive A := Additive.ofMul t with ht'
  have hto : addOrderOf t' = m := by rw [ht', addOrderOf_ofMul_eq_orderOf, ht]
  obtain ⟨c, hc⟩ := CharacterModule.dual_surjective_of_injective (R := ℤ) (ℤ ∙ t').subtype
    (Submodule.injective_subtype _) (CharacterModule.ofSpanSingleton t')
  have hct : c t' = ((((m : ℚ))⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
    have e := congrArg (fun f : CharacterModule (ℤ ∙ t') => f ⟨t', Submodule.mem_span_singleton_self t'⟩) hc
    change c t' = _ at e
    rw [e]
    erw [CharacterModule.ofSpanSingleton, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
      CharacterModule.intSpanEquivQuotAddOrderOf_apply_self, Submodule.liftQSpanSingleton_apply,
      AddMonoidHom.coe_toIntLinearMap, CharacterModule.int.divByNat, LinearMap.toSpanSingleton_apply_one]
    rw [hto, if_neg hm.ne']
  have hmc : m • c t' = 0 := by rw [← map_nsmul, ← hto, addOrderOf_nsmul_eq_zero, map_zero]
  let f : ZMod m →+ AddCircle (1 : ℚ) := ZMod.lift m ⟨zmultiplesHom _ (c t'), by simpa using hmc⟩
  have hfz : ∀ z : ℤ, f (z : ZMod m) = z • c t' := fun z => by
    simp [f, ZMod.lift_coe]
  have hord : addOrderOf (c t') = m := by
    rw [hct]
    have := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) hm
    simpa using this
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective k
    rw [hfz] at hk
    have hd : (addOrderOf (c t') : ℤ) ∣ z := addOrderOf_dvd_iff_zsmul_eq_zero.2 hk
    rw [hord] at hd
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z m).2 hd
  have hran : ∀ a : Additive A, c a ∈ f.range := by
    intro a
    have h0 : m • c a = 0 := by
      rw [← map_nsmul]
      have : m • a = 0 := by
        change Additive.ofMul ((Additive.toMul a) ^ m) = 0
        rw [hexp]; rfl
      rw [this, map_zero]
    obtain ⟨j, -, hj⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) hm).1 h0
    refine ⟨((j : ℤ) : ZMod m), ?_⟩
    rw [hfz, ← hj, hct, natCast_zsmul, ← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul]; field_simp
  let e := AddMonoidHom.ofInjective hfinj
  let ψ' : Additive A →+ ZMod m := e.symm.toAddMonoidHom.comp (c.codRestrict f.range hran)
  refine ⟨AddMonoidHom.toMultiplicativeRight ψ', ?_⟩
  show Multiplicative.ofAdd (ψ' t') = _
  congr 1
  show e.symm ⟨c t', hran t'⟩ = 1
  rw [AddEquiv.symm_apply_eq]
  apply Subtype.ext
  show c t' = f 1
  have := hfz 1
  simp only [Int.cast_one, one_smul] at this
  exact this.symm

end ArtinGaloisProofs.GrunwaldWangCharacter
