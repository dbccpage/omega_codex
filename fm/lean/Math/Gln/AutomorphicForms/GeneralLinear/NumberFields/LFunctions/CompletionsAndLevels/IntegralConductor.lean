import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Steps

open NumberField Filter RamanujanSelberg MeasureTheory
open QuaternionForms QuaternionForms.Local.Fields
open scoped Classical

namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.EpsilonFactors₂

theorem integral (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] (R : Family) (i : IsRec R) : IntegralConductor K R := fun Y γ h => by
  obtain ⟨M, -⟩ := model t (potential t)
  obtain ⟨ev, -, pr⟩ := ((all_number_fields_of_transfers t).2.product K).2.2 Y γ h
  have eq := (all_number_fields_of_transfers t).2.exponent R K i Y γ h
  have a0 : ∀ v, cond Y v = (cond Y v).toNat := fun v => by
    obtain ⟨p, t, ht⟩ := ((liftingCondition M).named K).1 v
    exact (Int.toNat_of_nonneg (eq p t v ht).1).symm
  have fin := eventually_cofinite.1 (ev.mono fun v x => (by rw [x.1]; rfl : (cond Y v).toNat = 0))
  refine ⟨.ofSupportFinite _ fin, a0, fun p t v ht => ?_, fun μ N ε x => ?_⟩
  · have e : artin (inert t) (R t γ) (lr γ v) = (cond Y v).toNat := by rw [← (eq p t v ht).2]; exact_mod_cast a0 v
    have c := i.char K p t Y γ h
    have s : 0 ≤ swanIntegral (inert t) (R t γ) := integral_nonneg (s_codim p _ _ _ ⟨isOpen_inertia.inter ((((((liftingCondition M).rules K).2.2.2 p).1.isOpen t).1).preimage (.prodMk_left 1)), inf_le_left⟩
      (c.comp (((MonoidHom.inl _ _).comp (inert t).subtype).codRestrict _ fun τ => τ.2.2) ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))).1
    refine ⟨e, ?_⟩
    rw [artin, show R t γ 1 = Y.rank from c.map_one, Complex.natCast_re] at e
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.cast_le (α := ℝ).1 (by push_cast; linarith) : Y.rank ≤ (cond Y v).toNat + (lr γ v).card)
    have := congrArg (Nat.cast (R := ℝ)) hk
    push_cast at this
    exact ⟨k, by linarith, hk⟩
  · obtain ⟨-, -, e, -⟩ := pr μ N ε x
    rw [e, finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset) _ fun v hv => 
      fin.mem_toFinset.2 fun z => hv (by rw [a0 v, z]; simp)]
    push_cast
    rw [Finsupp.prod, Nat.cast_natAbs, Int.cast_abs]
    exact congrArg _ (Finset.prod_congr rfl fun v _ => by rw [a0 v, zpow_natCast]; rfl)

end GeneralLinearForms.MainTheorems₃.MaassForms₂
