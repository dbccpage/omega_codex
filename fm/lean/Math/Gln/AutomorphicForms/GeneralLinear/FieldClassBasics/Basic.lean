import Gln.AutomorphicForms.GeneralLinear.Background.FieldClassVariants

open NumberField IsDedekindDomain RamanujanSelberg GeneralLinearForms.SatakeSystemBackground
namespace GeneralLinearForms.FieldClassBasics
variable {F : Type} [Field F] [NumberField F]

theorem exists_superset_levelPlaces (S : Finset (Pl F)) : ∃ S' ⊇ S, FieldClass.LevelPlaces S' := by
  classical
  have hN : (6 * discr F).natAbs * ∏ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.2 (mul_ne_zero (by norm_num) (discr_ne_zero F)))
    (Finset.prod_ne_zero_iff.2 fun v _ => Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
  set N := (6 * discr F).natAbs * ∏ v ∈ S, Ideal.absNorm v.asIdeal with e
  have fin : {v : Pl F | (N : 𝓞 F) ∈ v.asIdeal}.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {(N : 𝓞 F)}) ?_).subset fun v hv => Ideal.dvd_span_singleton.2 hv
    exact fun h => hN (by exact_mod_cast Ideal.span_singleton_eq_bot.1 h)
  refine ⟨fin.toFinset, fun v hv => fin.mem_toFinset.2 ?_, N, hN, ?_, fun v => fin.mem_toFinset⟩
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : Pl F => Ideal.absNorm v.asIdeal) hv
    show (N : 𝓞 F) ∈ v.asIdeal
    rw [e, hc, Nat.cast_mul, Nat.cast_mul]
    exact v.asIdeal.mul_mem_left _ (v.asIdeal.mul_mem_right _ (Ideal.absNorm_mem _))
  · rw [e, Nat.cast_mul]; exact (Int.dvd_natAbs.2 dvd_rfl).mul_right _
theorem fieldClass_liftsAndProducts_of_liftsAndProducts (h : LiftsAndProducts) : FieldClass.LiftsAndProducts := fun K _ _ => ⟨(h K).1, fun ⟨_, t, c⟩ S ⟨N, o⟩ => t.2.1 K c N S o⟩
theorem reach_tower_holds : FieldsBelow.IsSolubleClosedTransferClass FieldClass.Reach := ⟨fun k K _ _ _ _ _ _ s ⟨C, t, c⟩ => ⟨C, t, t.1 k K s c⟩, fun k _ _ ⟨_, t, c⟩ => t.2.1 k c, fun k K _ _ _ _ _ _ ⟨_, t, c⟩ => t.2.2 k K c⟩
theorem fieldClass_condition_of_fieldsBelow (e : FieldsBelow.LastEv) (w : FieldsBelow.LastWide) : FieldClass.ReachOfTransfers := fun h =>
  ⟨fun f _ _ _ => ⟨_, e h _ ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩ f, trivial⟩, fun d hd f _ _ _ c => ⟨_, w h d hd f, c⟩⟩
end GeneralLinearForms.FieldClassBasics
