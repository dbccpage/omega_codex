import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
open PadicInt
theorem rootsOfUnity_holds : CompatibleRootsOfUnityExist₃ := by
  intro p _ κ _ _ _
  have pp : p.Prime := Fact.out
  refine ⟨?_, fun ζ h => ?_⟩
  · have : ∀ m (x : κ), ∃ y, IsPrimitiveRoot x (p ^ m) → IsPrimitiveRoot y (p ^ (m + 1)) ∧ y ^ p = x := fun m x => by
      obtain ⟨w, o⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ (p ^ (m + 1))
      refine (em (IsPrimitiveRoot x (p ^ m))).elim (fun a => ?_) fun a => ⟨0, (a · |>.elim)⟩
      obtain rfl | m0 := eq_or_ne m 0
      · exact ⟨w, fun _ => ⟨o, by simpa [show x = 1 by simpa using a.1] using o.1⟩⟩
      obtain ⟨i, -, c, e⟩ := (o.pow (NeZero.pos _) (pow_succ' p m)).isPrimitiveRoot_iff.1 a
      exact ⟨w ^ i, fun _ => ⟨o.pow_of_coprime i (((Nat.coprime_pow_right_iff m0.bot_lt ..).1 c).pow_right _), by rw [← e, pow_right_comm]⟩⟩
    choose f g using this
    have : ∀ m, IsPrimitiveRoot (Nat.rec 1 f m : κ) (p ^ m) := Nat.rec (by simp) fun m o => (g m _ o).1
    exact ⟨Nat.rec 1 f, fun m => ⟨this m, (g m _ (this m)).2⟩⟩
  have e : ∀ m i, ζ m ^ (i % p ^ m) = ζ m ^ i := fun m i => (pow_eq_pow_mod i (h m).1.1).symm
  refine ⟨fun m => by rw [map_one, ZMod.val_one_eq_one_mod, e, pow_one], fun m a b => by rw [map_add, map_mul, ZMod.val_add, ZMod.val_mul, e, e, pow_add, pow_mul]; simp,
    fun ξ a b => existsUnique_of_exists_of_unique ?_ fun t u a b => ext_of_toZModPow.1 fun m =>
      ZMod.val_injective _ ((h m).1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((a m).symm.trans (b m))), fun t => ⟨fun a => by_contra fun n => ?_, fun a m => ⟨?_, ?_⟩⟩,
    fun k _ _ σ m => cyclotomicCharacter.spec p σ.toRingEquiv _ (h m).1.1⟩
  · have : ∀ m, ξ m ^ p ^ m = 1 := Nat.rec (by simpa using a) fun m o => by rw [pow_succ', pow_mul, b, o]
    choose i _ c using fun m => (h m).1.eq_pow_of_pow_eq_one (this m)
    have d : ∀ m, (p : ℤ) ^ m ∣ (i (m + 1) : ℤ) - i m := fun m => by
      have := ((h m).1.zpow_eq_one_iff_dvd ((i (m + 1) : ℤ) - i m)).1 (by
        rw [zpow_sub₀ ((h m).1.ne_zero (NeZero.ne _)), zpow_natCast, zpow_natCast, c, ← (h m).2, pow_right_comm, c, b, div_self fun z => by simpa [z, pp.ne_zero] using this m])
      exact_mod_cast this
    exact ⟨_, fun m => by rw [toZModPow_ofIntSeq_of_pow_dvd_sub (fun m => i m) p d, Int.cast_natCast, ZMod.val_natCast, e, c]⟩
  · have : toZModPow 1 t = 0 := by rw [← RingHom.mem_ker, ker_toZModPow, pow_one, ← maximalIdeal_eq_span_p]; exact n
    exact (a 1).1.ne_one (by simpa using pp.one_lt) (by simp [this])
  · exact (h m).1.pow_of_coprime _ ((ZMod.isUnit_iff_coprime ..).1 (by simpa using a.map (toZModPow m)))
  beta_reduce
  rw [pow_right_comm, (h m).2, ← cast_toZModPow m (m + 1) m.le_succ, ZMod.cast_eq_val, ZMod.val_natCast, e]
end ProPGrothendieck.MarkedLine
