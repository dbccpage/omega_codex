import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01

noncomputable section
open NumberField
namespace ProPGrothendieck.GrothendieckReductions.S
theorem eq_of_pow_eq_one_of_sub_mem_ideal {S : Type} [CommRing S] [IsDomain S] (P : Ideal S) {a b : S} {n : ℕ} (h : (n : S) ∉ P) (ha : a ^ n = 1) (hb : b ^ n = 1) (e : a - b ∈ P) : a = b := by
  have g := Commute.geom_sum₂_mul (Commute.all a b) n
  rw [ha, hb, sub_self, mul_eq_zero, sub_eq_zero] at g
  refine g.resolve_left fun z => h ?_
  obtain _ | n := n
  · simp
  have := congrArg (fun x => Ideal.Quotient.mk P (x * b)) z
  simp only [map_mul, map_sum, map_pow, Ideal.Quotient.eq.2 e, geom_sum₂_self, zero_mul, map_zero] at this
  rwa [mul_assoc, Nat.add_sub_cancel, ← pow_succ, ← map_pow, hb, map_one, mul_one, ← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem] at this
theorem cyclic_auxiliary_statement_holds : CY := by
  intro l hl P q σ hP n f
  refine PadicInt.ext_of_toZModPow.1 fun m => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qa (l ^ m)
  let z : 𝓞 Qa := ⟨ζ, hζ.isIntegral (NeZero.pos _)⟩
  have z1 : z ^ l ^ m = 1 := RingOfIntegers.ext hζ.pow_eq_one
  have e : σ ζ = ζ ^ q := congrArg (fun x : 𝓞 Qa => (x : Qa)) (eq_of_pow_eq_one_of_sub_mem_ideal P (n := l ^ m) (fun h => n (hP.mem_of_pow_mem m (by rwa [← Nat.cast_pow]))) (by rw [← smul_pow', z1, smul_one])
    (by rw [pow_right_comm, z1, one_pow]) (f z))
  have := (cyclotomicCharacter.spec l σ.toRingEquiv ζ hζ.pow_eq_one).symm.trans e
  rw [(hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at this
  rw [this, map_natCast]
end ProPGrothendieck.GrothendieckReductions.S
