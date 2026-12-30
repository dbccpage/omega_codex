import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CentreMap

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TensorProductLifting

theorem teich : Teich := by
  intro l hl
  let T : Subgroup (Ol l)ˣ :=
    { carrier := {u | ∃ n : ℕ, n.Coprime l ∧ u ^ n = 1}
      one_mem' := ⟨1, by simp, by simp⟩
      mul_mem' := fun {a b} ⟨n, h1, h2⟩ ⟨k, h3, h4⟩ => ⟨n * k, h1.mul_left h3, by
        rw [mul_pow, pow_mul, h2, mul_comm n, pow_mul, h4]; simp⟩
      inv_mem' := fun {a} ⟨n, h1, h2⟩ => ⟨n, h1, by rw [inv_pow, h2, inv_one]⟩ }
  let f : T →* (kl l)ˣ := (Units.map (IsLocalRing.residue (Ol l)).toMonoidHom).comp T.subtype
  have hf : ∀ u : T, (f u : kl l) = IsLocalRing.residue (Ol l) (u.1 : Ol l) := fun _ => rfl
  have inj : Function.Injective f := (injective_iff_map_eq_one f).2 fun u hu => by
    obtain ⟨n, h1, h2⟩ := u.2
    have e1 : IsLocalRing.residue (Ol l) (u.1 : Ol l) = 1 := by rw [← hf, hu]; rfl
    have e2 : ((u.1 : Ol l)) ^ n = 1 := by simpa using congrArg Units.val h2
    have e3 := geom_sum_mul (u.1 : Ol l) n
    rw [e2, sub_self, mul_eq_zero] at e3
    rcases e3 with e | e
    · have := congrArg (IsLocalRing.residue (Ol l)) e
      simp only [map_sum, map_pow, e1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, map_zero] at this
      rw [CharP.cast_eq_zero_iff (kl l) l] at this
      exact absurd this ((Nat.Prime.coprime_iff_not_dvd hl.out).1 h1.symm)
    · exact Subtype.ext (Units.ext (sub_eq_zero.1 e))
  have sur : Function.Surjective f := fun c => by
    obtain ⟨n, h1, h2⟩ := GaloisComparison.fin_order_kl c
    have n0 : n ≠ 0 := by rintro rfl; exact hl.out.one_lt.ne' (by simpa using h1)
    have : NeZero n := ⟨n0⟩
    have : NeZero (n : Ql l) := ⟨by exact_mod_cast n0⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) n
    have hz : ζ ∈ Ol l := mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
      have := congrArg norm hζ.pow_eq_one
      rw [norm_pow, norm_one] at this
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 this).le)
    have hζ' : IsPrimitiveRoot (⟨ζ, hz⟩ : Ol l) n :=
      IsPrimitiveRoot.of_map_of_injective (f := (Ol l).subtype) hζ Subtype.val_injective
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (c : kl l)
    have e := congrArg (fun p => IsLocalRing.residue (Ol l) (Polynomial.eval x p))
      (Polynomial.X_pow_sub_one_eq_prod (Nat.pos_of_ne_zero n0) hζ')
    have e2 : (c : kl l) ^ n = 1 := by simpa using congrArg Units.val h2
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      map_sub, map_pow, map_one, hx, e2, sub_self, Polynomial.eval_prod, Polynomial.eval_C,
      map_prod] at e
    obtain ⟨z, hz1, hz2⟩ := Finset.prod_eq_zero_iff.1 e.symm
    have z1 : z ^ n = 1 := (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero n0) 1).1 hz1
    refine ⟨⟨Units.ofPowEqOne z n z1 n0, n, h1, Units.ext (by simpa using z1)⟩, Units.ext ?_⟩
    rw [hf]; exact (sub_eq_zero.1 hz2).symm
  let e := MulEquiv.ofBijective f ⟨inj, sur⟩
  exact ⟨T.subtype.comp e.symm.toMonoidHom, fun x =>
    (hf (e.symm x)).symm.trans (congrArg Units.val (e.apply_symm_apply x))⟩

end TensorProductLifting
