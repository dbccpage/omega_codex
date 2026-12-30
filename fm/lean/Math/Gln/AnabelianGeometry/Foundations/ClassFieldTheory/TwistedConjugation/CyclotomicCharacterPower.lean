import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TwistedConjugation.ActionOnRootsOfUnity

namespace PadicSections
namespace G

theorem powerActsByCyclotomicChar_holds : PowerActsByCyclotomicChar := by
  intro p ka E A _ _ _ _ _ hS r hrF hrp x y hx hx1 hxR a hrel
  have hp : p.Prime := hS.1
  have hr : r.Prime := hrF.out
  have : Fact p.Prime := ⟨hp⟩
  have : CharP ka p := hS.2.2.1
  have : CharP A p := charP_of_injective_ringHom
    (f := (algebraMap E A).comp (algebraMap ka E))
    ((algebraMap E A).injective.comp (algebraMap ka E).injective) p
  have hcl : IsAlgClosure E A := hS.2.2.2.2
  have : IsAlgClosed A := hcl.isAlgClosed
  have : Algebra.IsAlgebraic E A := hcl.isAlgebraic
  have hfixU : ∀ (c : ℕ) (z : A), z ^ (r ^ c) = 1 → x z = z :=
    fun c z hz => hx z (isFrobeniusPeriodicConstant_of_pow_prime_pow_eq_one hp hr hrp hz)
  obtain ⟨b, hb⟩ : ∃ b : A, x b ≠ b := by
    by_contra h
    apply hx1
    ext a
    by_contra h'
    exact h ⟨a, h'⟩
  obtain ⟨n, hn⟩ := hxR b
  have hrA : (r : A) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff A p] at h
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm
  have hmA : ((r ^ n : ℕ) : A) ≠ 0 := by push_cast; exact pow_ne_zero _ hrA
  have : NeZero ((r ^ n : ℕ) : A) := ⟨hmA⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A (r ^ n)
  obtain ⟨θ, ν, hθ0, hν1, hνm, hxθ⟩ :=
    exists_eigenvector_root_of_unity_ne_one x hz (hfixU n z hz.pow_eq_one) hmA hn hb
  obtain ⟨e, -, heo⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one hνm)
  have hνp : IsPrimitiveRoot ν (r ^ e) := heo ▸ IsPrimitiveRoot.orderOf ν
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, pow_zero] at hνp; exact absurd (IsPrimitiveRoot.one_right_iff.mp hνp) hν1
    · exact h
  obtain ⟨j, hj1, hjf⟩ :=
    exists_closureAut_pow_apply_eq_of_isIntegral y (Algebra.IsAlgebraic.isAlgebraic (θ ^ (r ^ e))).isIntegral
  refine ⟨j, hj1, fun c ζ hζ => ?_⟩
  have hζ' : ζ ^ (r ^ (c + e)) = 1 := by rw [pow_add, pow_mul, hζ, one_pow]
  rw [pow_apply_rootOfUnity_eq_pow_appr_key hxR hrel hfixU hθ0 hνp he1 hxθ hjf c ζ hζ', ← pow_mod_eq_pow_of_pow_eq_one₂ hζ,
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (padicInt_appr_cast_zmod_of_le (a ^ j) (Nat.le_add_right c e)),
    pow_mod_eq_pow_of_pow_eq_one₂ hζ]

end G
end PadicSections
