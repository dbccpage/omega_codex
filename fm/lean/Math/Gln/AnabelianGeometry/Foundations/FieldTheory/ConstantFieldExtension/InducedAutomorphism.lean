import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FrobeniusOrbits

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] {p : ℕ}

theorem inducedFrobeniusAut_alg {L : Subfield (Cl K)} (hL : ClosureConstantField (K := K) p ≤ L)
    (a : ClosureConstantField (K := K) p) :
    letI := SubfieldInclusionAlgebra hL
    ((algebraMap (ClosureConstantField (K := K) p) L a : L) : Cl K) = a := rfl

theorem inducedAut_iterate {L : Subfield (Cl K)} (hL : ClosureConstantField (K := K) p ≤ L) (s : GK K)
    [Algebra (ClosureConstantField (K := K) p) L] (σ : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L)
    (hσ : ∀ x : L, ((σ.σ x : L) : Cl K) = s x) (x : L) (m : ℕ) :
    (((⇑σ.σ)^[m] x : L) : Cl K) = (s ^ m) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih, hσ, pow_succ, AlgEquiv.mul_apply]

theorem inducedAut_finite_orbit {L : Subfield (Cl K)} (hL : ClosureConstantField (K := K) p ≤ L) (s : GK K)
    [Algebra (ClosureConstantField (K := K) p) L] (σ : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L)
    (hσ : ∀ x : L, ((σ.σ x : L) : Cl K) = s x)
    (hper : ∀ x ∈ L, ∃ N, 1 ≤ N ∧ (s ^ N) x = x) (x : L) :
    {y | ∃ m : ℕ, (⇑σ.σ)^[m] x = y}.Finite := by
  obtain ⟨N, hN, hx⟩ := hper x x.2
  have hP : Function.IsPeriodicPt (⇑σ.σ) N x := by
    apply Subtype.ext
    rw [inducedAut_iterate hL s σ hσ x N, hx]
  classical
  refine ((Finset.range N).image fun m => (⇑σ.σ)^[m] x).finite_toSet.subset ?_
  rintro y ⟨m, rfl⟩
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  exact ⟨m % N, Nat.mod_lt _ hN, hP.iterate_mod_apply m⟩

theorem inducedAut_on_constants {L : Subfield (Cl K)} (hL : ClosureConstantField (K := K) p ≤ L) (hp : p.Prime)
    [CharP (Cl K) p] (s : GK K) (d : ℕ) (hd : ∀ y ∈ kSet (K := K) p, s y = y ^ (p ^ d))
    [Algebra (ClosureConstantField (K := K) p) L] (σ : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L)
    (hσ : ∀ x : L, ((σ.σ x : L) : Cl K) = s x)
    (halg : ∀ a, ((algebraMap (ClosureConstantField (K := K) p) L a : L) : Cl K) = a) :
    ∀ a : ClosureConstantField (K := K) p, σ.σ (algebraMap (ClosureConstantField (K := K) p) L a) =
      algebraMap (ClosureConstantField (K := K) p) L a ^ (p ^ d) := by
  intro a
  apply Subtype.ext
  rw [hσ, SubmonoidClass.coe_pow, halg a]
  exact frobenius_on_closureConstantField_of_kSet hp s d hd a a.2

theorem ringChar_closureConstantField (hp : p.Prime) [CharP (Cl K) p] :
    ringChar (ClosureConstantField (K := K) p) = p := by
  have : CharP (ClosureConstantField (K := K) p) p :=
    ((ClosureConstantField (K := K) p).subtype.charP_iff_charP p).2 inferInstance
  exact ringChar.eq _ p

end G
end PadicSections

end
