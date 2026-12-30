import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Statements

noncomputable section

namespace PadicSections
namespace G
namespace ConstantAutomorphismDegree

theorem pow_iter {p : ℕ} {R : Type} [Monoid R] (n : ℕ) (x : R) (hx : x ^ (p ^ n) = x) :
    ∀ k : ℕ, x ^ (p ^ (n * k)) = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

variable {p : ℕ} [Fact p.Prime]

theorem kSet_iff {K : Type} [Field K] [CharP (HE.Cl K) p] [Algebra (ZMod p) (HE.Cl K)]
    (x : HE.Cl K) : x ∈ HE.kSet (K := K) p ↔ IsIntegral (ZMod p) x := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨n, hn, hx⟩
    have hq : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
    refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast hq)
    · simp [hx]
  · intro hx
    let A := IntermediateField.adjoin (ZMod p) ({x} : Set (HE.Cl K))
    haveI : FiniteDimensional (ZMod p) A := IntermediateField.adjoin.finiteDimensional hx
    haveI : Finite A := Module.finite_of_finite (ZMod p)
    haveI : Fintype A := Fintype.ofFinite A
    have hcard : Fintype.card A = p ^ Module.finrank (ZMod p) A := by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := A), ZMod.card]
    have hpos : 0 < Module.finrank (ZMod p) A := Module.finrank_pos
    have hxA : x ∈ A := IntermediateField.mem_adjoin_simple_self _ x
    have h := FiniteField.pow_card (⟨x, hxA⟩ : A)
    rw [hcard] at h
    exact ⟨_, hpos, by simpa using congrArg Subtype.val h⟩

def FiniteSubfieldOfDegree (L : Type) [Field L] [CharP L p] [Algebra (ZMod p) L] (n : ℕ) : IntermediateField (ZMod p) L :=
  ((iterateFrobenius L p n).eqLocusField (RingHom.id L)).toIntermediateField (fun x => by
    show (iterateFrobenius L p n) (algebraMap (ZMod p) L x) = RingHom.id L (algebraMap (ZMod p) L x)
    rw [iterateFrobenius_def, ← map_pow, ZMod.pow_card_pow]
    rfl)

theorem mem_finiteSubfieldOfDegree {L : Type} [Field L] [CharP L p] [Algebra (ZMod p) L] (n : ℕ) (x : L) :
    x ∈ FiniteSubfieldOfDegree L n ↔ x ^ (p ^ n) = x := by
  show (iterateFrobenius L p n) x = RingHom.id L x ↔ _
  rw [iterateFrobenius_def]
  rfl

theorem card_finiteSubfieldOfDegree (L : Type) [Field L] [IsAlgClosed L] [CharP L p] [Algebra (ZMod p) L] (n : ℕ)
    (hn : 1 ≤ n) : Finite (FiniteSubfieldOfDegree L n) ∧ Nat.card (FiniteSubfieldOfDegree L n) = p ^ n := by
  have hp : p.Prime := Fact.out
  have hq : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  set P : Polynomial L := Polynomial.X ^ (p ^ n) - Polynomial.X
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hsep : P.Separable := galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
  have hroot : ((FiniteSubfieldOfDegree L n : IntermediateField (ZMod p) L) : Set L) = P.rootSet L := by
    ext y
    simp [Polynomial.mem_rootSet, hP0, P, mem_finiteSubfieldOfDegree, sub_eq_zero]
  have h1 := Polynomial.card_rootSet_eq_natDegree (K := L) hsep (IsAlgClosed.splits _)
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ hq] at h1
  have he := CompatibilityTheory.Equiv.setCongr hroot
  refine ⟨Finite.of_equiv _ he.symm, ?_⟩
  rw [← h1, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr he

theorem finrank_finiteSubfieldOfDegree (L : Type) [Field L] [IsAlgClosed L] [CharP L p] [Algebra (ZMod p) L] (n : ℕ)
    (hn : 1 ≤ n) : Module.finrank (ZMod p) (FiniteSubfieldOfDegree L n) = n := by
  have hp : p.Prime := Fact.out
  obtain ⟨hfin, hcard⟩ := card_finiteSubfieldOfDegree L n hn
  haveI := hfin
  haveI : Fintype (FiniteSubfieldOfDegree L n) := Fintype.ofFinite _
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := FiniteSubfieldOfDegree L n)
  rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard] at h
  exact (Nat.pow_right_injective hp.two_le h).symm

def restrictFiniteSubfield {L : Type} [Field L] [CharP L p] [Algebra (ZMod p) L] (σ : L ≃+* L) (n : ℕ) :
    FiniteSubfieldOfDegree L n ≃ₐ[ZMod p] FiniteSubfieldOfDegree L n where
  toFun x := ⟨σ x, (mem_finiteSubfieldOfDegree n _).2 (by rw [← map_pow, (mem_finiteSubfieldOfDegree n _).1 x.2])⟩
  invFun x := ⟨σ.symm x, (mem_finiteSubfieldOfDegree n _).2 (by rw [← map_pow, (mem_finiteSubfieldOfDegree n _).1 x.2])⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' r := Subtype.ext (by
    show σ (algebraMap (ZMod p) L r) = algebraMap (ZMod p) L r
    rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast])

theorem frob_apply {L : Type} [Field L] [IsAlgClosed L] [CharP L p] [Algebra (ZMod p) L] (n : ℕ)
    (hn : 1 ≤ n) (k : ℕ) (x : FiniteSubfieldOfDegree L n) :
    haveI := (card_finiteSubfieldOfDegree L n hn).1
    (((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (FiniteSubfieldOfDegree L n)) ^ k) x : L) = (x : L) ^ (p ^ k) := by
  haveI := (card_finiteSubfieldOfDegree L n hn).1
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  simp

theorem deg_exists {L : Type} [Field L] [IsAlgClosed L] [CharP L p] [Algebra (ZMod p) L]
    (σ : L ≃+* L) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k < n, ∀ x : L, x ^ (p ^ n) = x → σ x = x ^ (p ^ k) := by
  haveI := (card_finiteSubfieldOfDegree L n hn).1
  obtain ⟨⟨k, hk⟩, hkf⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (FiniteSubfieldOfDegree L n)).2 (restrictFiniteSubfield σ n)
  refine ⟨k, by rwa [finrank_finiteSubfieldOfDegree L n hn] at hk, fun x hx => ?_⟩
  have h := congrArg (fun f : FiniteSubfieldOfDegree L n ≃ₐ[ZMod p] FiniteSubfieldOfDegree L n => (f ⟨x, (mem_finiteSubfieldOfDegree n x).2 hx⟩ : L)) hkf
  simp only at h
  rw [frob_apply (L := L) n hn k] at h
  exact h.symm

theorem deg_unique {L : Type} [Field L] [IsAlgClosed L] [CharP L p] [Algebra (ZMod p) L]
    (n : ℕ) (hn : 1 ≤ n) (a b : ℕ) (h : ∀ x : L, x ^ (p ^ n) = x → x ^ (p ^ a) = x ^ (p ^ b)) :
    a ≡ b [MOD n] := by
  haveI := (card_finiteSubfieldOfDegree L n hn).1
  have hord := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) (FiniteSubfieldOfDegree L n)
  rw [finrank_finiteSubfieldOfDegree L n hn] at hord
  rw [← hord, ← pow_eq_pow_iff_modEq]
  ext x
  rw [frob_apply (L := L) n hn a, frob_apply (L := L) n hn b]
  exact h x ((mem_finiteSubfieldOfDegree (L := L) n (x : L)).1 x.2)

end ConstantAutomorphismDegree
end G
end PadicSections
