import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

theorem mem_valuationSubring_of_pow_eq_self {L : Type} [Field L] (v : ValuationSubring L) (x : L) (n : ℕ) (hn : 1 < n)
    (hx : x ^ n = x) : x ∈ v := by
  by_contra hxs
  rw [← v.valuation_le_one_iff, not_le] at hxs
  have := lt_self_pow₀ hxs hn
  rw [← map_pow, hx] at this
  exact lt_irrefl _ this

theorem card_fixed_pow_prime_pow {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ) (ha : 1 ≤ a) :
    Nat.card {x : HE.Cl K // x ^ p ^ a = x} = p ^ a := by
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  classical
  set f : Polynomial (HE.Cl K) := Polynomial.X ^ p ^ a - Polynomial.X with hfd
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hdeg : f.natDegree = p ^ a := FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (by omega) hp1
  have hsep : f.Separable := galois_poly_separable p (p ^ a) (dvd_pow_self p (by omega))
  have hspl : Polynomial.Splits (f.map (algebraMap (HE.Cl K) (HE.Cl K))) := IsAlgClosed.splits _
  have hc := Polynomial.card_rootSet_eq_natDegree (K := HE.Cl K) hsep hspl
  have hf0 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg]; positivity)
  have he : Nat.card {x : HE.Cl K // x ^ p ^ a = x} = Fintype.card (f.rootSet (HE.Cl K)) := by
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight ?_
    intro x
    rw [Polynomial.mem_rootSet]
    simp [f, hf0, sub_eq_zero]
  rw [he, hc, hdeg]

theorem card_constants_intermediateField {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (F : IntermediateField K (HE.Cl K)) (a : ℕ) (ha : 1 ≤ a)
    (hc : ∀ c ∈ HE.kSet (K := K) p, c ∈ F ↔ c ^ p ^ a = c) (v : ValuationSubring F)
    [Finite (IsLocalRing.ResidueField v)] :
    ∃ k : ℕ, Nat.card (IsLocalRing.ResidueField v) = p ^ (a * k) := by
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq : 1 < p ^ a := Nat.one_lt_pow (by omega) hp1
  let C : Subfield F := RingHom.eqLocusField (iterateFrobenius F p a) (RingHom.id F)
  have hmemC : ∀ x : F, x ∈ C ↔ x ^ p ^ a = x := fun x => by
    show iterateFrobenius F p a x = x ↔ _
    rw [iterateFrobenius_def]
  have eC : C ≃ {x : HE.Cl K // x ^ p ^ a = x} :=
    { toFun := fun c => ⟨((c : F) : HE.Cl K), by
        have h := (hmemC c).1 c.2
        have h2 := congrArg (fun y : F => (y : HE.Cl K)) h
        simpa using h2⟩
      invFun := fun x => ⟨⟨x.1, (hc x.1 ⟨a, ha, x.2⟩).2 x.2⟩, by
        rw [hmemC]; apply Subtype.ext; simpa using x.2⟩
      left_inv := fun c => rfl
      right_inv := fun x => rfl }
  have hCc : Nat.card C = p ^ a := by rw [Nat.card_congr eC, card_fixed_pow_prime_pow p a ha]
  haveI : Finite C := Nat.finite_of_card_ne_zero (by rw [hCc]; positivity)
  let ι : C →+* IsLocalRing.ResidueField v :=
    (IsLocalRing.residue v).comp ((C.subtype : C →+* F).codRestrict v
      (fun c => mem_valuationSubring_of_pow_eq_self v _ (p ^ a) hq ((hmemC c).1 c.2)))
  letI : Algebra C (IsLocalRing.ResidueField v) := ι.toAlgebra
  haveI : Module.Finite C (IsLocalRing.ResidueField v) := Module.Finite.of_finite
  refine ⟨Module.finrank C (IsLocalRing.ResidueField v), ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := C), hCc, ← pow_mul]

end AffineCurveCorrespondences
end G
end PadicSections
