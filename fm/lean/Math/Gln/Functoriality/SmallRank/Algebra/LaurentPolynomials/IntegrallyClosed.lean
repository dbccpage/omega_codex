import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.FourierCoefficients
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentRootBounds
variable {n : ℕ}

def cf : (Fin n →₀ ℕ) →+ W n :=
  ⟨⟨fun f i => (f i : ℤ), by ext; simp⟩, fun f g => by ext; simp⟩

theorem auxiliaryMap_injective : Function.Injective (cf (n := n)) := fun f g h => by
  ext i; have := congrFun h i; simpa [cf] using this

def j0 : MvPolynomial (Fin n) ℤ →+* IntLaurentPolynomialRing n := AddMonoidAlgebra.mapDomainRingHom ℤ cf

theorem j0_monomial (s : Fin n →₀ ℕ) (c : ℤ) :
    j0 (MvPolynomial.monomial s c) = AddMonoidAlgebra.single (cf s) c := by
  simp [j0, MvPolynomial.monomial]

theorem j0_injective : Function.Injective (j0 (n := n)) := by
  intro f g h
  exact AddMonoidAlgebra.mapDomain_injective auxiliaryMap_injective h

def s1 : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
def u0 : MvPolynomial (Fin n) ℤ := MvPolynomial.monomial (s1 (n := n)) 1

theorem u0_ne : u0 (n := n) ≠ 0 := by
  simp [u0]

theorem j0_u0_pow (K : ℕ) : j0 (u0 (n := n) ^ K) = laurentMonomial₃ (fun _ => (K : ℤ)) := by
  rw [u0, MvPolynomial.monomial_pow, one_pow, j0_monomial]
  show _ = AddMonoidAlgebra.single _ _
  congr 1; funext i; simp [cf, s1]

theorem surj (f : IntLaurentPolynomialRing n) : ∃ (p : MvPolynomial (Fin n) ℤ) (K : ℕ), f * j0 (u0 ^ K) = j0 p := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨p, K, hp⟩ := hf
    obtain ⟨q, L, hq⟩ := hg
    refine ⟨p * u0 ^ L + q * u0 ^ K, K + L, ?_⟩
    rw [pow_add, map_add, map_mul, map_mul, map_mul, ← hp, ← hq]; ring
  | single w c =>
    let K : ℕ := ∑ i, (w i).natAbs
    have hK : ∀ i, 0 ≤ w i + K := fun i => by
      have : (w i).natAbs ≤ K := Finset.single_le_sum (f := fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (w i + K).toNat) c, K, ?_⟩
    rw [j0_u0_pow, j0_monomial, laurentMonomial₃, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext i; simp [cf, Int.toNat_of_nonneg (hK i)]

theorem isLoc : @IsLocalization _ _ (Submonoid.powers (u0 (n := n))) (IntLaurentPolynomialRing n) _ j0.toAlgebra := by
  let _ := (j0 (n := n)).toAlgebra
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, K, rfl⟩
    show IsUnit (j0 (u0 ^ K))
    rw [j0_u0_pow]
    exact IsUnit.of_mul_eq_one (laurentMonomial₃ (-(fun _ => (K : ℤ)))) (by rw [laurentMonomial_mul_laurentMonomial, add_neg_cancel, laurentMonomial_zero₄])
  · intro z
    obtain ⟨p, K, h⟩ := surj z
    exact ⟨(p, ⟨u0 ^ K, K, rfl⟩), h⟩
  · intro x y h
    exact ⟨1, by rw [j0_injective h]⟩

theorem isIntegrallyClosed : IsIntegrallyClosed (IntLaurentPolynomialRing n) := by
  let _ := (j0 (n := n)).toAlgebra
  have := isLoc (n := n)
  exact isIntegrallyClosed_of_isLocalization (IntLaurentPolynomialRing n) (Submonoid.powers (u0 (n := n)))
    (powers_le_nonZeroDivisors_of_noZeroDivisors u0_ne)

theorem isNoetherianRing : IsNoetherianRing (IntLaurentPolynomialRing n) := by
  let _ := (j0 (n := n)).toAlgebra
  have := isLoc (n := n)
  exact IsLocalization.isNoetherianRing (Submonoid.powers (u0 (n := n))) (IntLaurentPolynomialRing n) inferInstance

end LaurentRootBounds
end SchurFunctorLifts
