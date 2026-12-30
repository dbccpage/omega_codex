import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem exists_padicAlgCl_coe_eq_of_isIntegral (x : ℂ_[p]) (hx : IsIntegral (PadicAlgCl p) x) :
    ∃ a : PadicAlgCl p, (a : ℂ_[p]) = x := by
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible (PadicAlgCl p) (minpoly.irreducible hx)
  have hnat : (minpoly (PadicAlgCl p) x).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some hdeg
  obtain ⟨a, ha⟩ := (minpoly.natDegree_eq_one_iff).1 hnat
  exact ⟨a, ha⟩

theorem exists_padicAlgCl_coe_eq_of_pow_prime_pow_eq_one (n : ℕ) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ n) = 1) :
    ∃ a : PadicAlgCl p, (a : ℂ_[p]) = ζ ∧ a ^ (p ^ n) = 1 := by
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  have hint : IsIntegral (PadicAlgCl p) ζ :=
    IsIntegral.of_pow hpos (by rw [hζ]; exact isIntegral_one)
  obtain ⟨a, ha⟩ := exists_padicAlgCl_coe_eq_of_isIntegral ζ hint
  refine ⟨a, ha, ?_⟩
  apply UniformSpace.Completion.coe_injective
  rw [PadicComplex.coe_eq, map_pow, ← PadicComplex.coe_eq, ha, hζ]
  exact (map_one (algebraMap (PadicAlgCl p) ℂ_[p])).symm

instance hasEnoughRootsOfUnity_padicAlgCl_prime_pow (i : ℕ) : HasEnoughRootsOfUnity (PadicAlgCl p) (p ^ i) := by
  have : NeZero (p : ℚ_[p]) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  exact AlgebraicClosure.hasEnoughRootsOfUnity_pow ℚ_[p] p i

def padicCyclotomicChar : padicAbsGaloisGroup p →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (PadicAlgCl p) p).comp
    (MulSemiringAction.toRingAut (padicAbsGaloisGroup p) (PadicAlgCl p))

theorem padicCyclotomicChar_bar (n : ℕ) (a : PadicAlgCl p) (ha : a ^ (p ^ n) = 1) (σ : padicAbsGaloisGroup p) :
    σ a = a ^ ((PadicInt.toZModPow n (padicCyclotomicChar σ : ℤ_[p])).val) :=
  cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (padicAbsGaloisGroup p) (PadicAlgCl p) σ) a ha

theorem padicCyclotomicChar_cyc (n : ℕ) (ζ : ℂ_[p]) (hζ : ζ ^ (p ^ n) = 1) (σ : padicAbsGaloisGroup p) :
    σ • ζ = ζ ^ ((PadicInt.toZModPow n (padicCyclotomicChar σ : ℤ_[p])).val) := by
  obtain ⟨a, rfl, ha⟩ := exists_padicAlgCl_coe_eq_of_pow_prime_pow_eq_one n ζ hζ
  rw [padicAbsGalois_smul_coe, padicCyclotomicChar_bar n a ha σ, PadicComplex.coe_eq, PadicComplex.coe_eq, map_pow]

theorem padicCyclotomicChar_cont : Continuous fun σ : padicAbsGaloisGroup p => ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p]) :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p))

theorem padicAbsGalois_eq_one_of_forall_smul_eq (σ : padicAbsGaloisGroup p) (hσ : ∀ x : ℂ_[p], σ • x = x) : σ = 1 := by
  ext a
  have h := hσ (a : ℂ_[p])
  rw [padicAbsGalois_smul_coe] at h
  exact UniformSpace.Completion.coe_injective _ h

theorem padicCyclotomicChar_triv (σ : padicAbsGaloisGroup p) (hσ : ∀ x : ℂ_[p], σ • x = x) : padicCyclotomicChar σ = 1 := by
  rw [padicAbsGalois_eq_one_of_forall_smul_eq σ hσ, map_one]

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
