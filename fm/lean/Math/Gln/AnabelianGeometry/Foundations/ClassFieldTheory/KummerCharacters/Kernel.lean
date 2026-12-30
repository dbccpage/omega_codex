import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerCharacters.Homomorphism
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.UnramifiedKummerTheory.FixedElementsInseparable

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {K : Type} [Field K]

theorem exists_pow_eq_of_kummerRatio_eq_one {p : ℕ} (hp : p.Prime) [CharP K p] {n : ℕ} [NeZero n] (hpn : ¬ p ∣ n)
    (h : Kˣ) (hk : ∀ g : HE.GK K, kummerRatio n h g = 1) : ∃ b : Kˣ, b ^ n = h := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hy := chosenNthRoot_ne hn (h : K) h.ne_zero
  have hfix : ∀ g : HE.GK K, g (chosenNthRoot n (algebraMap K (HE.Cl K) (h : K))) =
      chosenNthRoot n (algebraMap K (HE.Cl K) (h : K)) := fun g => by
    have := hk g
    unfold kummerRatio at this
    exact (div_eq_one_iff_eq hy).1 this
  have hpow := chosenNthRoot_pow hn (algebraMap K (HE.Cl K) (h : K))
  generalize chosenNthRoot n (algebraMap K (HE.Cl K) (h : K)) = y at *
  obtain ⟨m, c, hc⟩ := exists_pow_mem_range_of_forall_fixed hp y hfix
  have hcop : Nat.Coprime (p ^ m) n :=
    Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn)
  have hbez := Nat.gcd_eq_gcd_ab (p ^ m) n
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  set A := Nat.gcdA (p ^ m) n
  set B := Nat.gcdB (p ^ m) n
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hy (pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.1 hc.symm)
  have hyK : y = algebraMap K (HE.Cl K) (c ^ A * (h : K) ^ B) := by
    have e1 : y = y ^ ((p ^ m : ℕ) * A + n * B : ℤ) := by
      rw [← hbez, zpow_one]
    rw [e1, zpow_add₀ hy, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ← hc, hpow, map_mul,
      map_zpow₀, map_zpow₀]
  refine ⟨Units.mk0 (c ^ A * (h : K) ^ B) (mul_ne_zero (zpow_ne_zero _ hc0)
    (zpow_ne_zero _ h.ne_zero)), ?_⟩
  ext
  apply (algebraMap K (HE.Cl K)).injective
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, ← hyK, hpow]

theorem isOpen_ker_comp_kummerCharacter {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (h : Kˣ)
    {Q : Type} [Group Q] (ι : rootsOfUnity n (HE.Cl K) →* Q) :
    IsOpen (((ι.comp (kummerCharacterRootsOfUnity n hζ h)).ker : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
  set y := chosenNthRoot n (algebraMap K (HE.Cl K) (h : K))
  have hint : IsIntegral K y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  haveI : FiniteDimensional K (IntermediateField.adjoin K {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen
    (IntermediateField.adjoin K {y}))
  intro g hg
  have hgy : g y = y := (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg y
    (IntermediateField.mem_adjoin_simple_self K y)
  have h1 : kummerCharacterRootsOfUnity n hζ h g = 1 := by
    apply Subtype.ext; ext
    rw [kummerCharacterRootsOfUnity_apply]
    unfold kummerRatio
    exact (div_eq_one_iff_eq (chosenNthRoot_ne (Nat.pos_of_ne_zero (NeZero.ne n)) (h : K) h.ne_zero)).2 hgy
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, h1, map_one]

end FunctionFieldLFunctionRoots
end G
end PadicSections
