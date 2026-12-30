import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.RationalReciprocity
set_option autoImplicit false
open scoped NumberField Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter
noncomputable section
namespace ArtinGaloisProofs.RationalGaloisHomLine

variable {p : ℕ} [Fact p.Prime]

theorem place_unique (v v' : HeightOneSpectrum (𝓞 K0)) (hv : (p : 𝓞 K0) ∈ v.asIdeal)
    (hv' : (p : 𝓞 K0) ∈ v'.asIdeal) : v = v' := by
  have hp := (Fact.out : p.Prime)
  have le : v.asIdeal ≤ v'.asIdeal := fun x hxv => by
    obtain ⟨r, hr⟩ := bot_rat (x : ↥K0)
    have hi : IsIntegral ℤ r := by
      have h1 : IsIntegral ℤ (x : ↥K0) := RingOfIntegers.isIntegral_coe x
      rw [← hr] at h1
      exact (isIntegral_algHom_iff ((Algebra.ofId ℚ ↥K0).restrictScalars ℤ)
        (fun a b h => (algebraMap ℚ ↥K0).injective h)).1 (by simpa using h1)
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    have hx : x = (n : 𝓞 K0) := by
      apply RingOfIntegers.ext
      rw [← hr, ← hn]; simp
    rw [hx] at hxv ⊢
    by_cases hd : (p : ℤ) ∣ n
    · obtain ⟨c, rfl⟩ := hd
      push_cast
      exact Ideal.mul_mem_right _ _ hv'
    · obtain ⟨a, b, hab⟩ := (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp).irreducible).2 hd
      have h1 : ((a * p + b * n : ℤ) : 𝓞 K0) ∈ v.asIdeal := by
        push_cast
        exact add_mem (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_left _ _ hxv)
      rw [hab, Int.cast_one] at h1
      exact absurd ((Ideal.eq_top_iff_one _).2 h1) v.isPrime.ne_top
  exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le v'.isPrime.ne_top le)

def thetaOf (m : G → ℚ_[p]) (hm : ∀ x y, m (x * y) = m x + m y) : Gal K0 →* Multiplicative ℚ_[p] :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (m x.1)) fun a b => by rw [Subgroup.coe_mul, hm, ofAdd_add]

theorem thetaOf_apply (m : G → ℚ_[p]) (hm : ∀ x y, m (x * y) = m x + m y) (x : Gal K0) :
    thetaOf m hm x = Multiplicative.ofAdd (m x.1) := rfl

theorem thetaOf_cont (m : G → ℚ_[p]) (hm : ∀ x y, m (x * y) = m x + m y) (hc : Continuous m) :
    Continuous (thetaOf m hm) := continuous_ofAdd.comp (hc.comp continuous_subtype_val)

theorem zero_of_p (m : G → ℚ_[p]) (hm : ∀ x y, m (x * y) = m x + m y) (hc : Continuous m)
    (hP : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ Ine P, m g = 0) (g : G) : m g = 0 := by
  have : CompactSpace (Gal K0) :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (isOpen_Gal K0)).isCompact
  obtain ⟨c, f, c0, hf, hfe⟩ := ArtinSoluble.CFT.exists_integral (fun x : Gal K0 => m x.1) (hc.comp continuous_subtype_val)
    (fun a b => hm _ _)
  have unr : ∀ P : Ideal Zb, P.IsMaximal → ∀ x : Gal K0, x.1 ∈ Ine P → f x = 1 := fun P hP' x hx => by
    have hmx : m x.1 = 0 := by
      by_cases hpP : (p : Zb) ∈ P
      · exact hP P hP' hpP x.1 hx
      · have := character_eq_one_on_inertia₂ (thetaOf m hm) (thetaOf_cont m hm hc) P hP' hpP x hx
        rw [thetaOf_apply] at this
        exact ofAdd_eq_one.1 this
    have e := hfe x
    simp only [hmx, zero_div] at e
    exact toAdd_eq_zero.1 (PadicInt.coe_eq_zero.1 e)
  have := ArtinSoluble.CFT.pow_eq_one_of_unramified (k := K0) hf unr ⟨g, mem_gal g⟩
  have e2 := congrArg (fun y => ((Multiplicative.toAdd y : ℤ_[p]) : ℚ_[p])) this
  simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_zero, hfe] at e2
  rcases mul_eq_zero.1 e2 with h | h
  · exact absurd (Nat.cast_eq_zero.1 h) (mul_ne_zero ArtinSoluble.CFT.classNo_ne two_ne_zero)
  · exact (div_eq_zero_iff.1 h).resolve_right c0

end ArtinGaloisProofs.RationalGaloisHomLine
