import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.EigenvectorContradiction
import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.KummerResolventEigenvector

namespace PadicSections
namespace G

variable {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem exists_natCast_mul_natCast_eq_one (hS : IsFiniteFunctionFieldSetting p ka E A) (r : ℕ) (hr : r.Prime) (hrp : r ≠ p) :
    ∃ s : ℕ, (r : A) * s = 1 := by
  have hp : p.Prime := hS.1
  have : CharP ka p := hS.2.2.1
  have : CharP A p :=
    charP_of_injective_ringHom ((algebraMap E A).comp (algebraMap ka E)).injective p
  have hcop : Nat.Coprime r p := (Nat.coprime_primes hr hp).2 hrp
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  refine ⟨m, ?_⟩
  have e : r * m = p * (r * m / p) + 1 := by
    have := Nat.div_add_mod (r * m) p
    rw [hm] at this; exact this.symm
  have h2 : ((r * m : ℕ) : A) = 1 := by
    rw [e, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one]
  rw [← Nat.cast_mul]; exact h2

theorem uniqueFixedPlace_of_rankOne_of_separation (hS : IsFiniteFunctionFieldSetting p ka E A) (r : ℕ) (hr : r.Prime) (hrp : r ≠ p)
    (hR : ClosurePlacesRankOne p ka E A) (hC : FixedPlacesSeparatedByFixedField p ka E A r) : ProRFixesAtMostOnePlace E A r := by
  intro z hz1 hz W W' hW hW' hf hf'
  by_contra hne
  have hAC : IsAlgClosed A := hS.2.2.2.2.isAlgClosed
  have hs := exists_natCast_mul_natCast_eq_one hS r hr hrp
  obtain ⟨k, ζ, y, hζr, hζ1, -, hy0, hgy⟩ := proPrimeKummerEigenvector_holds r hAC hr hs z hz1 hz
  set g := z ^ (r ^ k) with hgdef
  have hg : IsProPrimeElement r g := by
    have := isProPrimeElement_zpow hz ((r ^ k : ℕ) : ℤ)
    rwa [zpow_natCast] at this
  have hroot := isProPrimeElement_fixes_rootsOfUnity r hr hs g hg
  have hfg : FixesValuationSubring g W := fixesValuationSubring_pow hf _
  have hfg' : FixesValuationSubring g W' := fixesValuationSubring_pow hf' _
  have hsep : ∃ a : A, g a = a ∧ ¬ (a ∈ W ↔ a ∈ W') := by
    by_contra hc
    push Not at hc
    exact hne (hC hS g hg W W' hW hW' hfg hfg' hc)
  obtain ⟨x, hx, hxn⟩ := hsep
  by_cases hxW : x ∈ W
  · have hxW' : x ∉ W' := fun h => hxn ⟨fun _ => h, fun _ => hxW⟩
    obtain ⟨a, hga, ha, ha'⟩ := exists_invariant_lt_one_and_sub_one_lt_one hS hR g W W' hW x hx hxW hxW'
    exact false_of_eigenvector_of_invariant_separating hS hR r hr hs g hroot W W' hW hW' hfg hfg' ζ y hζr hζ1 hy0 hgy a hga ha ha'
  · have hxW' : x ∈ W' := by
      by_contra h; exact hxn ⟨fun h' => absurd h' hxW, fun h' => absurd h' h⟩
    obtain ⟨a, hga, ha, ha'⟩ := exists_invariant_lt_one_and_sub_one_lt_one hS hR g W' W hW' x hx hxW' hxW
    exact false_of_eigenvector_of_invariant_separating hS hR r hr hs g hroot W' W hW' hW hfg' hfg ζ y hζr hζ1 hy0 hgy a hga ha ha'

end G
end PadicSections
