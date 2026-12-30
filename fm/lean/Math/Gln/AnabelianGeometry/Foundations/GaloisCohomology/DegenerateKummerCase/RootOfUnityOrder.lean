import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.Reduction

noncomputable section

namespace PadicSections
namespace G

theorem existsFixedPrimitiveRoot_holds : ExistsFixedPrimitiveRoot := by
  intro p l hp hl hpl K _ D hOm io hio
  obtain ⟨ζ, hζ⟩ := hOm.1 1
  rw [pow_one] at hζ
  obtain ⟨m, hm⟩ := hOm.2.2.1 ζ
  refine ⟨m, ζ, hm, hζ, ?_⟩
  intro g hg
  have hcop : Nat.Coprime p l := (Nat.coprime_primes hp hl).2 hpl
  have hmod : p ^ (l - 1) % l = 1 := by
    have h1 := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hl] at h1
    rw [h1]
    exact Nat.mod_eq_of_lt hl.one_lt
  have hpow : ∀ x : D.Om, x ^ l = 1 → x ^ (p ^ (l - 1)) = x := by
    intro x hx
    rw [← Nat.div_add_mod (p ^ (l - 1)) l, hmod, pow_add, pow_mul, hx, one_pow, one_mul, pow_one]
  have hl1 : 1 ≤ l - 1 := by have := hl.two_le; omega
  have hk : ζ ∈ HE.algebraicConstants p D := ⟨l - 1, hl1, hpow ζ hζ.pow_eq_one⟩
  have hk' : g • ζ ∈ HE.algebraicConstants p D := ⟨l - 1, hl1, by
    rw [← smul_pow', hpow ζ hζ.pow_eq_one]⟩
  apply hio.1 hk' hk
  rw [hio.2.2.2.2 g ζ hk]
  exact hg _ (hio.2.1 hk)

theorem proPrimePowerActsWithPrimeOrder_holds : ProPrimePowerActsWithPrimeOrder := by
  intro l K _ D hOm g hgl m y hy hmv
  haveI : FiniteDimensional K (D.Km m) := (hOm.2.2.2.2.2.2.2.1 m).1
  have hopen : IsOpen ((D.Km m).fixingSubgroup : Set (HE.GK K)) :=
    IntermediateField.fixingSubgroup_isOpen (D.Km m)
  obtain ⟨A, hA⟩ := hgl _ hopen
  have hP : ∃ A, ∀ y ∈ D.Omm m, (g ^ l ^ A) • y = y :=
    ⟨A, fun y hy => hOm.2.2.2.2.2.2.2.2.1 m _ hA y hy⟩
  classical
  have hmin := Nat.find_spec hP
  have h0 : Nat.find hP ≠ 0 := by
    intro h
    rw [h] at hmin
    exact hmv (by simpa using hmin y hy)
  refine ⟨Nat.find hP - 1, ?_, ?_⟩
  · have hlt := Nat.find_min hP (show Nat.find hP - 1 < Nat.find hP by omega)
    push_neg at hlt
    exact hlt
  · intro z hz
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
    exact hmin z hz

end G
end PadicSections
