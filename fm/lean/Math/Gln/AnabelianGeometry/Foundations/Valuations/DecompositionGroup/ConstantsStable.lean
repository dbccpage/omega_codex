import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace ConstantsGaloisStable

open HR

variable {p : ℕ} {K : Type} [Field K]

theorem charP_cl (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] : CharP (HE.Cl K) p :=
  charP_of_injective_ringHom (f := (algebraMap K (HE.Cl K)).comp (algebraMap ka K))
    ((algebraMap K (HE.Cl K)).injective.comp (algebraMap ka K).injective) p

theorem mem_constants_of_pow_eq_self {x : HE.Cl K} {m : ℕ} (hm : 1 ≤ m) (hx : x ^ (p ^ m) = x) :
    x ∈ kF (K := K) p :=
  Subfield.subset_closure ⟨m, hm, hx⟩

theorem exists_prim (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] {l : ℕ} (hp : p.Prime)
    (hl : l.Prime) (hpl : p ≠ l) (b : ℕ) :
    ∃ z : kF (K := K) p, IsPrimitiveRoot (z : HE.Cl K) (l ^ b) := by
  haveI := charP_cl (K := K) (p := p) ka
  have hcop : p.Coprime (l ^ b) := Nat.Coprime.pow_right b ((Nat.coprime_primes hp hl).2 hpl)
  haveI : NeZero (((l ^ b : ℕ)) : HE.Cl K) := by
    refine ⟨fun h => ?_⟩
    rw [CharP.cast_eq_zero_iff (HE.Cl K) p] at h
    have h1 : p ∣ Nat.gcd p (l ^ b) := Nat.dvd_gcd dvd_rfl h
    rw [hcop] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl K) (l ^ b)
  have hlb : 0 < l ^ b := pow_pos hl.pos b
  set m := Nat.totient (l ^ b)
  have hm : 1 ≤ m := Nat.totient_pos.2 hlb
  have hmod : p ^ m % l ^ b = 1 % l ^ b := Nat.ModEq.pow_totient hcop
  have hz : ζ ^ (p ^ m) = ζ := by
    rw [pow_eq_pow_mod (p ^ m) hζ.pow_eq_one, hmod, ← pow_eq_pow_mod 1 hζ.pow_eq_one, pow_one]
  exact ⟨⟨ζ, mem_constants_of_pow_eq_self hm hz⟩, hζ⟩

theorem map_mem_constants₂ (g : HE.GK K) {x : HE.Cl K} (hx : x ∈ kF (K := K) p) : g x ∈ kF (K := K) p := by
  have hle : kF (K := K) p ≤ (kF (K := K) p).comap (g : HE.Cl K →+* HE.Cl K) := by
    unfold kF
    rw [Subfield.closure_le]
    rintro y ⟨m, hm, hy⟩
    show g y ∈ Subfield.closure (HE.kSet (K := K) p)
    apply Subfield.subset_closure
    exact ⟨m, hm, by rw [← map_pow, hy]⟩
  exact hle hx

end ConstantsGaloisStable
end G
end PadicSections
