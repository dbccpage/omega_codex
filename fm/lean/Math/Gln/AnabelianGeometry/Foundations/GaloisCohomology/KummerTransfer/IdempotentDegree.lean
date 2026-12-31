import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.Basic
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.FiniteOpenNormalOvergroups
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants

namespace PadicSections
namespace G
namespace DegreeUnderIdempotent

theorem deg_idempotent_pow_eq {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
    {deg : X → ProfiniteInteger} (hd : IsProfiniteDegree deg) {r : ℕ} (hr : r.Prime) (x y : X)
    (h : IsProfinitePow x (ProfiniteIntIdempotent.eR hr) y) (hx : (deg x).1 ⟨r, hr.pos⟩ ≠ 0) :
    (deg y).1 ⟨r, hr.pos⟩ = (deg x).1 ⟨r, hr.pos⟩ := by
  set n : ℕ+ := ⟨r, hr.pos⟩ with hn
  set φ := OpenNormalTorsionDegree.hom deg hd n
  have hM := OpenNormalTorsionDegree.hom_ker deg hd n
  have hpos := ProfiniteIntIdempotent.idxPos φ.ker hM.1
  obtain ⟨k, hk, hm⟩ := h φ.ker hM hpos
  have hφ : φ y = φ x ^ k := by
    have := (MonoidHom.mem_ker).1 hm
    rw [map_mul, map_inv, map_pow, inv_mul_eq_one] at this
    exact this
  have hdy : (deg y).1 n = k • (deg x).1 n := by
    rw [← OpenNormalTorsionDegree.hom_apply deg hd n y, ← OpenNormalTorsionDegree.hom_apply deg hd n x]
    change Multiplicative.toAdd (φ y) = k • Multiplicative.toAdd (φ x)
    rw [hφ, toAdd_pow]
  have hidx : φ.ker.index = r := by
    have hd1 : φ.ker.index ∣ r := by
      rw [Subgroup.index_ker]
      have := Subgroup.card_subgroup_dvd_card φ.range
      have hc : Nat.card (Multiplicative (ZMod (n : ℕ))) = r := Nat.card_zmod r
      rwa [hc] at this
    rcases (Nat.dvd_prime hr).1 hd1 with h1 | h1
    · exfalso
      have htop := Subgroup.index_eq_one.1 h1
      have hxk : x ∈ φ.ker := by rw [htop]; exact Subgroup.mem_top x
      apply hx
      rw [← OpenNormalTorsionDegree.hom_apply deg hd n x]
      change Multiplicative.toAdd (φ x) = 0
      rw [(MonoidHom.mem_ker).1 hxk]; rfl
    · exact h1
  obtain ⟨h1, -⟩ := ProfiniteIntIdempotent.profiniteIdempotent_modEq hr ⟨φ.ker.index, hpos⟩ k hk
  simp only [hidx] at h1
  rw [PNat.mk_coe, hr.factorization_self, pow_one] at h1
  have hk1 : (k : ZMod r) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact h1
  have hk2 : (k : ZMod (n : ℕ)) = 1 := hk1
  rw [hdy, nsmul_eq_mul, hk2, one_mul]

end DegreeUnderIdempotent
end G
end PadicSections
