import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.GeometricPowers

namespace PadicSections
namespace G

open HE

theorem charSystemRestrictionInjective_holds : CharSystemRestrictionInjective := by
  intro p l hl K _ U U' hU' hle Xi hXi htriv c g hgU hgb
  obtain ⟨N, hN1, hgN⟩ := exists_pow_mem_of_isOpen_subgroup U' hU' g
  obtain ⟨v, m, hm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) l hl.one_lt.ne'
  set y := Xi (c + v) g
  have hyN : y ^ N = 1 := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [← compatibleGeometricCharSystem_pow hXi hgU hgb]
    exact htriv (c + v) _ hgN (pow_mem_barPart p hgb _)
  have hyl : y ^ (l ^ (c + v)) = 1 := ((hXi (c + v)).2.1 g hgU hgb).1
  set z := y ^ (l ^ v)
  have hzm : z ^ m = 1 := by rw [← pow_mul, ← hNm, hyN]
  have hzl : z ^ (l ^ c) = 1 := by rw [← pow_mul, ← pow_add, add_comm, hyl]
  have hcop : m.gcd (l ^ c) = 1 :=
    Nat.Coprime.pow_right c (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl).2 hm))
  have hz : z = 1 := by
    have := pow_gcd_eq_one.2 ⟨hzm, hzl⟩
    rwa [hcop, pow_one] at this
  rw [← compatibleGeometricCharSystem_lift hXi hgU hgb c v]
  exact hz

end G
end PadicSections
