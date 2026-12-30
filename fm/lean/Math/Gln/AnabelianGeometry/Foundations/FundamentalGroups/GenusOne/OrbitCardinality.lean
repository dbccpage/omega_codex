import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem finite_orbit_tower (H : Subgroup (towerGaloisGroup₂ k L A l S)) (a : twT k L A l S) :
    (MulAction.orbit H a).Finite := by
  have := isGalois_proLTower k L A l S
  have hi : IsIntegral L a := Algebra.IsIntegral.isIntegral a
  refine (Polynomial.rootSet_finite (minpoly L a) (twT k L A l S)).subset ?_
  rintro _ ⟨h, rfl⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero hi, ?_⟩
  have : Polynomial.aeval ((h : towerGaloisGroup₂ k L A l S) a) (minpoly L a) = 0 := by
    rw [show ((h : towerGaloisGroup₂ k L A l S) a) = (h : towerGaloisGroup₂ k L A l S).toAlgHom a from rfl,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  simpa [Subgroup.smul_def, AlgEquiv.smul_def] using this

theorem ncard_orbit_dvd_prime_pow (hl : l.Prime) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (a : twT k L A l S) :
    ∃ n : ℕ, (MulAction.orbit H a).ncard ∣ l ^ n := by
  classical
  have hf := finite_orbit_tower H a
  obtain ⟨b, hb⟩ := exists_l_pow_fixes_finset_tower k L A l S hf.toFinset
  have : Finite (MulAction.orbit H a) := hf.to_subtype
  have : Fact l.Prime := ⟨hl⟩
  let f := MulAction.toPermHom H (MulAction.orbit H a)
  have hP : IsPGroup l f.range := by
    rintro ⟨_, ⟨h, rfl⟩⟩
    refine ⟨b, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, ← map_pow]
    ext y
    have hy := hb ((h : towerGaloisGroup₂ k L A l S)) y.1 (hf.mem_toFinset.2 y.2)
    simpa [f, Subgroup.smul_def, AlgEquiv.smul_def] using hy
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hP
  refine ⟨n, ?_⟩
  rw [← MulAction.index_stabilizer, ← hn, ← Subgroup.index_ker]
  apply Subgroup.index_dvd_of_le
  intro h hh
  rw [MonoidHom.mem_ker] at hh
  have := congrArg (fun e : Equiv.Perm (MulAction.orbit H a) =>
    ((e ⟨a, MulAction.mem_orbit_self a⟩ : MulAction.orbit H a) : twT k L A l S)) hh
  rw [MulAction.mem_stabilizer_iff]
  simpa [f] using this

end G
end PadicSections
