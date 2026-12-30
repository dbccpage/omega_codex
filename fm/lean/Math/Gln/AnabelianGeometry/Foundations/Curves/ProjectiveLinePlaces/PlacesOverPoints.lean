import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace RationalPlacesOverPoints

open B Polynomial IsDedekindDomain RatFuncValuations RatFuncFinitePlaces RatFuncLinearPrimes

variable {k : Type} [Field k]

theorem over_inj {x y : Option k} {V : HPlace k (RatFunc k)} (h : OverPt x V) (h' : OverPt y V) :
    x = y := by
  obtain ⟨o, rfl⟩ := pl_surjective₃ V
  exact pointToPlace_inj (((overPt_iff_eq_pointToPlace x o).1 h).symm.trans ((overPt_iff_eq_pointToPlace y o).1 h'))

theorem over_some [IsAlgClosed k] (u : HeightOneSpectrum k[X]) :
    ∃ c : k, OverPt (some c) (pl (some u)) := by
  have hne : u.asIdeal ≠ ⊥ := u.ne_bot
  have hpr : Prime (gn u) := by
    have : (Ideal.span {gn u}).IsPrime := by rw [span_primeGenerator_eq_asIdeal]; exact u.isPrime
    exact (Ideal.span_singleton_prime (primeGenerator_ne_zero u)).1 this
  have hirr : Irreducible (gn u) := hpr.irreducible
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (gn u) (ne_of_gt (degree_pos_of_irreducible hirr))
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot).2 hc
  have hmem : (X - C c : k[X]) ∈ u.asIdeal := by
    rcases hirr.isUnit_or_isUnit hq with h | h
    · exact absurd h (not_isUnit_X_sub_C c)
    · obtain ⟨v, hv⟩ := h
      have : (X - C c : k[X]) = gn u * ↑v⁻¹ := by
        rw [hq, ← hv, mul_assoc, Units.mul_inv, mul_one]
      rw [this]; exact u.asIdeal.mul_mem_right _ (primeGenerator_mem_asIdeal u)
  refine ⟨c, (overPt_iff_eq_pointToPlace (some c) (some u)).2 ?_⟩
  show some u = some (ue c)
  congr 1
  refine (wv_some_X_sub_C_ne_one_iff u c).1 ?_
  rw [lin]
  exact ne_of_lt ((wv_some_polynomial_lt_one_iff u _).2 hmem)

theorem over_all [IsAlgClosed k] (V : HPlace k (RatFunc k)) : ∃ x : Option k, OverPt x V := by
  obtain ⟨o, rfl⟩ := pl_surjective₃ V
  cases o with
  | none => exact ⟨none, (overPt_iff_eq_pointToPlace none none).2 rfl⟩
  | some u => obtain ⟨c, hc⟩ := over_some u; exact ⟨some c, hc⟩

end RationalPlacesOverPoints
end HR
end G
end PadicSections
