import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.ValuationMembership

namespace PadicSections
namespace G
namespace HR

open B

variable {k' : Type} [Field k']

noncomputable def ratFuncCoeffEquiv₂ (si : k' ≃+* k') : RatFunc k' ≃+* RatFunc k' :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv si)

theorem ratFuncCoeffEquiv_X (si : k' ≃+* k') : ratFuncCoeffEquiv₂ si RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncCoeffEquiv₂, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

theorem ratFuncCoeffEquiv_algebraMap (si : k' ≃+* k') (c : k') :
    ratFuncCoeffEquiv₂ si (algebraMap k' (RatFunc k') c) = algebraMap k' (RatFunc k') (si c) := by
  rw [IsScalarTower.algebraMap_apply k' (Polynomial k') (RatFunc k'),
    IsScalarTower.algebraMap_apply k' (Polynomial k') (RatFunc k'), ratFuncCoeffEquiv₂,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp

theorem exists_cuspPlace_eq_comap {n : ℕ} (a : Fin n → Option k') (t : RatFunc k' ≃+* RatFunc k')
    (ρ : k' ≃+* k') (hX : t RatFunc.X = RatFunc.X)
    (hC : ∀ c, t (algebraMap k' (RatFunc k') c) = algebraMap k' (RatFunc k') (ρ c))
    (ha : ∀ i, Option.map ρ (a i) = a i) :
    ∀ V ∈ ptS a, ∃ V' ∈ ptS a, V'.1 = V.1.comap t.toRingHom := by
  rintro V ⟨i, hi⟩
  have mC : ∀ c : k', algebraMap k' (RatFunc k') c ∈ V.1.comap t.toRingHom := by
    intro c; rw [ValuationSubring.mem_comap]
    change t _ ∈ V.1; rw [hC]; exact V.2.1 _
  have nT : V.1.comap t.toRingHom ≠ ⊤ := by
    intro h; apply V.2.2; ext y
    simp only [ValuationSubring.mem_top, iff_true]
    have := h ▸ ValuationSubring.mem_top (t.symm y)
    rw [ValuationSubring.mem_comap] at this
    simpa using this
  refine ⟨⟨V.1.comap t.toRingHom, mC, nT⟩, ⟨i, ?_⟩, rfl⟩
  have hai := ha i
  revert hi hai
  cases a i with
  | none =>
    intro hi _
    change 1 < (V.1.comap t.toRingHom).valuation RatFunc.X
    rw [one_lt_valuation_iff_notMem, ValuationSubring.mem_comap]
    change t RatFunc.X ∉ V.1
    rw [hX, ← one_lt_valuation_iff_notMem]; exact hi
  | some c =>
    intro hi hai
    have hρ : ρ c = c := by simpa using hai
    have ht : t (RatFunc.X - algebraMap k' (RatFunc k') c) = RatFunc.X - algebraMap k' (RatFunc k') c := by
      rw [map_sub, hX, hC, hρ]
    change (V.1.comap t.toRingHom).valuation (RatFunc.X - algebraMap k' (RatFunc k') c) < 1
    change V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') c) < 1 at hi
    rw [valuationSubring_lt_one_iff_inv_notMem] at hi ⊢
    rw [ValuationSubring.mem_comap]
    change _ ∨ t _ ∉ V.1
    rw [map_inv₀, ht]; exact hi

end HR
end G
end PadicSections
