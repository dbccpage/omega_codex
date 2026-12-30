import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroFamily
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.CoefficientTransport

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace FrobeniusOnClosureConstants

open B

variable {p : ℕ} {K : Type} [Field K]

theorem mem_constantField_iff (hp : p.Prime) (hc : CharP (HE.Cl K) p) {x : HE.Cl K} :
    x ∈ kF (K := K) p ↔ x ∈ HE.kSet (K := K) p :=
  ⟨FrobeniusFixedConstants.mem_kF hp hc, fun h => Subfield.subset_closure h⟩

theorem frobenius_apply_constantField (hp : p.Prime) (hc : CharP (HE.Cl K) p) {g : HE.GK K} {u : ValuationSubring (HE.Cl K)}
    {d : ℕ} (hF : HE.Fr p g u d) (x : kF (K := K) p) : g x = (x : HE.Cl K) ^ (p ^ d) := by
  haveI := hc
  exact FrobeniusOnRoots.fr_const hp hF (FrobeniusFixedConstants.mem_kF hp hc x.2)

theorem keep_pow {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : ∀ a, g a ∈ u ↔ a ∈ u) :
    ∀ j : ℕ, ∀ a, (g ^ j) a ∈ u ↔ a ∈ u
  | 0 => fun a => by simp
  | j + 1 => fun a => by rw [pow_succ, AlgEquiv.mul_apply, keep_pow h j, h]

theorem act_eq {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : ∀ a, g a ∈ u ↔ a ∈ u) :
    HE.act g u = u := by
  ext a
  simp only [HE.act, ValuationSubring.mem_comap]
  rw [← h]
  simp

theorem fr_fix {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} {d : ℕ} (hF : HE.Fr p g u d) (j : ℕ) :
    HE.act (g ^ j) u = u :=
  act_eq (keep_pow hF.2.1 j)

theorem act_one (u : ValuationSubring (HE.Cl K)) : HE.act (1 : HE.GK K) u = u :=
  act_eq (fun a => by simp)

theorem act_mem {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (a : HE.Cl K) :
    g a ∈ HE.act g u ↔ a ∈ u := by
  simp [HE.act, ValuationSubring.mem_comap]

section Tr

variable (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p)

theorem galoisTransport_eq_ratFuncPlaceTransport (g : HE.GK K) : trG hk g = RatFuncPlaceTransport.tT (kEq hk g) := rfl

theorem kEq_val (g : HE.GK K) (x : kF (K := K) p) : ((kEq hk g x : kF (K := K) p) : HE.Cl K) = g x := rfl

theorem kEq_one (x : kF (K := K) p) : kEq hk 1 x = x := by ext; rfl

end Tr

end FrobeniusOnClosureConstants
end HR
end G
end PadicSections
