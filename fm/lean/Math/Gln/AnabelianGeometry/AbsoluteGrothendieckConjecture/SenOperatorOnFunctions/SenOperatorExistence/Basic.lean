import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.RelatorFixed
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem padicIntToComplexPadic_injective₂ : Function.Injective (padicIntToComplexPadic p) := by
  intro x y h
  rw [padicIntToComplexPadic_eq_algebraMap, padicIntToComplexPadic_eq_algebraMap] at h
  exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective h)

variable {p}

def ext_sat {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (S : Submodule ℤ_[p] M) :
    Submodule ℤ_[p] M where
  carrier := {z | ∃ c : ℤ_[p], c ≠ 0 ∧ c • z ∈ S}
  add_mem' := by
    rintro x y ⟨c, hc, hx⟩ ⟨d, hd, hy⟩
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have e : (c * d) • (x + y) = d • (c • x) + c • (d • y) := by
      rw [smul_add, smul_smul, smul_smul, mul_comm d c]
    rw [e]
    exact S.add_mem (S.smul_mem d hx) (S.smul_mem c hy)
  zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact S.zero_mem⟩
  smul_mem' := by
    rintro r x ⟨c, hc, hx⟩
    refine ⟨c, hc, ?_⟩
    rw [smul_comm]
    exact S.smul_mem r hx

theorem ext_le_sat {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (S : Submodule ℤ_[p] M) :
    S ≤ ext_sat S := fun z hz => ⟨1, one_ne_zero, by rwa [one_smul]⟩

theorem ext_sat_div {M : Type} [AddCommGroup M] [Module ℤ_[p] M] {S : Submodule ℤ_[p] M}
    {c : ℤ_[p]} {w : M} (hc : c ≠ 0) (h : c • w ∈ ext_sat S) : w ∈ ext_sat S := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e * c, mul_ne_zero he hc, by rw [mul_smul]; exact h⟩

theorem padicIntToComplexPadic_mem_span {J X : Type} (μ : X → J → ℤ_[p]) {z : J → ℤ_[p]}
    (hz : z ∈ Submodule.span ℤ_[p] (Set.range μ)) :
    (fun j => padicIntToComplexPadic p (z j)) ∈
      Submodule.span ℂ_[p] (Set.range fun (y : X) (j : J) => padicIntToComplexPadic p (μ y j)) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact Submodule.subset_span ⟨y, rfl⟩
  | zero =>
    have e : (fun j : J => padicIntToComplexPadic p ((0 : J → ℤ_[p]) j)) = 0 := by funext j; simp
    rw [e]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have e : (fun j => padicIntToComplexPadic p ((x + y) j)) = (fun j => padicIntToComplexPadic p (x j)) + fun j => padicIntToComplexPadic p (y j) := by
      funext j; simp
    rw [e]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : (fun j => padicIntToComplexPadic p ((r • x) j)) = padicIntToComplexPadic p r • fun j => padicIntToComplexPadic p (x j) := by
      funext j; simp
    rw [e]; exact Submodule.smul_mem _ _ hx

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.SenOperatorExistence
