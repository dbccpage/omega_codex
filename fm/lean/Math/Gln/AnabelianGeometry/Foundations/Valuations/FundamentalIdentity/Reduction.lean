import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.LocalDegree

noncomputable section

namespace PadicSections.G.FundamentalIdentityReduction

open HE PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory PadicSections.G.FrobeniusCongruenceExponent PadicSections.G.InertiaSubgroupAtPlace PadicSections.G.ValuationActionOrbits

def SumSt : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K],
  IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)), IsOpenGaloisSubgroup₂ H → ∀ s : ClosureValuationSubring K, s ≠ ⊤ →
    ∀ H' ≤ H, IsOpenGaloisSubgroup₂ H' → ∑ᶠ (o : PlaceOrbitQuotient H') (_ : ∃ g ∈ H, act g s = o.out),
      ee H' o.out * dg p H' o.out = H'.relIndex H * (ee H s * dg p H s)

theorem e1_of (hS : SumSt) : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.E1 := by
  intro l p _ ka K _ _ _ hB H hO
  obtain ⟨hp, -, hfin, -, hK⟩ := id hB
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1, h2⟩ := charP_cl hB
  haveI : CharP K p := h1
  haveI : CharP (Cl K) p := h2
  refine ⟨fun n => fin_orbits (p := p) hK H hO n, fun s hs => ?_⟩
  haveI := PadicSections.G.finite_residueField_below hK s hs
  have hex := ex_fr (p := p) H hO s
  obtain ⟨-, hfH, hfF⟩ := frobeniusDegree_spec H s hex
  exact ⟨hfH, hfF, ramificationIdx_ne_zero_of_open H hO s, fun g => mem_inertia_iff_inertAt (p := p) s g, div_clause H s hex,
    hS l p ka K hB H hO s hs⟩

end PadicSections.G.FundamentalIdentityReduction
