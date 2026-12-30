import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.Defs
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.FunctionField
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.RiemannInequality

namespace PadicSections
namespace H

open PadicSections.B

theorem artinSchreier_genus : ArtinSchreierGenusFormula := by
  intro q _ k _ _ _ _ hq2
  have hp : q.Prime := Fact.out
  have hodd : Odd q := hp.odd_of_ne_two hq2
  have hq' : q = 2 * (q / 2) + 1 := by have := Nat.odd_iff.mp hodd; omega
  have hF : IsFunField k (ArtinSchreierFunctionField q k) := artinSchreierFunctionField_isFunField q k hq2
  obtain ⟨⟨g, hg⟩, -⟩ := PadicSections.V.CBaseT_base k (ArtinSchreierFunctionField q k) hF
  have hlow := half_le_artinSchreier_genus hq2 (g : ℤ) hg
  obtain ⟨D0, hD0⟩ := hg.2
  have hup := artinSchreier_riemann_inequality hq2 hF hg D0
  have hgq : ((q : ℤ) - 1) / 2 = (g : ℤ) := by omega
  rw [hgq]
  exact hg

end H
end PadicSections
