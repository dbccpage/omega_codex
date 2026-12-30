import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DefectlessStatements

noncomputable section

universe u

namespace PadicSections
namespace K

open B V Polynomial

theorem RDegDropT_tr {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F]
    [Algebra E F] {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (x : F) (hx : x ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red x)) : Transcendental E x := by
  intro halg
  obtain ⟨c, rfl⟩ := G.fun_F.2.2 _ halg
  have hc : c ∈ O := (G.int_iff c).1 hx
  apply htr
  rw [Defs_red_mem G hx, G.res_const c hc]
  exact isAlgebraic_algebraMap _

end K
end PadicSections
