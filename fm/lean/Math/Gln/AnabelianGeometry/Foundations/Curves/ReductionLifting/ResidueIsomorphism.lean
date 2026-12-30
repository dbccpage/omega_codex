import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.DegreeOne
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.RiemannRochGenus
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTransport.FunctionField

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
  {Fb' : Type} [Field Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']

def GoodReductionCompEquiv (G : GoodRed E O F Fb) (e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb') :
    GoodRed E O F Fb' where
  A := G.A
  int_iff := G.int_iff
  val_surj := G.val_surj
  res := (e.toRingEquiv.toRingHom).comp G.res
  res_surj := e.surjective.comp G.res_surj
  res_eq_zero a := by
    rw [← G.res_eq_zero a]
    simp
  res_const c hc := by
    simp only [RingHom.comp_apply]
    rw [G.res_const c hc]
    exact e.commutes _
  genus := G.genus
  fun_F := G.fun_F
  isFunField_reduction := isFunField_of_algEquiv e G.isFunField_reduction
  genus_F := G.genus_F
  isGenus_reduction := isGenus_of_algEquiv e G.isGenus_reduction

theorem goodReductionCompEquiv_ring (G : GoodRed E O F Fb) (e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb') :
    (GoodReductionCompEquiv G e).A = G.A := rfl

theorem goodReductionCompEquiv_red (G : GoodRed E O F Fb) (e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb')
    (f : F) : (GoodReductionCompEquiv G e).red f = e (G.red f) := by
  by_cases h : f ∈ G.A
  · rw [Defs_red_mem G h, Defs_red_mem (GoodReductionCompEquiv G e) h]
    rfl
  · unfold GoodRed.red
    rw [dif_neg h, map_zero]
    exact dif_neg (show f ∉ (GoodReductionCompEquiv G e).A from h)

theorem noDefect_goodReductionCompEquiv (G : GoodRed E O F Fb) (e : Fb ≃ₐ[IsLocalRing.ResidueField O] Fb')
    (h : G.NoDefect) : (GoodReductionCompEquiv G e).NoDefect := by
  obtain ⟨x, hx, htr, hpos, hfr⟩ := h
  refine ⟨x, hx, ?_, hpos, ?_⟩
  · rw [goodReductionCompEquiv_red]
    intro halg
    exact htr ((isAlgebraic_algHom_iff e.toAlgHom e.injective).1 halg)
  · rw [hfr, goodReductionCompEquiv_red]
    exact finrank_adjoin_simple_algEquiv e _

end G
end PadicSections
