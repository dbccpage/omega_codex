import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.WildPlaces.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.WildPlacesOffBlock
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule ArtinAllFieldsProofs.EfAuto.WildPlacesOffBlockParts

theorem part2 : IntegersMapIntoFamily := by
  intro p _ E B b K hK
  have hn (a : NormalClosureIntegers K) : ‖(a : PadicAlgCl p)‖ ≤ 1 := by
    have h := (Subring.mem_inf.1 a.2).2
    have h' : ‖(algebraMap (PadicAlgCl p) ℂ_[p] (a : PadicAlgCl p))‖ ≤ 1 := h
    calc ‖(a : PadicAlgCl p)‖ = ‖((a : PadicAlgCl p) : ℂ_[p])‖ := (PadicComplex.norm_extends p _).symm
      _ ≤ 1 := h'
  let i : NormalClosureIntegers K →+* IntegerSubring₂ E :=
    { toFun := fun a => ⟨a, hK a a.2, hn a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ⟨(algebraMap (IntegerSubring₂ E) B).comp i, fun a => b.lin (i a)⟩

end ArtinAllFieldsProofs.EfAuto.WildPlacesOffBlock
