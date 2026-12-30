import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.fa
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L

theorem Step12J_holds : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.Step12J := by
  intro h1 h2 w3 p _ D 𝔫 V S deep 𝒱' δ x hx unr wt L hc hO ι hι hY
  refine h1 p D 𝔫 V S deep 𝒱' δ x hx unr wt L hc hO ι hι
    (h2 w3 p D 𝔫 S ι x hY L.E L.B L.b (L.f.comp (Sh.lim L.B)) hc.1 fun a => ?_)
  exact (congrArg L.f (Sh.lim_red L.B fun _ => a)).trans (L.f_eq a)

end ArtinAllFieldsProofs.EfAuto.fa
