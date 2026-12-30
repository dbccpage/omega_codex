import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.EfAuto.fa

theorem Step1J_holds : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.Step1J := by
  intro zero ord sharp deep algMod tower whole offPl offOrd offCone offLat
    p _ D 𝔫 V S dp 𝒱' δ x lift hoff wt L const occ ι hι lat
  obtain ⟨V', jB, aa, set_eq, jB_eq, hord⟩ := offPl p D 𝔫 V S dp δ x lift hoff wt L const
  exact sharp p D 𝔫 S _ _ L.y.st _ x (deep zero p D 𝔫 V S dp δ x L const _
    (tower p D 𝔫 V S δ x L const dp algMod 𝒱')
    (whole p D 𝔫 V S δ x 0 L 𝒱' (offOrd ord algMod p D 𝔫 V S δ x L const dp 𝒱' V' set_eq jB aa hord
      (offCone p D 𝔫 V S δ x L 𝒱' V' jB aa
        (offLat p D 𝔫 V S δ x L const 𝒱' V' set_eq jB jB_eq ι lat)))))

end ArtinAllFieldsProofs.EfAuto.fa
