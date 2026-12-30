import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.MochizukiHomTheorem
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.GeometricFundamentalGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open SectionsAndComplements.FunctionField₂ Layers.SectionInertia

theorem section_hom : SectionsAndComplements.FunctionField₂.MochizukiHomTheorem := by
  intro K F Y _ _ _ _ _ _ S ι ι' α hF hnonab hY hS hplaces hsurj hconst
  obtain ⟨A, hA, hunr⟩ := exists_generators hY hS hplaces
  let φ := α.toMonoidHom.comp (resPi K Y S)
  have hφ : φ.range = ⊤ := φ.range_eq_top.2 (hsurj.comp resPi_surjective)
  have hker : (resPi K F ∅).ker = (ProPGrothendieck.NuS (img K F) ∅ Set.univ).map (ProPGrothendieck.Ge _).subtype := by
    rw [kernel_eq_inertiaHull]
    exact ker_resPi
  obtain ⟨f, ⟨θ, -, hθf, hθ⟩, -⟩ := ProPGrothendieck.hs_main 3 Set.univ K _ _ (FundamentalGroupOutside K F ∅) (img K Y) (img K F) ∅ A
    ((constEquiv ι).symm.trans (constEquiv ι')) φ (resPi K F ∅) (by decide) trivial
    (exists_padic_field 3 K) hA hF.fg_img hF.trdeg_img Set.finite_empty (continuous_resPi K F ∅)
    resPi_surjective hker (exists_commutator_notMem hnonab Nat.prime_three)
    (α.continuous.comp (continuous_resPi K Y S)) (hφ ▸ isOpen_univ)
    (fun V hK hV s hs => (congrArg α (hunr V hK hV s hs)).trans (map_one α))
    (constEquiv_trans_equivariant ι ι' α.toMonoidHom hconst)
  exact exists_equivariant α.toMonoidHom θ (fun z => hθf z ▸ (f z).2) hθ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
