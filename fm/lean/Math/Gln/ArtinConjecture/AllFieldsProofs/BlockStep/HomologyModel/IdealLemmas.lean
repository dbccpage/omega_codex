import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.StageTransferMaps
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.ChangeOfRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]

theorem ind_sub_one_mem {𝔯' 𝔯 : Rings p W} (φ : 𝔯'.Hom 𝔯) {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {G : Set StageIndex₂}
    (hG : G ∈ (StageUltrafilter₃ : Filter StageIndex₂)) [DecidablePred (· ∈ G)] {𝔞 : Ideal (StageRingProduct 𝔯.R)} (h𝔞 : ∀ a, f' (𝔯'.x a) = 0 → φ.sq a ∈ 𝔞) :
    ind G (fun i : StageIndex₂ => 𝔯.R i.1) - 1 ∈ 𝔞 := by
  have e : ind G (fun i : StageIndex₂ => 𝔯.R i.1) - 1 = φ.sq (ind G (fun i : StageIndex₂ => 𝔯'.R i.1) - 1) := by
    ext i
    simp only [ind, Pi.sub_apply, Pi.one_apply, Rings.Hom.sq, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    split_ifs <;> simp
  rw [e]
  refine h𝔞 _ ?_
  have : 𝔯'.x (ind G (fun i : StageIndex₂ => 𝔯'.R i.1) - 1) = 0 := by
    rw [(𝔯'.lim.ker.choose_spec.choose_spec.2 _)]
    intro n
    filter_upwards [hG] with i hi
    simp [ind, hi]
  rw [this, map_zero]

end ArtinAllFieldsProofs.StageRingChange
