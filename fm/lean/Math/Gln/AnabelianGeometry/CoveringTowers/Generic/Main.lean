import Gln.AnabelianGeometry.CoveringTowers.Generic.Members
import Gln.AnabelianGeometry.CoveringTowers.Generic.Realization

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open Generic

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem realizationStep (h : Standing ρ X) : RealizationStep ρ X := fun hk _ hV =>
  ⟨nonempty_realization h hV hk, exists_transition h hV⟩

theorem genericStep (h : Standing ρ X) : GenericStep ρ X := fun hk _ hV =>
  ⟨fun U => generically_isIrreducibleCharacter h hV (nonempty_realization h hV hk U).some,
    fun _ hW => ⟨eventuallyEq_of_isGenericTwist h hV hW,
      fun heq U => generically_twist h hV hW (nonempty_realization h hW hk U).some (heq U)⟩⟩

end MainClauses.AnabelianReciprocity.Tower
