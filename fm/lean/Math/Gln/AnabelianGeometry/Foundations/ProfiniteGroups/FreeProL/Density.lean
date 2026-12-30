import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Statement
import Gln.AnabelianGeometry.Foundations.FreeProPGroup.BurnsideBasis

namespace PadicSections
namespace G

theorem cgA1Dense_holds : PadicSections.G.DenseOfSeparatingCharacters := by
  intro l G _ _ _ _ _ d hl hP x hx
  have : Fact l.Prime := ⟨hl⟩
  have hPP : PadicSections.IsProP l G :=
    { grp := inferInstance
      compact := inferInstance
      t2 := inferInstance
      td := inferInstance
      pgroup := by
        intro U hU hUo
        obtain ⟨k, hk⟩ := hP U hU hUo
        exact IsPGroup.of_card (n := k) (by rw [← hk]; rfl) }
  refine PadicSections.U.FreeGenBurnside.burnside l G hPP (Fin d) x ?_
  intro χ hχ h1 g
  have ho : IsOpen ((χ.comp (⊤ : Subgroup G).subtype).ker : Set (⊤ : Subgroup G)) := by
    have : (((χ.comp (⊤ : Subgroup G).subtype).ker : Subgroup (⊤ : Subgroup G)) :
        Set (⊤ : Subgroup G)) = Subtype.val ⁻¹' (χ.ker : Set G) := by
      ext y; simp [MonoidHom.mem_ker]
    rw [this]
    exact hχ.preimage continuous_subtype_val
  have ho1 : IsOpen (((1 : (⊤ : Subgroup G) →* Multiplicative (ZMod l)).ker :
      Subgroup (⊤ : Subgroup G)) : Set (⊤ : Subgroup G)) := by
    simp [MonoidHom.ker_one]
  have heq := hx ⟨χ.comp (⊤ : Subgroup G).subtype, ho⟩ ⟨1, ho1⟩ (fun i => by
    simpa using h1 i)
  have := congrArg (fun f : CgChar l (⊤ : Subgroup G) => f.1 ⟨g, Subgroup.mem_top _⟩) heq
  simpa using this

end G
end PadicSections
