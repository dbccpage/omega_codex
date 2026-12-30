import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.FiniteDomination.Statements

set_option autoImplicit false

namespace ArtinAllFieldsProofs.Dim
open Matrix ArtinSoluble.L.Op.FiniteDomination ArtinSoluble.Z.K ArtinSoluble.Z.K.Ad

theorem DomHDJoin_holds : DomHDJoin := by
  intro hl hs hr G 𝒜 Γ _ _ _ ⟨D⟩ a ι inj fix
  obtain ⟨L, F, hF⟩ := hl G 𝒜 Γ D a ι inj fix
  obtain ⟨φ, h1, h2⟩ := hs Γ F L hF
  exact ⟨L, hr Γ _ φ L h1 h2⟩

theorem BridgeJoin_holds : BridgeJoin := by
  intro hd hst hdh N
  let _ := levelThreeCosetAction N
  obtain ⟨D⟩ := hd N
  refine hdh (GL (Fin N) ℚ) _ (Gamma3 N) ⟨D⟩ (levelThreeBasePoint N)
    ((GeneralLinearGroup.map (Int.castRingHom ℚ)).comp (Gamma3 N).subtype) ?_ (fun γ => hst N γ γ.2)
  intro x y h
  apply Subtype.ext; apply Units.ext; ext i j
  have := congrArg (fun g : GL (Fin N) ℚ => (g : Matrix (Fin N) (Fin N) ℚ) i j) h
  simpa using this

theorem Dom3Join_holds : Dom3Join := by
  intro ho hc hf N
  let _ := levelThreeCosetAction N
  exact adelic (hc N) (ho N) (fun γ b => rfl) (hf N)

end ArtinAllFieldsProofs.Dim
