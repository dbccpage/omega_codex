import Gln.ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.RegularQuotient
set_option autoImplicit false

namespace ArtinAllFieldsProofs.HomStack

open IsLocalRing

theorem global {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {n : ℕ} {x : A}
    (hx : x ∈ maximalIdeal A) (reg : IsSMulRegular A x)
    (h : ∀ (N : Type) [AddCommGroup N] [Module (A ⧸ Ideal.span {x}) N] [Module.Finite (A ⧸ Ideal.span {x}) N],
      HasFiniteFreeResolution₂ (A ⧸ Ideal.span {x}) N n)
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] : HasFiniteFreeResolution₂ A M (n + 1) := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' A M
  refine ⟨inferInstance, r, f, hf, ?_⟩
  have hK : IsSMulRegular (LinearMap.ker f) x := by
    intro a b hab
    apply Subtype.ext
    have h1 : x • (a : Fin r → A) = x • (b : Fin r → A) := congrArg Subtype.val hab
    funext i
    exact reg (congrFun h1 i)
  exact HasFiniteFreeResolution₂.hasFiniteFreeResolution_of_quotient_regular hx reg hK (h _)

end ArtinAllFieldsProofs.HomStack
