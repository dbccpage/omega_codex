import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.LeibnizProductDerivative
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.PadicTwist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k : Kind O D}
  {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B] [Algebra O B]

theorem c3_der_leib (τ : Line k S) {χ : τ.T.LevelClassGroup →* Oˣ} {Q : Polynomial R} {α : E.Λ} (y : Tay E B R)
    {a a₁ θ' : MC.𝔸 B τ.T'.LevelClassGroup}
    (hL : ∀ A : τ.T'.LevelClassGroup → E.Λ, (∀ x y, A (x * y) = A x + A y) →
      (∀ n : ℕ, ∃ U : OpenSubgroup τ.T'.LevelClassGroup, ∀ u ∈ U, A u ∈ maximalIdeal E.Λ ^ n) →
        integ (y.f ∘ meas a) (fun g => A g • τ.twist χ Q α g) =
          integ (y.f ∘ meas θ') (τ.twist χ Q α) * integ (y.f ∘ meas a₁) (fun g => A g • τ.twist χ Q α g))
    (ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) :
    τ.der χ (y.f ∘ meas a) Q α ξ = integ (y.f ∘ meas θ') (τ.twist χ Q α) * τ.der χ (y.f ∘ meas a₁) Q α ξ := by
  obtain ⟨hA, hAc, -⟩ := twist_props (p := p) (E := E) ξ
  have hsm : (fun g => padicIntHom p O (ξ g).toAdd • τ.twist χ Q α g) =
      fun g => algebraMap O E.Λ (padicIntHom p O (ξ g).toAdd) • τ.twist χ Q α g :=
    funext fun g => (algebraMap_smul E.Λ _ _).symm
  unfold Line.der
  rw [hsm]
  exact hL _ hA hAc

theorem c3_isCont_comp {R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') {G : Type} [CommGroup G] [TopologicalSpace G] {F : G →* R} (c : IsCont E.Λ F) :
    IsCont E.Λ ⇑(f.toRingHom.toMonoidHom.comp F) :=
  c.map (f.restrictScalars E.Λ).toLinearMap

theorem c3_res_commutes {R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') (c : O) : f (algebraMap O R c) = algebraMap O R' c :=
  (Scal.res f).commutes c
end ArtinAllFieldsProofs.KuranishiAtP
