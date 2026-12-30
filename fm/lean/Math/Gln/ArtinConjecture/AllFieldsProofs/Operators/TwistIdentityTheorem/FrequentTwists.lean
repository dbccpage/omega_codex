import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.AbstractRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Topology
namespace ArtinAllFieldsProofs.EmbeddingSeparation
open ArtinAllFields.EF.Op
open ArtinSoluble (IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {G : Type} [CommGroup G]
  [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Site K E}

theorem frequently_along_finiteOrder_twist (hS : S.IsUniv) (F : Model 𝔈 K) (s : Bool) (N : ℕ) [NeZero N] :
    ∃ δ₀ : Chars G ℂ_[p], ∀ (Q : Chars G ℂ_[p] → Prop),
      (∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s (triv N) y.1.χ → Q y.2) →
        ∀ ξ, IsOfFinOrder ξ → ∃ᶠ χ in E.along (δ₀ * ξ), Q χ := by
  obtain ⟨δ, hδ⟩ := hS.exists_character_weights_eq (fun _ => (N : ℤ))
  obtain ⟨z, l⟩ := hS.exists_tendsto 𝔈
  refine ⟨δ, fun Q e ξ k => ?_⟩
  have h1 : ∃ᶠ n in atTop, Q (E.θ z (2 * n) * (δ * ξ)) :=
    ((eventually_inf_principal.1 ((l (δ * ξ)).eventually e)).mono fun n a =>
      a (hδ ξ k _ _).1 ⟨(hδ ξ k _ _).1, fun i => by rw [(hδ ξ k z (2 * n)).2]; simp [triv]⟩).frequently
  exact (E.tendsto_along z (δ * ξ)).frequently ((tendsto_id.const_mul_atTop' two_pos).frequently h1)

end ArtinAllFieldsProofs.EmbeddingSeparation
