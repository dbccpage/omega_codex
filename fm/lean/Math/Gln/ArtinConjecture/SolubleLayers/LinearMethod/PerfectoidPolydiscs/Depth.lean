import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Depth.Fibration
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))}
variable (Λ) in
theorem deep_apart (J : Type) [Fintype J] : Deep (Apart Λ J) (Fintype.card J) := DepthOfSections.apart
theorem FarguesFontaineRing.deep (hV : V ⊆ Apart Λ _) (hs : IsSpace V) {m : ℤ} (h : Deep V m) {A : Set Kˣ} (hA : A = .univ ∨ A = {1}) :
    Deep (𝔅.X A V) (m + dimSubLegCount F N) := by
  have d := DepthOfSections.deep_univ 𝔅 hV ⟨hs, h⟩; have l : V ⊆ NonzeroLegsLocus Λ _ := fun _ m => (hV m).1
  obtain rfl | rfl := hA; · exact d
  rw [𝔅.X_eq l, ← Units.val_injective.preimage_image {1}, Set.image_singleton]
  exact DepthOfSections.deep_eq (Units.continuous_val.comp_continuousOn (𝔅.continuousOn_nu l)) ⟨𝔅.isSpace isClosed_univ l hs, d⟩ _
end ArtinSoluble.L.BerkovichSpaces
