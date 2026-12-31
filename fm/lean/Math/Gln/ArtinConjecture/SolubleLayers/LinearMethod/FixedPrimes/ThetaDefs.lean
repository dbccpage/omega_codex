import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TwistedFamilyDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Functions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Maps
noncomputable section
namespace ArtinSoluble.L.Fix
open Fam (Forms Values)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} (V : Values B W) {K : LimitField p} [B.Over K.toSubgroup]
  {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] (X : Forms B W K Λ)

variable (B) in
theorem isHom_ofCl (S : Lev K) : (Fam.edge B K S.S).IsHom (S.edge B) (Torus.ofCl _ _) := by
  refine ⟨fun d hd => ?_, fun d _ => ?_⟩
  · refine (iSup₂_le fun w hw => ?_ : unitsIn (toCl K.toSubgroup S.S) (pPlaces p) ≤
      (unitsIn (toTorus K.toSubgroup S.S) (pPlaces p)).comap (Torus.ofCl _ _).toMonoidHom) hd
    rintro _ ⟨g, hg, rfl⟩
    exact Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨g, hg, rfl⟩)
  · obtain ⟨g, rfl⟩ := toCl_surjective _ _ d
    rw [Torus.ofCl_toCl, Base.edge_ℓ, Base.edge_ℓ, Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply]

def theta (S : Lev K) : 𝔸 B Λ S := Edge.map (isHom_ofCl B S) (.id Λ) (V.Θ X 1 S.S true)

structure Carries (H : Place p → Polynomial Λ) (S₁ : Set (Place p)) : Prop where
  level : X.S₀ ⊆ S₁
  has : ∀ (S) [Fact (IsLevel K.toSubgroup S)], S₁ ⊆ S → V.HasΘ X 1 S
  euler : ∀ w ∉ S₁, X.Euler 1 w (H w)

end ArtinSoluble.L.Fix
