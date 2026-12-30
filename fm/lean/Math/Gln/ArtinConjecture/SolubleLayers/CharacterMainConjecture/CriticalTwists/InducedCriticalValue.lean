import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Induced
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.BoundedHolomorphicRing

noncomputable section
namespace ArtinSoluble.C.Crit
open Mix Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  {F : Z.Flip B} {𝒞 : Z.Coeffs B} {τ : GQ} {A ν : Type} [CommRing A] [Fintype ν] [DecidableEq ν] {X : Z.Family B L A} {κ : GQ → Finset ℤ}
  (Θ : Z.Flipped X 𝒞 F κ) {y : A →+* 𝒞.C} (hy : 𝒞.emb.comp y ∈ X.pts) {η : Twist L}
include Θ hy

open scoped SpreadingBranches in
theorem sums_series (hT : IsLevel L T) (h0 : X.S₀ ⊆ T) (h : F.MemTwistComponent κ τ T η) {γ : Coords L σ} (tame : IsTame T γ) (ξ : P.Chars p σ) :
    Sums ((Θ.series y τ T η γ).map 𝒞.emb) ξ (𝒞.emb (Θ.val y τ T (η * ξ.comp γ) 1)) := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, e⟩ := HolomorphicIdentity.theta_series (γ := γ) Θ hy hT h0 h fun w n g m => by
    by_cases k : w ∈ T
    · exact tame.triv w (F.mix_subset (by_contra fun x => n ⟨k, x⟩)) g (w.I_le_D m)
    · exact tame.unr w k g m
  rw [e]
  exact ⟨b, (P.Disc.hasSum_ev b ξ).congr_fun fun m => by rw [Finsupp.prod_pow]; rfl⟩

end ArtinSoluble.C.Crit
