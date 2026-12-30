import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.FunctionalEquationDescent
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Norm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.LevelDescent₂
open IsLocalRing Polynomial

variable {p : ℕ} [Fact p.Prime] {G H A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A] {E : Edge p G} {E' : Edge p H} {φ : G →ₜ* H}

variable {F F' : E.𝔸 A}

variable {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L : LimitField p} [B.Over L.toSubgroup] {S U U' U₁ U₁' : Set (Place p)}
  [Fact (IsLevel L.toSubgroup U)] [Fact (IsLevel L.toSubgroup U')] [Fact (IsLevel L.toSubgroup U₁)] [Fact (IsLevel L.toSubgroup U₁')]

variable (B) (η : Cl L.toSubgroup S →* Aˣ) (hη : ∀ g, (η g : A) - 1 ∈ maximalIdeal A)

theorem norm_centre (hV : V.Laws) {Y : Forms B W L A} {ν Θ F w P} {φ : L.toSubgroup} (h : V.IsΘ Y ν U' Θ) (k : V.IsΘ Y ν U F) (hw : w ∉ U)
    (e : U' = U ∪ w.prime L) (hφ : w.IsFrob L φ) (hP : Y.Euler ν w P) (one : η (toCl _ S φ) = 1) (s : S ⊆ U) (le : U ⊆ U') (t) :
    down B le_rfl le (.id A) (centre B η hη (s.trans le) (Θ t)) = eul _ P (toCl _ U φ) * centre B η hη s (F t) := by
  rw [map_twist _ _ _ (η.comp (Cl.map le_rfl s).toMonoidHom) fun _ => hη _, h.norm hV hw e hφ k hP le t, map_mul, twist_eul]
  · simpa [map_toCl] using one
  · exact (toCl_surjective _ _).forall.2 fun g => by simp [map_toCl]

end ArtinSoluble.L.Fam.LevelDescent₂
