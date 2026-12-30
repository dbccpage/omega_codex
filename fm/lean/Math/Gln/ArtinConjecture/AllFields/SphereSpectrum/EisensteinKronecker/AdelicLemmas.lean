import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Adeles.Characters
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Adeles.KroneckerTrace
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.KroneckerKernel
noncomputable section
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open PerfectRings
open scoped Classical
open ArtinSoluble.Z.K (Af Pl idem CMTypeData Witt)
variable {p : ℕ} [Fact p.Prime] {E k : Type} (J : Type) [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Field k] [CharP k p]
  [TopologicalSpace k] [DiscreteTopology k]

theorem exists_tr [Nonempty J] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {f : Witt p →+* k} (q : Kron.IsQuad X χ) (κ : Kron p 1 X.conn (f.toMonoidHom.comp χ)) :
    ∃ tr, IsTr (𝔟 := half X.connᶜ) (J := J) (inverseDetCharacter (f.toMonoidHom.comp χ)) (Fintype.card J) tr := AdelicCharacters₂.exists_tr κ (AdelicCharacters₂.nz_all κ (top_ne q κ) rfl)

theorem exists_generates (T : Set (Pl E)) : ∃ s : Finset (J → half T), Generates s ∧ ∀ u ∈ s, ∃ v : J → E, line (half T) v 1 = u := AdelicCharacters₂.exists_generates T

variable (p k) {J} in
theorem forall_char_iff [IsAlgClosed k] {T : Set (Pl E)} (l : J → half T) :
    (∀ ξ : AddChar (J → half T) k, Continuous ξ → ξ l = 1) ↔ ∀ i, idem (ArtinAllFields.Cx.wild p E)ᶜ * (l i).1 = 0 := (AdelicCharacters₂.forall_char_iff (p := p) l).trans (AdelicCharacters₂.pPrimary_iff_idempotent_mul_eq_zero l)

theorem conn_subset_wild (X : CMTypeData E p) : X.conn ⊆ ArtinAllFields.Cx.wild p E := AdelicCharacters₂.conn_subset_wild X

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
