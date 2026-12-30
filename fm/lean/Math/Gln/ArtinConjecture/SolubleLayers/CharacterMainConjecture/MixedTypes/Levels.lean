import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.DistinctLeadingPrimes.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Directions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GaloisFormGerms

noncomputable section
namespace ArtinSoluble.C.Mix
open Iwasawa System Expansion PowerSeries Lines
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K)

include hp ht hK

variable (W) in
theorem exists_separates (hT : IsLevel K T) {𝒳 : Set (K.toSubgroup →* (𝕌 p)ˣ)} (fin : 𝒳.Finite) (lev : ∀ χ ∈ 𝒳, Lev t T χ)
    (g : K.toSubgroup) (e : eps p g = 1) (ne : ∀ χ ∈ 𝒳, χ g ≠ 1) : ∃ U, Separates t T U W 𝒳 :=
  DistinctLeadingPrimes.main hp ht hK hT fin lev g e ne

variable (W) in
theorem exists_exact_order (hP : ∀ U, IsLevel K.toSubgroup U → (etale t U).Nonempty → t.HasPole K U) :
    ∃ U, IsLevel K.toSubgroup U ∧ (∀ w ∈ U \ pPlaces p, w.IsDeep K) ∧ (etale t U).Nonempty ∧
    ∃ l ∈ V t K U, l ≠ 1 ∧ ¬ X ^ nPrimes K.toSubgroup (etale t U) ∣ xiGerms t W K U 1 l := by
  obtain ⟨U, hU, deep, et, l, hl, l1, H⟩ := exists_thetaZeroGerms_ne hp ht hK
  obtain ⟨r, hr, ne⟩ := H (hP U hU et)
  obtain ⟨u, -, h⟩ := pole W hp ht hK hU (hP U hU et)
  obtain ⟨c, a, b⟩ := h l hl
  rw [hr] at a b
  refine ⟨U, hU, deep, et, l, hl, l1, fun d => ne (a.coeff.trans ?_)⟩
  rw [← b.coeff, X_pow_dvd_iff.1 d _ (by omega), mul_zero]

theorem exists_two_dirs (hS : IsLevel K S) : ∃ (U : Set (Place p)) (l m : Dir p (Cl K.toSubgroup U)), Wide t K U ∧ l ∈ V t K U ∧
    (∀ w ∈ U \ pPlaces p, w.IsDeep K) ∧ (∀ w ∈ S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ m (toCl _ U g) = .ofAdd 1) ∧
    ∀ D ∈ special t, ∃ g h : K.toSubgroup, ↑g ∈ D ∧ ↑h ∈ D ∧ l (toCl _ U g) = .ofAdd 1 ∧ m (toCl _ U g) = 1 ∧ m (toCl _ U h) = .ofAdd 1 :=
  exists_two_directions hp ht hK hS

end ArtinSoluble.C.Mix
