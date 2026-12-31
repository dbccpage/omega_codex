import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.PrescribedValues
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G

open B

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem mem_labelledPlaces_iff_append {n r : ℕ} (S : Fin n → HPlace k L) (P : Fin r → HPlace k L) (V : HPlace k L) :
    V ∈ FrattiniFrame.labelledPlaces S P ↔ ∃ i, Fin.append S P i = V := by
  unfold FrattiniFrame.labelledPlaces
  constructor
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd r i, Fin.append_left S P i⟩
    · exact ⟨Fin.natAdd n j, Fin.append_right S P j⟩
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left a => left; exact ⟨a, (Fin.append_left S P a).symm⟩
    | right b => right; exact ⟨b, (Fin.append_right S P b).symm⟩

theorem injective_append_of_disjoint {n r : ℕ} {S : Fin n → HPlace k L} {P : Fin r → HPlace k L}
    (hS : Function.Injective S) (hP : Function.Injective P) (hd : ∀ j i, P j ≠ S i) :
    Function.Injective (Fin.append S P) := by
  intro i j h
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left a' => rw [Fin.append_left, Fin.append_left] at h; rw [hS h]
    | right b' => rw [Fin.append_left, Fin.append_right] at h; exact absurd h.symm (hd b' a)
  | right b =>
    induction j using Fin.addCases with
    | left a' => rw [Fin.append_right, Fin.append_left] at h; exact absurd h (hd b a')
    | right b' => rw [Fin.append_right, Fin.append_right] at h; rw [hP h]

theorem exists_towerPlace_over (S : Set (HPlace k L)) (V : HPlace k L) :
    ∃ W : towerPlace k L A l S, W.1.comap (algebraMap L _) = V.1 := by
  obtain ⟨W, hW⟩ := layerPlace_extends_to_tower (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) (bottomLayerPlace (A := A) (l := l) S V)
  refine ⟨W, ?_⟩
  rw [← bottomLayerPlace_comap (A := A) (l := l) S V, ← hW, ValuationSubring.comap_comap]
  rfl

theorem exists_character_prescribed_values_places (hb : twBase k L A l) (hFb : PadicSections.V.IsAlgebraicOverFiniteField k) (z : ℕ → k) (hz : twRoots k l z)
    (c : ℕ) (S : Set (HPlace k L)) (S' : Finset (HPlace k L)) (hS : (S' : Set (HPlace k L)) = S)
    (w : HPlace k L → ZMod (l ^ c)) (hw : ∑ V ∈ S', w V = 0) :
    ∃ ch : towerGaloisGroup₂ k L A l S →* Multiplicative (ZMod (l ^ c)),
      IsOpen (ch.ker : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ (W : towerPlace k L A l S) (V : HPlace k L), V ∈ S' →
        W.1.comap (algebraMap L _) = V.1 → ∀ si, twCan z W si → Multiplicative.toAdd (ch si) = w V := by
  subst hS
  exact exists_character_prescribed_values₂ hb hFb z hz c S' w hw

end G
end PadicSections

end
