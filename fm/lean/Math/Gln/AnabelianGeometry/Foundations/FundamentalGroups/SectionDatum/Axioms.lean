import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.GroupDatum

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

def sdEval {G : Type} [Group G] (H : Subgroup G) {n : ℕ} (ch : H →* Multiplicative (ZMod n))
    (x : G) : ZMod n := by
  classical exact if h : x ∈ H then Multiplicative.toAdd (ch ⟨x, h⟩) else 0

def sdComm {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    Subgroup G :=
  (⁅H, H⁆).topologicalClosure

def sdFr (D : SdDatum l) : Prop :=
  ∀ H : Subgroup D.E, IsOpen (H : Set D.E) →
    (sdRank H : ℤ) - 1 = H.index * ((sdRank (⊤ : Subgroup D.E) : ℤ) - 1)

def sdRes (D : SdDatum l) : Prop :=
  ∀ (c : ℕ) (H : Subgroup D.E), IsOpen (H : Set D.E) →
    ∀ R : Finset (Option (Fin D.r) × D.E), sdReps (sdGen D) H R →
      (∀ ch : H →* Multiplicative (ZMod (l ^ c)), IsOpen (ch.ker : Set H) →
        ∑ x ∈ R, sdEval H ch (placeElement₂ H (sdGen D x.1) x.2) = 0) ∧
      (∀ f : Option (Fin D.r) × D.E → ZMod (l ^ c), ∑ x ∈ R, f x = 0 →
        ∃ ch : H →* Multiplicative (ZMod (l ^ c)), IsOpen (ch.ker : Set H) ∧
          ∀ x ∈ R, sdEval H ch (placeElement₂ H (sdGen D x.1) x.2) = f x)

def isUnramifiedDatumCharacter (D : SdDatum l) (H : Subgroup (DatumQuotientGroup D)) {n : ℕ} (ch : H →* Multiplicative (ZMod n)) :
    Prop :=
  ∀ (i : Fin D.r) (w : DatumQuotientGroup D), sdEval H ch (placeElement₂ H (quotientPlaceGenerators D i) w) = 0

def sdNm (D : SdDatum l) : Prop :=
  ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) →
    ∃ (H' : Subgroup (DatumQuotientGroup D)) (hle : H' ≤ H), IsOpen (H' : Set (DatumQuotientGroup D)) ∧
      ∃ hfi : (H'.subgroupOf H).FiniteIndex,
        ∀ ch : H' →* Multiplicative (ZMod l), IsOpen (ch.ker : Set H') → isUnramifiedDatumCharacter D H' ch →
          (letI := hfi; MonoidHom.transfer
            (ch.comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom)) = 1

def sdRk (D : SdDatum l) : Prop :=
  (∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) → ∀ x ∈ H, ∀ m : ℕ, 1 ≤ m →
      x ^ m ∈ sdComm H → x ∈ sdComm H) ∧
    (∃ m : ℤ, 0 < m ∧ ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) →
      (sdRank H : ℤ) - (if D.r = 0 then 2 else 1) = H.index * m) ∧
    (∀ i : Fin D.r, quotientPlaceGenerators D i ≠ 1) ∧
    ∀ (i j : Fin D.r) (w : DatumQuotientGroup D),
      (∃ z ∈ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure,
        w * z * w⁻¹ ≠ 1 ∧ w * z * w⁻¹ ∈ (Subgroup.zpowers (quotientPlaceGenerators D j)).topologicalClosure) →
      i = j ∧ w ∈ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure

def sdProLAut (D : SdDatum l) (ph : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D) : Prop :=
  ∀ N : Subgroup (DatumQuotientGroup D), N.Normal → IsOpen (N : Set (DatumQuotientGroup D)) → (∀ x, x ∈ N ↔ ph x ∈ N) →
    ∃ a : ℕ, ∀ x, (⇑ph)^[l ^ a] x * x⁻¹ ∈ N

def sdEig (D : SdDatum l) (ph : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D) : Prop :=
  ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) → ∀ (ga : DatumQuotientGroup D) (s : ℕ), 1 ≤ s →
    (∀ y ∈ H, ga * (⇑ph)^[s] y * ga⁻¹ ∈ H) →
    ∀ x ∈ H, ga * (⇑ph)^[s] x * ga⁻¹ * x⁻¹ ∈ sdComm H → x ∈ sdComm H

end G
end PadicSections

end
