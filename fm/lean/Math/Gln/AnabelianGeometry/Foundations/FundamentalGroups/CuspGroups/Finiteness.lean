import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.PlaceExists
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem placeComap_mul {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} (a b : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    ConjugatePlaceStabilizer.placeComap (a * b) W = ConjugatePlaceStabilizer.placeComap b (ConjugatePlaceStabilizer.placeComap a W) := by
  apply Subtype.ext
  ext x
  rfl

theorem finiteCuspClasses_holds : FiniteCuspClasses := by
  intro k L A _ _ _ _ _ l n g hk hl hlk S hC H hHo hHn
  have hb : twBase k L A l := ⟨hk, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk⟩
  obtain ⟨-, hComp, -, -⟩ := galois_towerGroup_isProL k L A l (Set.range S) hb
  haveI := hComp
  haveI : Finite (towerGaloisGroup₂ k L A l (Set.range S) ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  have hbase : ∀ i : Fin n, ∃ W : towerPlace k L A l (Set.range S),
      W.1.comap (algebraMap L (twT k L A l (Set.range S))) = (S i).1 :=
    fun i => towerPlaceOverExists_holds k L A l (Set.range S) (S i)
  choose B hB using hbase
  let c : Fin n → towerGaloisGroup₂ k L A l (Set.range S) → CuspPlace k L A l (Set.range S) := fun i σ =>
    ⟨ConjugatePlaceStabilizer.placeComap σ⁻¹ (B i), ConjugatePlaceStabilizer.placeComap_over σ⁻¹ (B i) (Set.range S) ⟨S i, ⟨i, rfl⟩, hB i⟩⟩
  have hwd : ∀ i (σ τ : towerGaloisGroup₂ k L A l (Set.range S)), σ⁻¹ * τ ∈ H →
      Quot.mk (cuspPlaceConjugate H) (c i σ) = Quot.mk (cuspPlaceConjugate H) (c i τ) := by
    intro i σ τ hστ
    apply Quot.sound
    refine ⟨σ * (σ⁻¹ * τ)⁻¹ * σ⁻¹, hHn.conj_mem _ (H.inv_mem hστ) σ, ?_⟩
    show ConjugatePlaceStabilizer.placeComap τ⁻¹ (B i) = ConjugatePlaceStabilizer.placeComap (σ * (σ⁻¹ * τ)⁻¹ * σ⁻¹) (ConjugatePlaceStabilizer.placeComap σ⁻¹ (B i))
    rw [← placeComap_mul]
    congr 1
    group
  let f : Fin n × (towerGaloisGroup₂ k L A l (Set.range S) ⧸ H) → Quot (cuspPlaceConjugate H) := fun x =>
    Quotient.liftOn' x.2 (fun σ => Quot.mk (cuspPlaceConjugate H) (c x.1 σ))
      (fun σ τ h => hwd x.1 σ τ (QuotientGroup.leftRel_apply.mp h))
  apply Finite.of_surjective f
  intro q
  induction q using Quot.ind with
  | mk W =>
    obtain ⟨V, ⟨i, rfl⟩, e⟩ := W.2
    obtain ⟨g0, hg0⟩ := towerTransitiveOnPlaces_holds k L A l (Set.range S) hb (B i) W.1 (by rw [hB i, e])
    refine ⟨(i, (g0 : towerGaloisGroup₂ k L A l (Set.range S) ⧸ H)), ?_⟩
    show Quot.mk (cuspPlaceConjugate H) (c i g0) = Quot.mk (cuspPlaceConjugate H) W
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    ext a
    show g0⁻¹ a ∈ (B i).1 ↔ a ∈ W.1.1
    rw [hg0 a]
    rfl

end G
end PadicSections
