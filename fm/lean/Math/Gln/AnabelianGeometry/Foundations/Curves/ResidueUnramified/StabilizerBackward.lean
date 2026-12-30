import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.CompositeValuation
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.StabilizerDefs
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.Assembly
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.Abelian
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.StabiliserImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

theorem cuspStabilizerReductionBackward_holds : CuspStabilizerReductionBackward := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro y hy N hN φ hφ i Wp hWp hkeep σ hσ
  haveI : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  haveI : Normal L N := hN.2.to_normal
  let u : ValuationSubring (twT k₁ L A l (Set.range S)) :=
    CompositeValuationViaResidue.comp W
      (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))) (y i)
  have hu : ∀ x, x ∈ u ↔ ∃ h : x ∈ W, grdOneRed W ⟨x, h⟩ ∈ y i := fun x => Iff.rfl
  let γ : towerGaloisGroup₂ k₁ L A l (Set.range S) := σ.liftNormal (twT k₁ L A l (Set.range S))
  have hγ : ∀ x : N, ((σ x : N) : twT k₁ L A l (Set.range S)) = γ (x : twT k₁ L A l (Set.range S)) :=
    fun x => (AlgEquiv.liftNormal_commutes σ (twT k₁ L A l (Set.range S)) x).symm
  have hWN : ∀ a : N, ((σ a : N) : twT k₁ L A l (Set.range S)) ∈ W ↔ (a : twT k₁ L A l (Set.range S)) ∈ W := by
    intro a
    rw [hγ]
    exact hSt γ a
  have hred : ∀ (a : N) (ha : (a : twT k₁ L A l (Set.range S)) ∈ W)
      (h1 : ((σ a : N) : twT k₁ L A l (Set.range S)) ∈ W),
      grdOneRed W ⟨_, h1⟩ ∈ y i ↔ grdOneRed W ⟨_, ha⟩ ∈ y i := by
    intro a ha h1
    have hc := hφ σ ⟨_, ha⟩ a.2 h1
    have hb := hσ ⟨grdOneRed W ⟨_, ha⟩, IntermediateField.subset_adjoin _ _ ⟨⟨_, ha⟩, a.2, rfl⟩⟩
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap] at hb
    change ((φ σ ⟨grdOneRed W ⟨_, ha⟩, _⟩ : layerResidueField W N) : AlgebraicClosure (IsLocalRing.ResidueField W)) ∈ y i ↔
      grdOneRed W ⟨_, ha⟩ ∈ y i at hb
    rw [hc] at hb
    exact hb
  have hσu : ∀ a : N, σ a ∈ u.comap (algebraMap N (twT k₁ L A l (Set.range S))) ↔
      a ∈ u.comap (algebraMap N (twT k₁ L A l (Set.range S))) := by
    intro a
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    change ((σ a : N) : twT k₁ L A l (Set.range S)) ∈ u ↔ (a : twT k₁ L A l (Set.range S)) ∈ u
    rw [hu, hu]
    constructor
    · rintro ⟨h1, h2⟩
      have ha := (hWN a).1 h1
      exact ⟨ha, (hred a ha h1).1 h2⟩
    · rintro ⟨ha, h2⟩
      have h1 := (hWN a).2 ha
      exact ⟨h1, (hred a ha h1).2 h2⟩
  obtain ⟨s, hs, hsσ⟩ := StabilizerLifting.lift (L := L) (K₀ := N) (K₁ := twT k₁ L A l (Set.range S))
    (AlgEquiv.restrictNormalHom N) (fun s y => AlgEquiv.restrictNormal_commutes s N y) u _ rfl σ hσu
  have key : ∀ x : N, ((σ x : N) : twT k₁ L A l (Set.range S)) = s (x : twT k₁ L A l (Set.range S)) := by
    intro x
    rw [← hsσ]
    exact AlgEquiv.restrictNormal_commutes s N x
  have hsk : stabilizesResiduePlace hSt s (y i) := by
    intro a
    have h := hs a
    rw [hu, hu] at h
    constructor
    · intro ha
      obtain ⟨_, h'⟩ := h.2 ⟨a.2, ha⟩
      exact h'
    · intro ha
      obtain ⟨_, h'⟩ := h.1 ⟨_, ha⟩
      exact h'
  have rng : twOverSet k₁ L (Set.range S) _ Wp.1 := by
    obtain ⟨V, hV, e⟩ := hWp
    exact ⟨V, by rw [Set.mem_singleton_iff.mp hV]; exact ⟨i, rfl⟩, e⟩
  have hab := residuePlaceStabilizer_comm hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt
    (y i) (hy i).1 (hy i).2.1
  have hst : s ∈ twStab Wp := residuePlaceStabilizer_le_cuspGroup hSt (y i) Wp rng (hG.2.1 Wp rng)
    (fun W' h' hne => hG.2.2 Wp W' rng h' hne) hkeep hab s hsk
  intro a
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  change ((σ a : N) : twT k₁ L A l (Set.range S)) ∈ Wp.1 ↔ (a : twT k₁ L A l (Set.range S)) ∈ Wp.1
  rw [key]
  exact hst a

end G
end PadicSections
