import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Polynomial

variable {k : Type} [Field k]

theorem residue_div_eq_gaussPolyReduction_div (O : ValuationSubring k) (G : ValuationSubring (RatFunc k))
    (hG : (G : Set (RatFunc k)) = gaussFractionSet O)
    (e : IsLocalRing.ResidueField G ≃+* RatFunc (IsLocalRing.ResidueField O))
    (he : ∀ (f : Polynomial O) (hf : polyEmbedRatFunc O f ∈ G),
        e (IsLocalRing.residue G ⟨_, hf⟩) = algebraMap (Polynomial _) (RatFunc _) (polyResidueReduction O f))
    (f g : Polynomial O) (hg : gaussPolyReduction O g ≠ 0) (hh : gaussPolyEmbedding O f / gaussPolyEmbedding O g ∈ G) :
    e (IsLocalRing.residue G ⟨_, hh⟩) = algebraMap (Polynomial _) (RatFunc _) (gaussPolyReduction O f) /
      algebraMap (Polynomial _) (RatFunc _) (gaussPolyReduction O g) := by
  have hmem : ∀ q : Polynomial O, gaussPolyEmbedding O q ∈ G := by
    intro q
    have : (gaussPolyEmbedding O q ∈ (G : Set (RatFunc k))) := by
      rw [hG]
      refine ⟨q, 1, ?_, ?_⟩
      · simp [polyResidueReduction]
      · simp [polyEmbedRatFunc, gaussPolyEmbedding]
    exact this
  have hg0 : algebraMap (Polynomial _) (RatFunc (IsLocalRing.ResidueField O)) (gaussPolyReduction O g) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hg
  have hgne : gaussPolyEmbedding O g ≠ 0 := by
    intro h0
    have h1 := he g (hmem g)
    have h2 : (⟨gaussPolyEmbedding O g, hmem g⟩ : G) = 0 := Subtype.ext h0
    change e (IsLocalRing.residue G ⟨gaussPolyEmbedding O g, hmem g⟩) = _ at h1
    rw [h2, map_zero, map_zero] at h1
    exact hg0 h1.symm
  have hmul : (⟨_, hh⟩ : G) * ⟨gaussPolyEmbedding O g, hmem g⟩ = ⟨gaussPolyEmbedding O f, hmem f⟩ :=
    Subtype.ext (by simp [div_mul_cancel₀ _ hgne])
  have h3 := congrArg (fun y => e (IsLocalRing.residue G y)) hmul
  simp only [map_mul] at h3
  have hf' : e (IsLocalRing.residue G ⟨gaussPolyEmbedding O f, hmem f⟩) =
      algebraMap (Polynomial _) (RatFunc (IsLocalRing.ResidueField O)) (gaussPolyReduction O f) := he f (hmem f)
  have hg' : e (IsLocalRing.residue G ⟨gaussPolyEmbedding O g, hmem g⟩) =
      algebraMap (Polynomial _) (RatFunc (IsLocalRing.ResidueField O)) (gaussPolyReduction O g) := he g (hmem g)
  rw [hf', hg'] at h3
  rw [eq_div_iff hg0]
  exact h3

theorem mem_gaussCompositeValuationSet_iff (O : ValuationSubring k) (G : ValuationSubring (RatFunc k))
    (hG : (G : Set (RatFunc k)) = gaussFractionSet O)
    (e : IsLocalRing.ResidueField G ≃+* RatFunc (IsLocalRing.ResidueField O))
    (he : ∀ (f : Polynomial O) (hf : polyEmbedRatFunc O f ∈ G),
        e (IsLocalRing.residue G ⟨_, hf⟩) = algebraMap (Polynomial _) (RatFunc _) (polyResidueReduction O f))
    (x : Option (IsLocalRing.ResidueField O)) (h : RatFunc k) :
    h ∈ gaussCompositeValuationSet O x ↔ ∃ hG' : h ∈ G, e (IsLocalRing.residue G ⟨h, hG'⟩) ∈ projLineLocalRing x := by
  have hpt : ∀ r : RatFunc (IsLocalRing.ResidueField O), r ∈ projLinePointRing x ↔ r ∈ projLineLocalRing x := by
    intro r; cases x <;> rfl
  constructor
  · rintro ⟨f, g, hg, rfl, hx⟩
    have hh : gaussPolyEmbedding O f / gaussPolyEmbedding O g ∈ G := by
      have : gaussPolyEmbedding O f / gaussPolyEmbedding O g ∈ (G : Set (RatFunc k)) := by rw [hG]; exact ⟨f, g, hg, rfl⟩
      exact this
    refine ⟨hh, ?_⟩
    rw [residue_div_eq_gaussPolyReduction_div O G hG e he f g hg hh, ← hpt]; exact hx
  · rintro ⟨hh, hx⟩
    have : h ∈ (G : Set (RatFunc k)) := hh
    rw [hG] at this
    obtain ⟨f, g, hg, rfl⟩ := this
    refine ⟨f, g, hg, rfl, ?_⟩
    rw [hpt, ← residue_div_eq_gaussPolyReduction_div O G hG e he f g hg hh]; exact hx

theorem algebraMap_mem_gaussCompositeValuationSet (O : ValuationSubring k) (x : Option (IsLocalRing.ResidueField O)) (o : O) :
    algebraMap k (RatFunc k) (o : k) ∈ gaussCompositeValuationSet O x := by
  refine ⟨Polynomial.C o, 1, by simp [gaussPolyReduction], by simp [gaussPolyEmbedding, ← RatFunc.algebraMap_C], ?_⟩
  cases x with
  | some b =>
    exact ⟨Polynomial.C (IsLocalRing.residue O o), 1, by simp, by simp [gaussPolyReduction]⟩
  | none =>
    right
    simp [gaussPolyReduction, ← RatFunc.algebraMap_C, RatFunc.intDegree_C]

end HR
end G
end PadicSections
