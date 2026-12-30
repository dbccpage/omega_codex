import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.ResiduesOfRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.RootsOfUnityResidues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsInTower

noncomputable section

namespace PadicSections
namespace G
namespace CrossRatioPlaceLifts

open B CrossRatioConstants CrossRatioResidues

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem comap_lt {F G : Type} [Field F] [Field G] (f : F →+* G) (W : ValuationSubring G) (z : F) :
    (W.comap f).valuation z < 1 ↔ W.valuation (f z) < 1 := by
  rw [lt_one_iff, lt_one_iff, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun h0 => h2 ?_⟩
  · intro h; apply h0; rw [h, map_zero]
  · intro h; apply h0; exact f.injective (by rw [h, map_zero])

theorem lift_keep [IsAlgClosed k'] (hl : l.Prime) (hl0 : (l : k') ≠ 0) (gs : k' ≃+* k')
    (ha : ∀ i, Option.map gs (a i) = a i)
    (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS a)) {am : k'}
    (hW : twOverSet k' (RatFunc k') {V | HR.OverPt (some am) V} _ W.1) (hg : gs am = am) :
    ∃ gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a gh ∧ (∀ c, gh (HR.cM l a c) = HR.cM l a (gs c)) ∧
      ∀ x, gh x ∈ W.1 ↔ x ∈ W.1 := by
  obtain ⟨ph, h1, h2⟩ := HR.constantAutLiftsToTower_holds k' l n a gs ha
  have hs1 : ph.symm (HR.tM l a) = HR.tM l a := by
    rw [RingEquiv.symm_apply_eq]; exact h1.symm
  have hs2 : ∀ c, ph.symm (HR.cM l a c) = HR.cM l a (gs.symm c) := by
    intro c; rw [RingEquiv.symm_apply_eq, h2, RingEquiv.apply_symm_apply]
  have hga : gs.symm am = am := by rw [RingEquiv.symm_apply_eq, hg]
  let W2 : ValuationSubring (HR.MarkedLineTower l a) := W.1.comap (ph.symm : HR.MarkedLineTower l a →+* HR.MarkedLineTower l a)
  have hW2 : ∀ x, x ∈ W2 ↔ ph.symm x ∈ W.1 := fun x => Iff.rfl
  let z : RatFunc k' := RatFunc.X - algebraMap k' (RatFunc k') am
  have hz : algebraMap (RatFunc k') (HR.MarkedLineTower l a) z = HR.tM l a - HR.cM l a am := by
    simp only [z, map_sub]; rfl
  have hWz : W.1.valuation (HR.tM l a - HR.cM l a am) < 1 := over_lt W hW
  have hz2 : W2.valuation (HR.tM l a - HR.cM l a am) < 1 := by
    rw [lt_one_iff] at hWz ⊢
    rw [hW2, hW2, map_sub, hs1, hs2, hga, map_inv₀, map_sub, hs1, hs2, hga]
    exact hWz
  have hz3 : (W2.comap (algebraMap (RatFunc k') (HR.MarkedLineTower l a))).valuation z < 1 :=
    (comap_lt _ W2 z).2 (by rw [hz]; exact hz2)
  have h0 : z ≠ 0 := by
    have e : z = algebraMap (Polynomial k') (RatFunc k') (Polynomial.X - Polynomial.C am) := by
      simp [z, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    rw [e]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k') (RatFunc k'))).2
      (Polynomial.X_sub_C_ne_zero am)
  have hne : W2.comap (algebraMap (RatFunc k') (HR.MarkedLineTower l a)) ≠ ⊤ := by
    intro htop
    rw [htop, lt_one_iff] at hz3
    exact hz3.2 h0 (ValuationSubring.mem_top _)
  let V2 : HPlace k' (RatFunc k') := ⟨W2.comap (algebraMap (RatFunc k') (HR.MarkedLineTower l a)), fun c => by
    rw [ValuationSubring.mem_comap, hW2]
    show ph.symm (HR.cM l a c) ∈ W.1
    rw [hs2]; exact W.2.2 _, hne⟩
  have hV2 : HR.OverPt (some am) V2 := hz3
  obtain ⟨V, hV, hWV⟩ := hW
  have hVV : V2 = V := HR.place_eq_of_overPt (some am) V2 V hV2 hV
  have hne2 : W2 ≠ ⊤ := by
    intro h; apply hne; rw [h]; rfl
  let W2' : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS a) :=
    ⟨W2, hne2, fun c => by
      rw [hW2]; show ph.symm (HR.cM l a c) ∈ W.1
      rw [hs2]; exact W.2.2 _⟩
  have hcm : W2'.1.comap (algebraMap (RatFunc k') _) = W.1.comap (algebraMap (RatFunc k') _) := by
    rw [hWV, ← hVV]
  obtain ⟨τ, hτ⟩ := towerTransitiveOnPlaces_holds k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS a)
    (HR.towerBase_ratFunc l hl hl0) W2' W hcm
  refine ⟨ph.trans τ.toRingEquiv, ?_, ?_, ?_⟩
  · show τ (ph (HR.tM l a)) = HR.tM l a
    rw [h1]; exact τ.commutes RatFunc.X
  · intro c
    show τ (ph (HR.cM l a c)) = HR.cM l a (gs c)
    rw [h2]; exact τ.commutes _
  · intro x
    show τ (ph x) ∈ W.1 ↔ x ∈ W.1
    rw [hτ, AlgEquiv.symm_apply_apply]
    show ph.symm (ph x) ∈ W.1 ↔ _
    rw [RingEquiv.symm_apply_apply]

end CrossRatioPlaceLifts
end G
end PadicSections
