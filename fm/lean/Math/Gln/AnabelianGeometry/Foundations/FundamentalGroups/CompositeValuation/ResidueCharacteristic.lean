import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.GaussComparison
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Main

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem valuation_const_lt_one_of_residue_eq_zero {k1 : Type} [Field k1] {l n : ℕ} (a : Fin n → Option k1)
    (O : ValuationSubring k1) (x : Option (IsLocalRing.ResidueField O))
    (w : ValuationSubring (MarkedLineTower l a))
    (hw : ∀ h : RatFunc k1, algebraMap _ (MarkedLineTower l a) h ∈ w ↔ h ∈ gaussCompositeValuationSet O x)
    (o : O) (ho : IsLocalRing.residue O o = 0) : w.valuation (cM l a o) < 1 := by
  obtain ⟨G, hG, e, he, -, hx⟩ := gaussSetIsValuationRingAll_holds k1 O
  obtain ⟨V, hV, ⟨e', he'⟩, -⟩ := hx x
  have hVV : w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a)) = V := by
    ext h
    rw [ValuationSubring.mem_comap, hw, mem_gaussCompositeValuationSet_iff O G hG e he x h]
    exact (Set.ext_iff.1 hV h).symm
  subst hVV
  have hc : algebraMap k1 (RatFunc k1) (o : k1) ∈ w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a)) := by
    rw [ValuationSubring.mem_comap, hw]; exact algebraMap_mem_gaussCompositeValuationSet O x o
  have h1 : IsLocalRing.residue _ (⟨_, hc⟩ : w.comap (algebraMap (RatFunc k1) (MarkedLineTower l a))) = 0 :=
    e'.injective (by rw [he' o hc, ho, map_zero])
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h1
  have hcw : cM l a (o : k1) ∈ w := hc
  have key : ∀ (A : Type) [Field A] (B : ValuationSubring A) (z : A),
      B.valuation z < 1 ↔ z ∈ B ∧ (z ≠ 0 → z⁻¹ ∉ B) := by
    intro A _ B z
    by_cases hz : z = 0
    · simp [hz]
    rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_inv₀]
    have h0 : 0 < B.valuation z := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)
    rw [inv_le_one₀ h0]
    constructor
    · intro h; exact ⟨h.le, fun _ h' => absurd h (not_lt.2 h')⟩
    · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (fun he => h2 hz he.ge)
  rw [key] at h1 ⊢
  obtain ⟨-, h2⟩ := h1
  refine ⟨hcw, fun hne h3 => h2 ?_ ?_⟩
  · intro h0; apply hne; show algebraMap (RatFunc k1) (MarkedLineTower l a) _ = 0
    rw [show (algebraMap k1 (RatFunc k1) (o : k1)) = 0 from h0, map_zero]
  · rw [ValuationSubring.mem_comap, map_inv₀]; exact h3

theorem charP_residueField_composite {k1 : Type} [Field k1] {l n : ℕ} (a : Fin n → Option k1)
    (O : ValuationSubring k1) (x : Option (IsLocalRing.ResidueField O))
    (w : ValuationSubring (MarkedLineTower l a))
    (hw : ∀ h : RatFunc k1, algebraMap _ (MarkedLineTower l a) h ∈ w ↔ h ∈ gaussCompositeValuationSet O x)
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p] :
    CharP (IsLocalRing.ResidueField w) p := by
  have hp0 : ((p : O) : k1) = (p : k1) := by simp
  have h1 := valuation_const_lt_one_of_residue_eq_zero a O x w hw (p : O) (by rw [map_natCast]; exact CharP.cast_eq_zero _ p)
  have h2 : cM l a ((p : O) : k1) = (p : MarkedLineTower l a) := by rw [hp0]; simp [cM]
  rw [h2] at h1
  have h3 : ((p : w) : MarkedLineTower l a) = (p : MarkedLineTower l a) := by simp
  have h4 : IsLocalRing.residue w (p : w) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, h3]; exact h1
  rw [map_natCast] at h4
  exact (CharP.charP_iff_prime_eq_zero (Fact.out)).2 h4

end HR
end G
end PadicSections
