import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AdaptedNormalWords.RelatorExpansion

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration

section
variable (p : ℕ) [Fact p.Prime] (g : ℕ)

theorem linearMap_apply_eq_sum_single₂ (f : (SL g → ℤ_[p]) →ₗ[ℤ_[p]] (SL g → ℤ_[p])) (v : SL g → ℤ_[p]) (j : SL g) :
    f v j = ∑ a, v a * f (Pi.single a 1) j := by
  conv_lhs => rw [show v = ∑ a, v a • (Pi.single a 1 : SL g → ℤ_[p]) by
    ext k; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, Finset.sum_apply]

theorem surfaceForm_single_true (v : SL g → ℤ_[p]) (i : Fin g) :
    SurfaceSymplecticForm v (Pi.single (i, true) 1) = -v (i, false) := by
  simp [SurfaceSymplecticForm, Pi.single_apply]

theorem surfaceForm_single_false (v : SL g → ℤ_[p]) (i : Fin g) :
    SurfaceSymplecticForm v (Pi.single (i, false) 1) = v (i, true) := by
  simp [SurfaceSymplecticForm, Pi.single_apply]

theorem sum_letters_eq_sum_pairs (f : SL g → ℤ_[p]) : ∑ j, f j = ∑ i : Fin g, (f (i, true) + f (i, false)) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool]

noncomputable def AdaptedSymplecticCoeff (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (a b : SL g) : ℤ_[p] :=
  ∑ i : Fin g, (κ (Pi.single (i, true) 1) a * κ (Pi.single (i, false) 1) b -
    κ (Pi.single (i, false) 1) a * κ (Pi.single (i, true) 1) b)

theorem zeroFirstPair_single (hg : 1 ≤ g) (b : Bool) :
    zeroFirstPair hg (Pi.single ((⟨0, hg⟩ : Fin g), b) (1 : ℤ_[p])) = 0 := by
  funext k
  unfold zeroFirstPair
  split_ifs with h
  · rfl
  · rw [Pi.single_apply, if_neg (fun h' => h (by rw [h']))]; rfl

theorem adaptedSymplecticCoeff_zero_false (hg : 2 ≤ g) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))
    (hκ : S2Adapted p g hg κ) (a : SL g) :
    AdaptedSymplecticCoeff p g κ a (⟨0, by omega⟩, false) = if a = (⟨0, by omega⟩, true) then 1 else 0 := by
  set v := κ.symm (Pi.single ((⟨0, by omega⟩ : Fin g), true) 1) with hv
  have hj : ∀ j, κ (Pi.single j 1) (⟨0, by omega⟩, false) = SurfaceSymplecticForm v (Pi.single j 1) := by
    intro j
    have := hκ (Pi.single ((⟨0, by omega⟩ : Fin g), true) 1) (κ (Pi.single j 1))
    rw [LinearEquiv.symm_apply_apply] at this
    rw [this, zeroFirstPair_single p g (by omega) true]
    simp [SurfaceSymplecticForm]
  have hk : κ v a = if a = (⟨0, by omega⟩, true) then 1 else 0 := by
    rw [hv, LinearEquiv.apply_symm_apply, Pi.single_apply]
  rw [← hk, show κ v a = (κ : (SL g → ℤ_[p]) →ₗ[ℤ_[p]] (SL g → ℤ_[p])) v a from rfl,
    linearMap_apply_eq_sum_single₂, sum_letters_eq_sum_pairs, AdaptedSymplecticCoeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hj, hj, surfaceForm_single_true, surfaceForm_single_false]
  simp only [LinearEquiv.coe_coe]
  ring


theorem adaptedSymplecticCoeff_zero_true (hg : 2 ≤ g) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))
    (hκ : S2Adapted p g hg κ) (a : SL g) :
    AdaptedSymplecticCoeff p g κ a (⟨0, by omega⟩, true) = if a = (⟨0, by omega⟩, false) then -1 else 0 := by
  set u := κ.symm (Pi.single ((⟨0, by omega⟩ : Fin g), false) 1) with hu
  have hj : ∀ j, κ (Pi.single j 1) (⟨0, by omega⟩, true) = -SurfaceSymplecticForm u (Pi.single j 1) := by
    intro j
    have := hκ (Pi.single ((⟨0, by omega⟩ : Fin g), false) 1) (κ (Pi.single j 1))
    rw [LinearEquiv.symm_apply_apply] at this
    rw [this, zeroFirstPair_single p g (by omega) false]
    simp [SurfaceSymplecticForm]
  have hk : (if a = (⟨0, by omega⟩, false) then -1 else 0 : ℤ_[p]) = -κ u a := by
    rw [hu, LinearEquiv.apply_symm_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [hk, show κ u a = (κ : (SL g → ℤ_[p]) →ₗ[ℤ_[p]] (SL g → ℤ_[p])) u a from rfl,
    linearMap_apply_eq_sum_single₂, sum_letters_eq_sum_pairs, AdaptedSymplecticCoeff, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hj, hj, surfaceForm_single_true, surfaceForm_single_false]
  simp only [LinearEquiv.coe_coe]
  ring

theorem adaptedSymplecticCoeff_antisymm (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (a b : SL g) :
    AdaptedSymplecticCoeff p g κ a b = -AdaptedSymplecticCoeff p g κ b a := by
  rw [AdaptedSymplecticCoeff, AdaptedSymplecticCoeff, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def HyperbolicCoeff (hg : 1 ≤ g) (a b : SL g) : ℤ :=
  if a = (⟨0, hg⟩, true) ∧ b = (⟨0, hg⟩, false) then 1 else
    if a = (⟨0, hg⟩, false) ∧ b = (⟨0, hg⟩, true) then -1 else 0

theorem hyperbolicCoeff_antisymm (hg : 1 ≤ g) (a b : SL g) : HyperbolicCoeff g hg a b = -HyperbolicCoeff g hg b a := by
  unfold HyperbolicCoeff
  split_ifs <;> simp_all

theorem adaptedSymplecticCoeff_eq_hyperbolicCoeff₂ (hg : 2 ≤ g) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))
    (hκ : S2Adapted p g hg κ) (a b : SL g) (hb : b.1 = ⟨0, by omega⟩) :
    AdaptedSymplecticCoeff p g κ a b = (HyperbolicCoeff g (by omega) a b : ℤ_[p]) := by
  obtain ⟨b1, b2⟩ := b
  simp only at hb
  subst hb
  cases b2
  · rw [adaptedSymplecticCoeff_zero_false p g hg κ hκ, HyperbolicCoeff]
    split_ifs <;> simp_all
  · rw [adaptedSymplecticCoeff_zero_true p g hg κ hκ, HyperbolicCoeff]
    split_ifs <;> simp_all

theorem adaptedSymplecticCoeff_eq_hyperbolicCoeff (hg : 2 ≤ g) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))
    (hκ : S2Adapted p g hg κ) (a b : SL g) (hab : a.1 = ⟨0, by omega⟩ ∨ b.1 = ⟨0, by omega⟩) :
    AdaptedSymplecticCoeff p g κ a b = (HyperbolicCoeff g (by omega) a b : ℤ_[p]) := by
  rcases hab with ha | hb
  · rw [adaptedSymplecticCoeff_antisymm, adaptedSymplecticCoeff_eq_hyperbolicCoeff₂ p g hg κ hκ b a ha, hyperbolicCoeff_antisymm g _ a b, Int.cast_neg]
  · exact adaptedSymplecticCoeff_eq_hyperbolicCoeff₂ p g hg κ hκ a b hb
end

end MagnusRankThree
end PadicSections
