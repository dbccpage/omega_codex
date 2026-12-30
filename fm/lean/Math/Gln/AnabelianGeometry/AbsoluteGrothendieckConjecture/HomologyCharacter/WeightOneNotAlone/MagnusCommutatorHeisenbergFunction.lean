import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.WeightOneNotAlone.HeisenbergFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
open AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {G F : Type} [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F]

theorem tw_mu_hs {R : ℕ} {b : Fin R → (⊤ : Subgroup G)} {μ : G → List (Fin R) → ℤ_[p]}
    (hμ : IsMagnusSeries₂ p b μ) (i j : Fin R) :
    tw_Hs (fun v : G => μ v [i]) (fun v : G => μ v [j]) (fun v : G => μ v [i, j]) := by
  have h1 : ∀ (r : Fin R) (u v : G), μ (u * v) [r] = μ u [r] + μ v [r] := by
    intro r u v
    rw [hμ.2.2.1 u v]
    simp [wordSeriesMul, Finset.sum_range_succ, hμ.2.1, add_comm]
  refine ⟨h1 i, h1 j, fun u v => ?_⟩
  show μ (u * v) [i, j] = μ u [i, j] + μ v [i, j] + μ u [i] * μ v [j]
  rw [hμ.2.2.1 u v]
  simp [wordSeriesMul, Finset.sum_range_succ, hμ.2.1]
  ring

theorem tw_mu_gen {g : ℕ} (gen : Fin g × Fin 2 → G) {μ : G → List (Fin (g * 2)) → ℤ_[p]}
    (hμ : IsMagnusSeries₂ p (surfaceBasisTop gen) μ) (s t : Fin g × Fin 2) :
    μ (gen s) [finProdFinEquiv t] = if t = s then 1 else 0 := by
  have e := hμ.2.2.2 (finProdFinEquiv s)
  simp only [surfaceBasisTop, Equiv.symm_apply_apply] at e
  rw [e]
  simp [wordSeriesOnePlusX]

theorem magnus_exists_heisenberg_function_commutator_eq_one [IsTopologicalGroup G] [CompactSpace G] [T2Space F] {g : ℕ} (hg : 2 ≤ g)
    (gen : Fin g × Fin 2 → G) {μ : G → List (Fin (g * 2)) → ℤ_[p]} (hμ : IsMagnusSeries₂ p (surfaceBasisTop gen) μ)
    (pr : G →* F) (hc : Continuous pr) (hs : Function.Surjective pr)
    (hker : ∀ v : G, pr v = 1 ↔ v ∈ DepthThreeHigherOrderDivision.surfaceRelatorClosure gen) :
    ∃ l m f : F → ℤ_[p], Continuous l ∧ Continuous m ∧ Continuous f ∧ tw_Hs l m f ∧
      ∃ x y : G, f (pr (x * y * x⁻¹ * y⁻¹)) = 1 := by
  let s0 : Fin g × Fin 2 := (⟨0, by omega⟩, 0)
  let s1 : Fin g × Fin 2 := (⟨1, by omega⟩, 0)
  have h01 : s0 ≠ s1 := fun h => by simp [s0, s1] at h
  have h := tw_mu_hs p hμ (finProdFinEquiv s0) (finProdFinEquiv s1)
  have hR := tw_R_le h (hμ.1 _) (hμ.1 _) (hμ.1 _) gen (fun i => by
    have e0 : s0 ≠ (i, 1) := fun e => by simpa [s0] using congrArg Prod.snd e
    have e1 : s1 ≠ (i, 1) := fun e => by simpa [s1] using congrArg Prod.snd e
    simp only [tw_mu_gen p gen hμ, if_neg e0, if_neg e1, mul_zero, zero_mul, sub_zero])
  have exists_place_above₆ : ∀ u v : G, pr u = pr v → ∃ r ∈ DepthThreeHigherOrderDivision.surfaceRelatorClosure gen, v = u * r := fun u v e =>
    ⟨u⁻¹ * v, (hker _).1 (by rw [map_mul, map_inv, e, inv_mul_cancel]), by group⟩
  obtain ⟨l, hl, el⟩ := tw_desc pr hc hs _ (hμ.1 [finProdFinEquiv s0]) (fun u v e => by
    obtain ⟨r, hr, rfl⟩ := exists_place_above₆ u v e
    exact ((h.1 u r).trans (by simp only [(hR r hr).1, add_zero])).symm)
  obtain ⟨m, hm, em⟩ := tw_desc pr hc hs _ (hμ.1 [finProdFinEquiv s1]) (fun u v e => by
    obtain ⟨r, hr, rfl⟩ := exists_place_above₆ u v e
    exact ((h.2.1 u r).trans (by simp only [(hR r hr).2.1, add_zero])).symm)
  obtain ⟨f, hf, ef⟩ := tw_desc pr hc hs _ (hμ.1 [finProdFinEquiv s0, finProdFinEquiv s1])
    (fun u v e => by
      obtain ⟨r, hr, rfl⟩ := exists_place_above₆ u v e
      exact ((h.2.2 u r).trans (by simp only [(hR r hr).2.1, (hR r hr).2.2, mul_zero, add_zero])).symm)
  refine ⟨l, m, f, hl, hm, hf, ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩, gen s0, gen s1, ?_⟩
  · obtain ⟨u, rfl⟩ := hs a
    obtain ⟨v, rfl⟩ := hs b
    rw [← map_mul, el, el, el]; exact h.1 u v
  · obtain ⟨u, rfl⟩ := hs a
    obtain ⟨v, rfl⟩ := hs b
    rw [← map_mul, em, em, em]; exact h.2.1 u v
  · obtain ⟨u, rfl⟩ := hs a
    obtain ⟨v, rfl⟩ := hs b
    rw [← map_mul, ef, ef, ef, el, em]; exact h.2.2 u v
  · rw [ef]
    refine (tw_hs_comm h _ _).trans ?_
    simp only [tw_mu_gen p gen hμ, if_neg h01, if_true, mul_one, zero_mul, sub_zero]

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
