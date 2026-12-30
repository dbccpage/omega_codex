import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.CharactersModPrime.Orthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.CharactersModPrime.Determinant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Main

namespace AbsoluteGrothendieck.ConfigurationProductFibres.K
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ConfigurationProductFibres
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem orthogonalClosedSubgroupProcyclic_of_infinite_classes (hB : InfinitelyManyProcyclicClasses p) : OrthogonalClosedSubgroupProcyclic p := by
  intro F _ _ _ _ _ _ g a b N hP hS hN H
  by_contra hnc
  obtain ⟨U0, L, L', x, y, hU0o, hNU0, hL, hL', hx, hy, hdet⟩ := nonProcyclicIndependentCharacters_holds p F g a b N hP hS hN hnc
  obtain ⟨c, hmax, hnconj, hcN⟩ :=
    hB F g a b N U0 L L' x y hP hS hN hU0o hNU0 hL hL' hx hy hdet (4 * g)
  choose M hM0 hMN using hcN
  suffices hO : ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → ∀ (g' : ℕ) (a' b' : Fin g' → W),
      SurfSys p W g' a' b' → ∀ i j z z', IsLift W (c i) z → IsLift W (c j) z' → Orth p a' b' z z' by
    have := AbsoluteGrothendieck.ProcyclicUniformWeights.Top.orthogonalProcyclicFiniteness_holds p F g a b (4 * g) c hP hS hmax hnconj hO
    omega
  intro W hWn hWo g' a' b' hSW i j z z' hzl hzl'
  obtain ⟨U, hUn, hUo, hUW, hUor⟩ := H W hWo
  obtain ⟨gu, au, bu, hSU⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP ⟨g, a, b, hS⟩ U hUo
  have hor := hUor gu au bu hSU
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hUo
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hK0 : 0 < U.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hlift : ∀ (i : Fin (4 * g)) (z : F), IsLift W (c i) z → z ∈ W ∧
      z ^ (M i * U.index) ∈ U ∧ ∃ s0 : F, s0⁻¹ * z ^ (M i * U.index) * s0 ∈ N := by
    rintro i z ⟨t, ht⟩
    have hz : z ∈ Cyc (t * c i * t⁻¹) ⊓ W := ht ▸ self_mem_Cyc z
    rw [Subgroup.mem_inf] at hz
    refine ⟨hz.2, ?_, t, ?_⟩
    · rw [pow_mul]; exact Subgroup.pow_index_mem U _
    · have e : (t⁻¹ * z ^ M i * t) ^ U.index = t⁻¹ * (z ^ M i) ^ U.index * t := by
        have := conj_pow (a := t⁻¹) (b := z ^ M i) (i := U.index)
        rwa [inv_inv] at this
      rw [pow_mul, ← e]
      exact N.pow_mem (conj_pow_mem_of_mem_Cyc_conj hN (hMN i) hz.1) _
  have hP2 : ∀ w, w ∈ U → (∃ s0 : F, s0⁻¹ * w * s0 ∈ N) → ∀ s : F,
      s⁻¹ * w * s ∈ U ∧ ∃ s1 : F, s1⁻¹ * (s⁻¹ * w * s) * s1 ∈ N := by
    rintro w hw ⟨s0, hs0⟩ s
    refine ⟨(inv_mul_mul_mem_iff_of_normal hUn s w).mpr hw, s⁻¹ * s0, ?_⟩
    rw [show (s⁻¹ * s0)⁻¹ * (s⁻¹ * w * s) * (s⁻¹ * s0) = s0⁻¹ * w * s0 by group]
    exact hs0
  have hOrP : ∀ w w' : F, (w ∈ U ∧ ∃ s0 : F, s0⁻¹ * w * s0 ∈ N) →
      (w' ∈ U ∧ ∃ s0 : F, s0⁻¹ * w' * s0 ∈ N) → Orth p au bu w w' := by
    rintro w w' ⟨hw, s0, hs0⟩ ⟨hw', s0', hs0'⟩
    exact hor s0 s0' w w' hw hw' hs0 hs0'
  obtain ⟨hzW, hZU, hZN⟩ := hlift i z hzl
  obtain ⟨hz'W, hZ'U, hZ'N⟩ := hlift j z' hzl'
  refine orth_of_orth_pow p hzW hz'W (Nat.mul_pos (hM0 i) hK0) (Nat.mul_pos (hM0 j) hK0) ?_
  refine orthogonalityTransferNormalOpen_holds p F W U hP hWo hUo hUn hUW g' gu a' b' au bu hSW hSU _ _ hZU hZ'U (fun s => ?_)
  exact ⟨hOrP _ _ ⟨hZU, hZN⟩ (hP2 _ hZ'U hZ'N s), hOrP _ _ (hP2 _ hZ'U hZ'N s) ⟨hZU, hZN⟩,
    hOrP _ _ ⟨hZ'U, hZ'N⟩ (hP2 _ hZU hZN s), hOrP _ _ (hP2 _ hZU hZN s) ⟨hZ'U, hZ'N⟩⟩

end
end AbsoluteGrothendieck.ConfigurationProductFibres.K
