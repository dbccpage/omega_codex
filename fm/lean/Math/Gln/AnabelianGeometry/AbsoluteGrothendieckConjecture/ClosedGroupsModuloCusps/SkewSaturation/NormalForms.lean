import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SkewSaturation.CoordinateMembership
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ClosedDisc.ExponentialIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.DominationStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br DLe)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R : ℕ}
  {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin 2 → Finset (Fin h → ℤ_[p])}

theorem sa_dom (hD : Dom p β r) {a : Fin h → ℤ_[p]} (ha : r 0 * ‖β 0 a‖ < expConvergenceRadius p) (i : Fin 2) :
    r i * ‖β i a‖ < expConvergenceRadius p := by
  fin_cases i
  · exact ha
  · exact (hD a).trans_lt ha

theorem sa_nf_le (S : thickLeafComponentSetting io β r Ξ) (hD : Dom p β r) {f : PS 1 CC} {K : ℝ} (hK : 0 ≤ K)
    (hf : DLe β Set.univ r f K) :
    ∃ g : (Fin h → ℤ_[p]) → PS 1 CC, (∀ c, HasGaussNormLe r (g c) K) ∧ f = ∑ c ∈ Ξ 0, br β c * g c := by
  classical
  obtain ⟨T, u, -, rfl, hu⟩ := hf
  choose π hπ _ using S.rep 0
  refine ⟨fun c => ∑ a ∈ T.filter (fun a => π a = c), br β (a - π a) * u a, fun c => ?_, ?_⟩
  · exact gaussLe_sum (Set_nn S) _ _ hK fun a ha => by
      simpa [br] using gaussLe_mul (Set_nn S) (gaussLe_expSeries_one (extendsPadicNorm_of_thickLeaf S) (Set_nn S) (sa_dom hD (hπ a).2))
        (hu a (Finset.mem_filter.mp ha).1)
  · rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Ξ 0) (g := π) (fun a _ => (hπ a).1)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_assoc, ← character_add₂ (Set_add S), ← (Finset.mem_filter.mp ha).2, add_sub_cancel]

theorem sa_nf (S : thickLeafComponentSetting io β r Ξ) (hD : Dom p β r) {f : PS 1 CC} (hf : f ∈ CharacterSumFunctions β Set.univ r) :
    ∃ g : (Fin h → ℤ_[p]) → PS 1 CC, (∀ c, IsRestricted r (g c)) ∧ f = ∑ c ∈ Ξ 0, br β c * g c := by
  obtain ⟨K, hf⟩ := hf
  obtain ⟨K', h0, hf⟩ := exists_nonneg_characterSumBound (Set_nn S) hf
  obtain ⟨g, hg, e⟩ := sa_nf_le S hD h0 hf
  exact ⟨g, fun c => (hg c).1, e⟩

theorem sa_nf_uniq (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (g : (Fin h → ℤ_[p]) → PS 1 CC)
    (hg : ∀ c ∈ Ξ 0, IsRestricted r (g c)) (h0 : ∑ c ∈ Ξ 0, br β c * g c = 0) : ∀ c ∈ Ξ 0, g c = 0 :=
  LeafAlmostInvariantDescent.ClosedDiscInduction.eq_zero_of_sum_exp_mul_eq_zero (extendsPadicNorm_of_thickLeaf S) S.pos (Ξ 0) (fun c i => β i c) g hg
    (fun _ ha _ hb hne => ⟨0, Set_sep S hG 0 ha hb hne⟩) h0

theorem sa_reg (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (hD : Dom p β r) : ∀ f ∈ sa_O S, ∀ g ∈ sa_O S,
    (X 0 : PS 1 CC) * f = X 1 * g → ∃ g' ∈ sa_O S, g = X 0 * g' := by
  intro f hf g hg e
  obtain ⟨F, hF, rfl⟩ := sa_nf S hD hf
  obtain ⟨G, hG', rfl⟩ := sa_nf S hD hg
  have hX : ∀ i, IsRestricted r (X i : PS 1 CC) := fun i => (gaussLe_X (Set_nn S) i).1
  have key := sa_nf_uniq S hG (fun c => X 0 * F c + -(X 1 * G c))
    (fun c _ => isRestricted.add r (isRestricted.mul r (hX 0) (hF c))
      (isRestricted.neg r (isRestricted.mul r (hX 1) (hG' c)))) (by
        rw [Finset.mul_sum, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
        rw [← e]
        exact Finset.sum_congr rfl fun c _ => by ring)
  have hd : ∀ c, ∃ u, c ∈ Ξ 0 → G c = X 0 * u := fun c => by
    by_cases hc : c ∈ Ξ 0
    · have e1 : X 1 * G c = X 0 * F c := by linear_combination -key c hc
      obtain ⟨u, hu⟩ : (X 0 : PS 1 CC) ∣ G c := X_dvd_iff.2 fun I hI => by
        rw [← coeff_single_add_X_mul 1 (G c) I, e1]
        exact X_dvd_iff.1 (dvd_mul_right _ _) _ (by simp [hI])
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose u hu using hd
  refine ⟨∑ c ∈ Ξ 0, br β c * u c, (sa_O S).sum_mem fun c hc =>
    (sa_O S).mul_mem (br_mem_O S c) (mem_O_of_isRestricted S (isRestricted_of_X_mul S.pos 0 (hu c hc ▸ hG' c))), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c hc => by rw [hu c hc]; ring

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
