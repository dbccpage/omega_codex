import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.ExponentialIndependence

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

structure thickLeafComponentSetting (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) : Prop where
  hio : ∀ x, ‖io x‖ = ‖x‖
  lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)
  pos : ∀ i, 0 < r i
  zero : ∀ i, 0 ∈ Ξ i
  rep : ∀ i a, ∃! ξ, ξ ∈ Ξ i ∧ r i * ‖β i (a - ξ)‖ < expConvergenceRadius p

def isComponentDecomposition (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])) (f : PS m CC) (g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC) : Prop :=
  f = ∑ a ∈ Fintype.piFinset Ξ, ex (fun i => β i (a i)) * g a ∧
    ∀ a ∈ Fintype.piFinset Ξ, MvPowerSeries.IsRestricted r (g a)

theorem Set_exists (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (pos : ∀ i, 0 < r i) :
    ∃ Ξ, thickLeafComponentSetting io β r Ξ := by
  choose Ξ h0 h1 using fun i => W71.Fn.fn_Xi hio (lin i) (pos i)
  exact ⟨Ξ, hio, lin, pos, h0, h1⟩

theorem Set_add (S : thickLeafComponentSetting io β r Ξ) : ∀ i a b, β i (a + b) = β i a + β i b := beta_add_of_lin io S.lin
theorem Set_nn (S : thickLeafComponentSetting io β r Ξ) : ∀ i, 0 ≤ r i := fun i => (S.pos i).le
theorem extendsPadicNorm_of_thickLeaf (S : thickLeafComponentSetting io β r Ξ) : extendsPadicNorm CC p := W71.Fn.fn_padic io S.hio
theorem thickLeaf_beta_sub (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (i : Fin (m + 1)) (a b : Fin h → ℤ_[p]) :
    β i (a - b) = β i a - β i b := by
  rw [eq_sub_iff_add_eq, ← hβ, sub_add_cancel]

theorem exists_componentDecomposition_gaussLe (S : thickLeafComponentSetting io β r Ξ) {f : PS m CC} {K : ℝ} (hK : 0 ≤ K) (hf : HLe β r f K) :
    ∃ g, isComponentDecomposition β r Ξ f g ∧ ∀ a ∈ Fintype.piFinset Ξ, HasGaussNormLe r (g a) K := by
  classical
  obtain ⟨T, u, rfl, hu⟩ := hf
  choose π hπ _ using S.rep
  let ρ : (Fin (m + 1) → Fin h → ℤ_[p]) → Fin (m + 1) → Fin h → ℤ_[p] := fun a i => π i (a i)
  have hb : ∀ c, HasGaussNormLe r (∑ a ∈ T.filter (fun a => ρ a = c), ex (fun i => β i (a i - ρ a i)) * u a) K := fun c =>
    gaussLe_sum (Set_nn S) _ _ hK fun a ha => by
      simpa using gaussLe_mul (Set_nn S) (gaussLe_expSeries_one (extendsPadicNorm_of_thickLeaf S) (Set_nn S) fun i => (hπ i (a i)).2)
        (hu a (Finset.mem_filter.mp ha).1)
  refine ⟨fun c => ∑ a ∈ T.filter (fun a => ρ a = c), ex (fun i => β i (a i - ρ a i)) * u a,
    ⟨?_, fun c _ => (hb c).1⟩, fun c _ => hb c⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Fintype.piFinset Ξ) (g := ρ)
    (fun a _ => Fintype.mem_piFinset.mpr fun i => (hπ i (a i)).1)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← mul_assoc, expSeries_mul_expSeries, ← (Finset.mem_filter.mp ha).2]
  congr 2
  funext i
  simp [thickLeaf_beta_sub (Set_add S)]

theorem Set_sep (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (i : Fin (m + 1)) {a b : Fin h → ℤ_[p]} (ha : a ∈ Ξ i)
    (hb : b ∈ Ξ i) (hne : a ≠ b) : expConvergenceRadius p < r i * ‖β i a - β i b‖ := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  rw [← thickLeaf_beta_sub (Set_add S)]
  refine lt_of_le_of_ne (not_lt.mp fun hlt => hne ?_) ((hG i).2.2 _).symm
  exact (S.rep i a).unique ⟨ha, by simpa [additiveForm_apply_zero (Set_add S)] using hom⟩ ⟨hb, hlt⟩

theorem Cmp_unique (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) {f : PS m CC}
    {g g' : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC} (hg : isComponentDecomposition β r Ξ f g) (hg' : isComponentDecomposition β r Ξ f g') :
    ∀ a ∈ Fintype.piFinset Ξ, g a = g' a := by
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  intro a ha
  rw [← sub_eq_zero]
  refine eq_zero_of_sum_expSeries_mul_eq_zero (extendsPadicNorm_of_thickLeaf S) S.pos (Fintype.piFinset Ξ) (fun a i => β i (a i)) (fun a => g a - g' a)
    (fun a ha => ?_) (fun i a ha b hb hne => ?_) (fun a ha b hb hab => ?_) ?_ a ha
  · rw [sub_eq_add_neg]
    exact MvPowerSeries.isRestricted.add r (hg.2 a ha) (MvPowerSeries.isRestricted.neg r (hg'.2 a ha))
  · exact Set_sep S hG i (Fintype.mem_piFinset.mp ha i) (Fintype.mem_piFinset.mp hb i)
      fun e => hne (by rw [e])
  · funext i
    by_contra hne
    have := Set_sep S hG i (Fintype.mem_piFinset.mp ha i) (Fintype.mem_piFinset.mp hb i) hne
    rw [show β i (a i) = β i (b i) from congrFun hab i, sub_self, norm_zero, mul_zero] at this
    exact absurd this hom.not_gt
  · simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← hg.1, ← hg'.1, sub_self]

theorem Cmp_exists (S : thickLeafComponentSetting io β r Ξ) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) : ∃ g, isComponentDecomposition β r Ξ f g := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨g, hg, -⟩ := exists_componentDecomposition_gaussLe S (le_max_right K 0) (HLe_mono hK (le_max_left K 0))
  exact ⟨g, hg⟩

theorem HLe_iff (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) {f : PS m CC}
    {g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC} (hg : isComponentDecomposition β r Ξ f g) {K : ℝ} (hK : 0 ≤ K) :
    HLe β r f K ↔ ∀ a ∈ Fintype.piFinset Ξ, HasGaussNormLe r (g a) K := by
  refine ⟨fun hf a ha => ?_, fun hb => ⟨_, g, hg.1, hb⟩⟩
  obtain ⟨g', hg', hb⟩ := exists_componentDecomposition_gaussLe S hK hf
  rw [Cmp_unique S hG hg hg' a ha]
  exact hb a ha

theorem mem_holomorphic_of_componentDecomposition {f : PS m CC} {g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC} (hg : isComponentDecomposition β r Ξ f g) :
    f ∈ HolomorphicFunctions β r := by
  classical
  choose! K hK0 hK using fun a (ha : a ∈ Fintype.piFinset Ξ) => Le_of_restr (hg.2 a ha)
  exact ⟨∑ a ∈ Fintype.piFinset Ξ, K a, _, g, hg.1, fun a ha => gaussLe_mono (hK a ha) (Finset.single_le_sum hK0 ha)⟩
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
