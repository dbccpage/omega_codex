import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SpectralNormBound.DerivativeNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Stability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.FiniteOrderTranslations.CharacterOrthogonality

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {h : ℕ} {io : ℂ_[p] →+* CC} {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}
  {ν : PS 1 CC → ℝ}

theorem seriesNorm_C_eq_norm (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) (hG : Gen β r) (hν : IsMultiplicativeSpectralNorm β r ν) (c : CC) :
    ν (C c) = ‖c‖ := by
  rw [multiplicativeSpectralNorm_eq_gaussNorm hio hl hG hν _ (isRestricted_C r c), polyradiusGaussNorm_C]

theorem bd_nu_sum (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hr : ∀ i, 0 ≤ r i) (hν : IsMultiplicativeSpectralNorm β r ν) {ι : Type}
    (s : Finset ι) (f : ι → PS 1 CC) {K : ℝ} (hK : 0 ≤ K) (hf : ∀ i ∈ s, f i ∈ CharacterSumFunctions β Set.univ r ∧ ν (f i) ≤ K) :
    ν (∑ i ∈ s, f i) ≤ K :=
  (Finset.sum_induction f (fun g => g ∈ CharacterSumFunctions β Set.univ r ∧ ν g ≤ K)
    (fun a b ha hb => ⟨(characterSumSubring₂ hr hβ ⊤).add_mem ha.1 hb.1, ((hν.1 a ha.1).2 b hb.1).2.trans (max_le ha.2 hb.2)⟩)
    ⟨⟨0, DLe_zero_series⟩, hν.2.1 _ K hK DLe_zero_series⟩ hf).2

theorem bd_tau (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hr : ∀ i, 0 ≤ r i) (hν : IsMultiplicativeSpectralNorm β r ν)
    {ψ : AddChar (Fin h → ℤ_[p]) CC} (hψ : ∀ a, ‖ψ a‖ ≤ 1) {τ : PS 1 CC →ₗ[CC] PS 1 CC}
    (hτ : isCharacterTranslation β r (coordinateAddChar 0 ψ) τ) : ∀ f ∈ CharacterSumFunctions β Set.univ r, τ f ∈ CharacterSumFunctions β Set.univ r ∧ ν (τ f) ≤ ν f := by
  have h1 : ∀ f K, DLe β Set.univ r f K → DLe β Set.univ r (τ f) K := by
    rintro f K ⟨T, g, hT, rfl, hg⟩
    exact ⟨T, fun a => C (ψ a) * g a, hT, characterTranslation_sum hτ T (fun a _ => a) g fun a ha => (hg a ha).1,
      fun a ha => gaussLe_mono (gaussLe_mul hr (gaussLe_C _) (hg a ha))
        (mul_le_of_le_one_left (Le_nonneg hr (hg a ha)) (hψ a))⟩
  have h2 : ∀ f ∈ CharacterSumFunctions β Set.univ r, τ f ∈ CharacterSumFunctions β Set.univ r := fun f ⟨K, hK⟩ => ⟨K, h1 f K hK⟩
  obtain ⟨C, hC⟩ := nu_bound hν
  refine fun f hf => ⟨h2 f hf, nu_cmp _ (mul_mem_characterSumFunctions_univ hr hβ) (fun f hf => (hν.1 f hf).1)
    (fun f hf g hg => ((hν.1 f hf).2 g hg).1) (μ' := fun f => ν (τ f)) (fun f hf g hg => ?_) (C := C)
    (fun f hf => hν.2.1 _ _ (hC f hf).1 (h1 _ _ (hC f hf).2)) f hf⟩
  rw [characterTranslation_mul hτ hβ (mem_Hl_of_mem_characterSumFunctions hf) (mem_Hl_of_mem_characterSumFunctions hg)]
  exact ((hν.1 _ (h2 f hf)).2 _ (h2 g hg)).1

theorem bd_sub128 (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hr : ∀ i, 0 ≤ r i)
    (u : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]) {w : PS 1 CC} (hw : w ∈ CharacterSumFunctions (fun i a => β i (u a)) Set.univ r) :
    w ∈ CharacterSumFunctions β Set.univ r := by
  obtain ⟨K, T, g, -, rfl, hg⟩ := hw
  exact (characterSumSubring₂ hr hβ ⊤).sum_mem fun a ha => ⟨K, DLe_bracket_mul (a := u a) (Set.mem_univ _) (hg a ha)⟩

theorem translate_bracket_mul_of_sublattice (hβ : ∀ i a b, β i (a + b) = β i a + β i b) {ψ : AddChar (Fin h → ℤ_[p]) CC}
    {τ : PS 1 CC →ₗ[CC] PS 1 CC} (hτ : isCharacterTranslation β r (coordinateAddChar 0 ψ) τ) (u : (Fin h → ℤ_[p]) → Fin h → ℤ_[p])
    (hu : ∀ a, ψ (u a) = 1) (ξ : Fin h → ℤ_[p]) {w : PS 1 CC} (hw : w ∈ CharacterSumFunctions (fun i a => β i (u a)) Set.univ r) :
    τ (br β ξ * w) = C (ψ ξ) * (br β ξ * w) := by
  obtain ⟨K, T, g, -, rfl, hg⟩ := hw
  have e : ∀ a, br β ξ * (br (fun i a => β i (u a)) a * g a) = br β (ξ + u a) * g a := fun a => by
    rw [← bracket_mul_bracket hβ, mul_assoc]; rfl
  simp only [Finset.mul_sum, e, map_sum]
  refine Finset.sum_congr rfl fun a ha => (hτ (fun _ => ξ + u a) _ (hg a ha).1).trans ?_
  rw [coordinateAddChar_apply, AddChar.map_add_eq_mul, hu, mul_one, mul_left_comm]; rfl

theorem bd_cmp128 (hio : ∀ a, ‖io a‖ = ‖a‖) (hl : DiscClassDeformation.Lin io β) (hG : Gen β r) (hν : IsMultiplicativeSpectralNorm β r ν)
    (u : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]) (T : AddSubgroup (Fin h → ℤ_[p])) (hu : ∀ a, u a ∈ T)
    (hT : ∀ a, r 0 * ‖β 0 a‖ < expConvergenceRadius p → a ∈ T) (Ξ : Finset (Fin h → ℤ_[p]))
    (hΞ : ∀ a, ∃! ξ, ξ ∈ Ξ ∧ a - ξ ∈ T) {q : ℕ} (χ : Fin q → AddChar (Fin h → ℤ_[p]) CC)
    (h1 : ∀ t a, a ∈ T → χ t a = 1) (h2 : ∀ a, a ∉ T → ∑ t, χ t a = 0) (w : (Fin h → ℤ_[p]) → PS 1 CC)
    (hw : ∀ ξ ∈ Ξ, w ξ ∈ CharacterSumFunctions (fun i a => β i (u a)) Set.univ r) :
    ∀ ξ ∈ Ξ, ‖(q : CC)‖ * ν (w ξ) ≤ ν (∑ ξ ∈ Ξ, br β ξ * w ξ) := by
  intro ξ hξ
  have hβ := beta_add_of_lin io hl
  have hr : ∀ i, 0 ≤ r i := fun i => (hG i).1.le
  obtain ⟨Ξ', S⟩ := Set_exists hio hl fun i => (hG i).1
  have hχ : ∀ t (a : Fin 2 → Fin h → ℤ_[p]), (∀ i, r i * ‖β i (a i)‖ < expConvergenceRadius p) → coordinateAddChar 0 (χ t) a = 1 :=
    fun t a ha => h1 t _ (hT _ (ha 0))
  choose τ hτ using fun t => exists_characterTranslation S hG _ (hχ t)
  have hn : ∀ t a, ‖χ t a‖ ≤ 1 := fun t a => (norm_addChar_eq_one_of_trivial_on_small S (hχ t) fun _ => a).le
  have hb : ∀ ξ ∈ Ξ, br β ξ * w ξ ∈ CharacterSumFunctions β Set.univ r := fun ξ hξ =>
    mul_mem_characterSumFunctions_univ hr hβ _ (bracket_mem_characterSumFunctions (Set.mem_univ _)) _ (bd_sub128 hβ hr u (hw ξ hξ))
  have hC : ∀ c : CC, (C c : PS 1 CC) ∈ CharacterSumFunctions β Set.univ r := C_mem_characterSumFunctions₂ (additiveForm_apply_zero hβ) (Set.mem_univ _)
  set F := ∑ ξ ∈ Ξ, br β ξ * w ξ with hF
  have hFm : F ∈ CharacterSumFunctions β Set.univ r := (characterSumSubring₂ hr hβ ⊤).sum_mem hb
  have e : ∑ t, C (χ t (-ξ)) * τ t F = C (q : CC) * (br β ξ * w ξ) := by
    have e1 : ∀ t, C (χ t (-ξ)) * τ t F = ∑ η ∈ Ξ, C (χ t (η - ξ)) * (br β η * w η) := fun t => by
      rw [hF, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η hη => ?_
      rw [translate_bracket_mul_of_sublattice hβ (hτ t) u (fun a => h1 t _ (hu a)) η (hw η hη), ← mul_assoc, ← map_mul,
        ← AddChar.map_add_eq_mul, neg_add_eq_sub]
    simp only [e1]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem ξ hξ]
    · simp
    · intro η hη hne
      rw [← Finset.sum_mul, ← map_sum, h2, map_zero, zero_mul]
      exact fun hm => hne ((hΞ η).unique ⟨hη, by simp⟩ ⟨hξ, hm⟩)
  have h3 := bd_nu_sum hβ hr hν Finset.univ (fun t => C (χ t (-ξ)) * τ t F) (hν.1 F hFm).1 fun t _ => by
    obtain ⟨a1, a2⟩ := bd_tau hβ hr hν (hn t) (hτ t) F hFm
    refine ⟨mul_mem_characterSumFunctions_univ hr hβ _ (hC _) _ a1, ?_⟩
    rw [((hν.1 _ (hC _)).2 _ a1).1, seriesNorm_C_eq_norm hio hl hG hν]
    exact (mul_le_of_le_one_left (hν.1 _ a1).1 (hn t _)).trans a2
  rwa [e, ((hν.1 _ (hC _)).2 _ (hb ξ hξ)).1, seriesNorm_C_eq_norm hio hl hG hν,
    ((hν.1 _ (bracket_mem_characterSumFunctions (Set.mem_univ _))).2 _ (bd_sub128 hβ hr u (hw ξ hξ))).1,
    multiplicativeSpectralNorm_bracket (fun i => (hG i).1) hβ hν, one_mul] at h3

theorem bd_dec (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hr : ∀ i, 0 ≤ r i)
    (u : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]) (hβ' : ∀ i a b, β i (u (a + b)) = β i (u a) + β i (u b))
    (Ξ : Finset (Fin h → ℤ_[p])) (hΞ : ∀ a, ∃ ξ ∈ Ξ, ∃ a', a = ξ + u a') {f : PS 1 CC}
    (hf : f ∈ CharacterSumFunctions β Set.univ r) : ∃ w : (Fin h → ℤ_[p]) → PS 1 CC,
      (∀ ξ, w ξ ∈ CharacterSumFunctions (fun i a => β i (u a)) Set.univ r) ∧ f = ∑ ξ ∈ Ξ, br β ξ * w ξ := by
  classical
  obtain ⟨K, T, g, -, rfl, hg⟩ := hf
  choose π hπ a' ha' using hΞ
  refine ⟨fun ξ => ∑ a ∈ T with π a = ξ, br β (u (a' a)) * g a, fun ξ =>
    (characterSumSubring₂ (β := fun i a => β i (u a)) hr hβ' ⊤).sum_mem fun a ha =>
      ⟨K, DLe_bracket_mul (β := fun i a => β i (u a)) (a := a' a) (Set.mem_univ _) (hg a (Finset.mem_filter.1 ha).1)⟩, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Ξ) fun a _ => hπ a]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← mul_assoc, bracket_mul_bracket hβ, ← (Finset.mem_filter.1 ha).2, ← ha']

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
