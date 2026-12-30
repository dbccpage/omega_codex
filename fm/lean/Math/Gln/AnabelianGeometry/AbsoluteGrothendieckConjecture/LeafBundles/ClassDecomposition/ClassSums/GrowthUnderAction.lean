import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem shiftedConnection_mem_sections (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p) (c : Cp)
    {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e r) r) :
    shiftedConnection N.B c w ∈ idempotentBundleSections (N.B.e r) r :=
  sec_sub_mem (N.B.connectionMem r hrad w hw) (sec_Csmul_mem c hw)

theorem shiftedConnection_iterate_mem_sections (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    (c : Cp) {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e r) r) (k : ℕ) :
    (shiftedConnection N.B c)^[k] w ∈ idempotentBundleSections (N.B.e r) r := by
  induction k with
  | zero => exact hw
  | succ k ih => rw [Function.iterate_succ_apply']; exact shiftedConnection_mem_sections N hrad c ih

theorem shiftedConnection_smul (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    (c a : Cp) {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp} (hw : w ∈ idempotentBundleSections (N.B.e r) r) :
    shiftedConnection N.B c (a • w) = a • shiftedConnection N.B c w := by
  unfold shiftedConnection
  rw [connection_smul_of_mem_sections N.B hrad a hw, smul_sub, Csmul_eq, Csmul_eq, smul_comm c a w]

theorem rho_shiftedConnection (N : leafBundle S L Y) (σ : N.H) {r : ℝ}
    (hrad : r ∈ admissibleNormRadii Cp p) (c : Cp) {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hw : w ∈ idempotentBundleSections (N.B.e r) r) :
    N.B.ρ σ (shiftedConnection N.B c w) =
      S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • shiftedConnection N.B (chiTwistedAction S σ c) (N.B.ρ σ w) := by
  have hc : ((σ : G) • c) = S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * chiTwistedAction S σ c := by
    unfold chiTwistedAction
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  unfold shiftedConnection
  rw [map_sub, N.B.rho_nabla r hrad σ w hw, N.B.ρ_semi r hrad σ _ (C_mem_tateAlgebraEqualRadius₇ r c) w hw, N.v_eq σ]
  rw [powerSeries_act_C, Csmul_eq, Csmul_eq, Csmul_eq, smul_sub, smul_smul, hc]

theorem rho_shift_iter (N : leafBundle S L Y) (σ : N.H) {r : ℝ}
    (hrad : r ∈ admissibleNormRadii Cp p) (c : Cp) {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hw : w ∈ idempotentBundleSections (N.B.e r) r) (k : ℕ) :
    N.B.ρ σ ((shiftedConnection N.B c)^[k] w) = S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ k •
      (shiftedConnection N.B (chiTwistedAction S σ c))^[k] (N.B.ρ σ w) := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply, pow_zero, one_smul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      rho_shiftedConnection N σ hrad c (shiftedConnection_iterate_mem_sections N hrad c hw k), ih,
      shiftedConnection_smul N hrad _ _
        (shiftedConnection_iterate_mem_sections N hrad _ (N.B.ρ_mem r hrad σ w hw) k),
      smul_smul, ← pow_succ']

theorem vectorGrowthLe_rho_shift (N : leafBundle S L Y) (σ : N.H) {r : ℝ}
    (hrad : r ∈ admissibleNormRadii Cp p) {c : Cp} {t : ℝ} {w : Fin N.B.n → MvPowerSeries (Fin S.g) Cp}
    (hw : w ∈ idempotentBundleSections (N.B.e r) r)
    (hs : ∀ s : ℝ, t < s → ∃ K : ℝ, ∀ k : ℕ, vectorGaussNorm r ((shiftedConnection N.B c)^[k] w) ≤ K * s ^ k) :
    N.B.ρ σ w ∈ idempotentBundleSections (N.B.e r) r ∧ ∀ s : ℝ, t < s → ∃ K : ℝ, ∀ k : ℕ,
      vectorGaussNorm r ((shiftedConnection N.B (chiTwistedAction S σ c))^[k] (N.B.ρ σ w)) ≤ K * s ^ k := by
  refine ⟨N.B.ρ_mem r hrad σ w hw, fun s hst => ?_⟩
  obtain ⟨K, hK⟩ := hs s hst
  obtain ⟨Kρ, hKρ⟩ := N.B.ρ_bdd r hrad σ
  refine ⟨max Kρ 0 * K, fun k => ?_⟩
  have hχ : ‖S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tateToGaussCompletion_unit S _
  have h2 : vectorGaussNorm r ((shiftedConnection N.B (chiTwistedAction S σ c))^[k] (N.B.ρ σ w)) =
      vectorGaussNorm r (N.B.ρ σ ((shiftedConnection N.B c)^[k] w)) := by
    rw [rho_shift_iter N σ hrad c hw k, vectorGaussNorm_smul₂, norm_pow, hχ, one_pow, one_mul]
  rw [h2]
  have hm := shiftedConnection_iterate_mem_sections N hrad c hw k
  calc vectorGaussNorm r (N.B.ρ σ ((shiftedConnection N.B c)^[k] w))
      ≤ Kρ * vectorGaussNorm r ((shiftedConnection N.B c)^[k] w) := hKρ _ hm
    _ ≤ max Kρ 0 * vectorGaussNorm r ((shiftedConnection N.B c)^[k] w) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (vectorGaussNorm_nonneg₄ r _)
    _ ≤ max Kρ 0 * (K * s ^ k) := mul_le_mul_of_nonneg_left (hK k) (le_max_right _ _)
    _ = max Kρ 0 * K * s ^ k := by ring

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
