import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Limits.Part00

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem logDerivation_tendsto {S : gaussFieldSetting p CC} {D : Fin S.g → CC → CC} (hD : isLogDerivations S D)
    (hde : S.de ≠ 0) (hbd : ∀ j, ∀ a ∈ S.FF, ‖S.de ^ 3 * D j a‖ ≤ ‖a‖) (l : Fin S.g)
    {u : ℕ → CC} {a : CC} (hu : ∀ k, u k ∈ S.FF) (ha : a ∈ S.FF)
    (hlim : Filter.Tendsto u Filter.atTop (nhds a)) :
    Filter.Tendsto (fun k => D l (u k)) Filter.atTop (nhds (D l a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  have h2 : Filter.Tendsto (fun k => ‖S.de‖⁻¹ ^ 3 * ‖u k - a‖) Filter.atTop (nhds 0) := by
    have := hlim.const_mul (‖S.de‖⁻¹ ^ 3)
    rwa [mul_zero] at this
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h2
  rw [← isLogDerivations_sub hD l (hu k) ha]
  exact norm_derivation_le_inv_pow_three_mul hde hbd l (S.FF.sub_mem (hu k) ha)

theorem logDerivLimitClosed_thm_at (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC)
    (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC) {h : ℕ}
    (P : Fin h → isometricAutFixing S.FF → ℤ_[p]) (f : Fin h → ℕ → CC) (rf : Fin h → ℕ → ℕ → CC)
    (ka : Fin h → ℕ → isometricAutFixing S.FF → ℤ_[p]) (w : Fin S.g → Fin h → CC) :
    logDerivLimitClosedAt S ε r κ D P f rf ka w := by
  intro hS hd la hla i j l
  obtain ⟨-, hD, hbd, hcomm, hde, hcl, -⟩ := hS
  have hf : ∀ i k, f i k ∈ S.FF := fun i k => (hd.1 i k).1
  have hne : ∀ i k, f i k ≠ 0 := fun i k => (hd.1 i k).2.1
  have hmem : ∀ i j, la i j ∈ S.FF := fun i j =>
    mem_gaussField_of_tendsto hcl (fun k => logDerivApproximant_mem hD hf i k j) (hla i j)
  have t1 := logDerivation_tendsto hD hde hbd l (fun k => logDerivApproximant_mem hD hf i k j) (hmem i j) (hla i j)
  have t2 := logDerivation_tendsto hD hde hbd j (fun k => logDerivApproximant_mem hD hf i k l) (hmem i l) (hla i l)
  have hsym : (fun k => D l (logDerivApproximant D f i k j)) = fun k => D j (logDerivApproximant D f i k l) := by
    funext k
    simp only [logDerivApproximant]
    rw [isLogDerivations_div hD l (isLogDerivations_mem hD j (hf i k)) (hf i k) (hne i k),
      isLogDerivations_div hD j (isLogDerivations_mem hD l (hf i k)) (hf i k) (hne i k), hcomm j l (f i k) (hf i k)]
    ring
  rw [hsym] at t1
  exact tendsto_nhds_unique t1 t2

theorem logDerivLimitClosed_thm : logDerivLimitClosed := by
  intro p _ CC _ _ _ _ _ S ε r κ D h P f rf ka w
  exact logDerivLimitClosed_thm_at S ε r κ D P f rf ka w

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
