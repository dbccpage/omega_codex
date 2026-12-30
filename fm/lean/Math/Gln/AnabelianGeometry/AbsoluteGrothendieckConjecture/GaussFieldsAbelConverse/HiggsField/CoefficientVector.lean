import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.ContinuousHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Limits.Part00

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse Filter Topology

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem et_beta {S : gaussFieldSetting p CC} {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ) {P : isometricAutFixing S.FF → ℤ_[p]}
    (hP : Hom S.FF P) :
    ∃ (β : Fin S.g → CC) (x' : CC), (∀ j, β j ∈ S.FF) ∧
      ∀ σ : isometricAutFixing S.FF, S.zp (P σ) = ∑ j, β j * S.zp (κ j σ) + (σ.1 x' - x') := by
  obtain ⟨c, hc⟩ := hyodoCocycleSplittingUniform_thm p S.F.natDegree ‖S.de‖
  have h0 : ∀ σ : isometricAutFixing S.FF, TendstoZeroAlongCofinite (fun _ : PUnit => S.zp (P σ)) := by
    intro σ
    rw [TendstoZeroAlongCofinite, Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  have hcont : isKrullContinuous S.FF (fun σ (_ : PUnit) => S.zp (P σ)) := by
    intro σ e he
    obtain ⟨k, hk⟩ := (tendsto_prime_rpow_neg_natCast_zero (p := p).eventually (gt_mem_nhds he)).exists
    obtain ⟨T, hT, hTe⟩ := hP.2 k
    refine ⟨T, hT, fun τ hτ _ => ?_⟩
    exact (norm_zp_sub_le_of_toZModPow_eq S k (hTe τ σ hτ)).trans hk.le
  have hcoc : ∀ (σ τ : isometricAutFixing S.FF) (i : PUnit),
      (fun σ (_ : PUnit) => S.zp (P σ)) (σ * τ) i =
        σ.1 ((fun σ (_ : PUnit) => S.zp (P σ)) τ i) + (fun σ (_ : PUnit) => S.zp (P σ)) σ i := by
    intro σ τ _
    simp only
    rw [hP.1, map_add, isometricAut_fixes_zp, add_comm]
  obtain ⟨β, x', hβ, -, -, -, -, e⟩ := hc CC S rfl rfl ε r κ hK PUnit
    (fun σ _ => S.zp (P σ)) (fun σ _ => norm_zp_apply_le_one S _) h0 hcont hcoc
  exact ⟨fun j => β j PUnit.unit, x' PUnit.unit, fun j => hβ j _, fun σ => e σ PUnit.unit⟩

theorem et_tendsto_beta {S : gaussFieldSetting p CC} {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} {D : Fin S.g → CC → CC} (hK : isKummerData S ε r κ)
    (hD : isLogDerivations S D) {P : isometricAutFixing S.FF → ℤ_[p]} {β : Fin S.g → CC} {x' : CC}
    (hβ : ∀ j, β j ∈ S.FF)
    (he : ∀ σ : isometricAutFixing S.FF, S.zp (P σ) = ∑ j, β j * S.zp (κ j σ) + (σ.1 x' - x'))
    {f : ℕ → CC} (hf : Approx S ε P f) (j : Fin S.g) :
    Tendsto (fun k => D j (f k) / f k) atTop (𝓝 (β j)) := by
  obtain ⟨c, hc⟩ := hyodoKummerIndependenceUniform_thm p S.F.natDegree ‖S.de‖
  have hB := hc CC S rfl rfl
  obtain ⟨rf, κf, hf⟩ := hf
  have hbd : ∀ k, ‖D j (f k) / f k - β j‖ ≤ (p : ℝ) ^ (c - k) := by
    intro k
    obtain ⟨hfk, hf0, hro, hku, hcong⟩ := hf k
    obtain ⟨u, hu⟩ := kummerLogDerivCoboundary_thm p CC S ε r κ D (f k) (rf k) (κf k) hK hD hfk hf0 hro hku
    refine hB ε r κ hK (fun j => D j (f k) / f k - β j) (x' - u) k
      (fun j => S.FF.sub_mem (S.FF.div_mem (isLogDerivations_mem hD j hfk) hfk) (hβ j)) (fun σ => ?_) j
    have e1 := hu σ
    have e2 := he σ
    have heq : ∑ j, (D j (f k) / f k - β j) * S.zp (κ j σ) - (σ.1 (x' - u) - (x' - u)) =
        S.zp (κf k σ) - S.zp (P σ) := by
      rw [map_sub]
      simp only [sub_mul, Finset.sum_sub_distrib]
      linear_combination e2 - e1
    rw [heq]
    exact norm_zp_sub_le_of_toZModPow_eq S k (hcong σ).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hbd (tendsto_prime_rpow_sub_natCast_zero c)

theorem et_eta_eq (apply_eq_root_pow_mul : KummerStatement) {S : gaussFieldSetting p CC} {ε : ℕ → CC}
    {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} {D : Fin S.g → CC → CC}
    (hK : isKummerData S ε r κ) (hD : isLogDerivations S D) {P : isometricAutFixing S.FF → ℤ_[p]} (hP : Hom S.FF P)
    {β : Fin S.g → CC} {x' : CC} (hβ : ∀ j, β j ∈ S.FF)
    (he : ∀ σ : isometricAutFixing S.FF, S.zp (P σ) = ∑ j, β j * S.zp (κ j σ) + (σ.1 x' - x')) :
    eta S ε D P = β := by
  obtain ⟨f, hf⟩ := apply_eq_root_pow_mul p CC S ε P hK.1 hP
  have hex : ∃ la, IsEta S ε D P la := ⟨β, f, hf, et_tendsto_beta hK hD hβ he hf⟩
  obtain ⟨f', hf', hl⟩ := Classical.epsilon_spec hex
  funext j
  exact tendsto_nhds_unique (hl j) (et_tendsto_beta hK hD hβ he hf' j)

end AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

end
