import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.IndicatorIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.BoundedSupport
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.InertInvariance
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness
open ArtinGalois.LocalZetaUnfolding

section V
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem q_gt (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := by exact_mod_cast one_lt_q x

theorem eps_lt (x : LocalCorrespondence.LF) {ε : ℝ} (hε : 0 < ε) : ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → (x.q : ℝ) ^ (-(l : ℤ)) < ε := by
  have hq := q_gt x
  obtain ⟨l₀, hl₀⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hq)
  refine ⟨l₀, fun l hl => lt_of_le_of_lt ?_ hl₀⟩
  rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hq.le) hl

theorem dist_lt_iff' {ε : ℝ} (hε : 0 < ε) (p q : Fin n → Fin n → x.K) :
    dist p q < ε ↔ ∀ i j, ‖p i j - q i j‖ < ε := by
  rw [dist_pi_lt_iff hε]
  refine forall_congr' fun i => ?_
  rw [dist_pi_lt_iff hε]
  exact forall_congr' fun j => by rw [dist_eq_norm]

theorem mem_pi_nhds {N : Set (Matrix (Fin n) (Fin n) x.K)} (hN : N ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K)) :
    ∃ ε > 0, ∀ p : Matrix (Fin n) (Fin n) x.K, (∀ i j, ‖(p - 1) i j‖ < ε) → p ∈ N := by
  have hN' : N ∈ @nhds (Fin n → Fin n → x.K) _ (1 : Matrix (Fin n) (Fin n) x.K) := hN
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN'
  exact ⟨ε, hε, fun p hp => hb ((dist_lt_iff' hε p (1 : Matrix (Fin n) (Fin n) x.K)).2 fun i j => hp i j)⟩

theorem V_nhds (l : ℕ) : {p : Matrix (Fin n) (Fin n) x.K | InPrincipalCongruenceSubgroup l p} ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K) := by
  have hε : (0 : ℝ) < (x.q : ℝ) ^ (-(l : ℤ)) := zpow_pos (by linarith [q_gt x]) _
  have : @Metric.ball (Fin n → Fin n → x.K) _ (1 : Matrix (Fin n) (Fin n) x.K) ((x.q : ℝ) ^ (-(l : ℤ))) ⊆
      {p : Fin n → Fin n → x.K | InPrincipalCongruenceSubgroup (x := x) (n := n) l p} := by
    intro p hp i j
    exact ((dist_lt_iff' hε p (1 : Matrix (Fin n) (Fin n) x.K)).1 hp i j).le
  exact Filter.mem_of_superset (@Metric.ball_mem_nhds (Fin n → Fin n → x.K) _ _ _ hε) this

theorem V_small {N : Set (Matrix (Fin n) (Fin n) x.K)} (hN : N ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K)) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ p, InPrincipalCongruenceSubgroup l p → p ∈ N := by
  obtain ⟨ε, hε, h⟩ := mem_pi_nhds hN
  obtain ⟨l₀, hl₀⟩ := eps_lt x hε
  exact ⟨l₀, fun l hl p hp => h p fun i j => lt_of_le_of_lt (hp i j) (hl₀ l hl)⟩

theorem V_det {l : ℕ} (hl : 1 ≤ l) {p : Matrix (Fin n) (Fin n) x.K} (hp : InPrincipalCongruenceSubgroup l p) : ‖p.det‖ = 1 := by
  have hq := q_gt x
  have h1 : (x.q : ℝ) ^ (-(l : ℤ)) ≤ (SymplecticTransfer.qv x.v)⁻¹ := by
    show (x.q : ℝ) ^ (-(l : ℤ)) ≤ (x.q : ℝ)⁻¹
    rw [_root_.zpow_neg, zpow_natCast]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hq.le (by omega))
  have := ArtinGaloisProofs.SplitInversionFormula.det_near (x := x) (m := n) (f := fun i j => (1 : Matrix (Fin n) (Fin n) x.K) i j)
    (g := fun i j => p i j)
    (fun i j => by show ‖(1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ 1; rw [Matrix.one_apply]; split_ifs <;> simp)
    (fun i j => le_trans (by show ‖p i j - (1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ _; rw [← Matrix.sub_apply]; exact hp i j) h1)
    (by rw [show Matrix.of (fun i j => (1 : Matrix (Fin n) (Fin n) x.K) i j) = 1 from rfl, Matrix.det_one, norm_one])
  exact this

end V

end ArtinGaloisProofs.LocalDataUniqueness
