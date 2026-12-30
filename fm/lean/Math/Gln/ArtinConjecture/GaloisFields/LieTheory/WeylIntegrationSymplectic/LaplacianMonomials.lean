import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.TorusPoint
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra Finset MeasureTheory ArtinGalois.AW

variable {n : ℕ}

def mono (s : Multiset ℕ) (g : grp n False) : ℂ := (s.map (qn g)).prod
def hq (s : Multiset ℕ) : Lr n := (s.map fun m : ℕ => SymmetrizedPowerSum (m : ℤ)).prod

lemma mono_zero : mono (n := n) 0 = fun _ => 1 := by funext g; simp [mono]

lemma mono_cons (m : ℕ) (s : Multiset ℕ) : mono (n := n) (m ::ₘ s) = (fun g => qn g m) * mono s := by
  funext g; simp [mono]

lemma hq_multiset_cons (m : ℕ) (s : Multiset ℕ) : hq (n := n) (m ::ₘ s) = SymmetrizedPowerSum (m : ℤ) * hq s := by simp [hq]

lemma smooth_mono (s : Multiset ℕ) : Smooth (mono (n := n) s) := by
  induction s using Multiset.induction_on with
  | empty => rw [mono_zero]; exact Smooth.const 1
  | cons m s ih => rw [mono_cons]; exact (smooth_symplecticPowerSum m).mul ih

lemma monomial_torusPoint_eq_ev (s : Multiset ℕ) (θ : Fin n → ℝ) : mono s (dg θ) = ev θ (hq s) := by
  induction s using Multiset.induction_on with
  | empty => simp [mono, hq]
  | cons m s ih => rw [mono_cons, hq_multiset_cons, Pi.mul_apply, ih, qn_dg_eq_ev_Qm, map_mul]

lemma Gam_mul_right {F G H : grp n False → ℂ} (hG : Smooth G) (hH : Smooth H) :
    Gam F (G * H) = G * Gam F H + H * Gam F G := by
  rw [Smooth.Gam_comm, hG.Gam_mul_left hH, Smooth.Gam_comm (F := H), Smooth.Gam_comm (F := G)]

lemma Gam_const_right (F : grp n False → ℂ) (c : ℂ) : Gam F (fun _ => c) = 0 := by
  rw [Smooth.Gam_comm, Smooth.Gam_const_left]

theorem tr_Gam (m : ℕ) (s : Multiset ℕ) (θ : Fin n → ℝ) :
    Gam (fun g => qn g m) (mono s) (dg θ) = ev θ ((-(1 / 2) : ℂ) • B (SymmetrizedPowerSum (m : ℤ)) (hq s)) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [mono_zero, Gam_const_right]
    simp [hq, B_one]
  | cons l t ih =>
    rw [mono_cons, Gam_mul_right (smooth_symplecticPowerSum l) (smooth_mono t), hq_multiset_cons, B_mul_right, carreDuChamp_symplecticPowerSum, carreDuChamp_symmetrizedPowerSum]
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [ih, monomial_torusPoint_eq_ev, qn_dg_eq_ev_Qm, qn_dg_eq_ev_Qm, qn_dg_natAbs_eq_ev_Qm]
    rw [show ((l : ℤ) - m) = -((m : ℤ) - l) by ring, Qm_neg_eq]
    simp only [map_smul, map_add, map_mul, map_sub, smul_eq_mul]
    push_cast; ring

def lt (n : ℕ) (m : ℕ) : Lr n := (-(m : ℂ) / 2) • ∑ k ∈ range m, (SymmetrizedPowerSum (k : ℤ) * SymmetrizedPowerSum ((m : ℤ) - k) + SymmetrizedPowerSum ((m : ℤ) - 2 * k))

lemma laplacian_qn_torusPoint_eq_ev (m : ℕ) (θ : Fin n → ℝ) : Lap (fun g => qn g m) (dg θ) = ev θ (lt n m) := by
  rw [laplacian_symplecticPowerSum, lt, map_smul, map_sum, smul_eq_mul, neg_div]
  show -((m : ℂ) / 2) * ∑ k ∈ range m, (qn (dg θ) k * qn (dg θ) (m - k) +
    qn (dg θ) (Int.natAbs (((m - k : ℕ) : ℤ) - k))) = _
  refine congrArg (fun x => -((m : ℂ) / 2) * x) (Finset.sum_congr rfl fun k hk => ?_)
  have hk' := Finset.mem_range.1 hk
  rw [map_add, map_mul, qn_dg_eq_ev_Qm, qn_dg_eq_ev_Qm, qn_dg_natAbs_eq_ev_Qm]
  rw [show ((m - k : ℕ) : ℤ) = (m : ℤ) - k by omega, show (m : ℤ) - k - k = (m : ℤ) - 2 * k by ring]

theorem tr_Lap (s : Multiset ℕ) : ∃ r : Lr n, (∀ θ, Lap (mono s) (dg θ) = ev θ r) ∧
    Sop (hq s) = ((-2 : ℂ) • r) * SymplecticWeylDenominator := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0, fun θ => ?_, ?_⟩
    · rw [mono_zero, Smooth.Lap_const]; simp
    · simp [hq, Sop_one]
  | cons m t ih =>
    obtain ⟨rt, h1, h2⟩ := ih
    refine ⟨lt n m * hq t + SymmetrizedPowerSum (m : ℤ) * rt - B (SymmetrizedPowerSum (m : ℤ)) (hq t), fun θ => ?_, ?_⟩
    · rw [mono_cons, (smooth_symplecticPowerSum m).Lap_mul (smooth_mono t)]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply]
      rw [laplacian_qn_torusPoint_eq_ev, monomial_torusPoint_eq_ev, qn_dg_eq_ev_Qm, h1, tr_Gam]
      simp only [map_add, map_sub, map_mul, map_smul, smul_eq_mul]
      ring
    · rw [hq_multiset_cons, Sop_mul, radial_identity_symmetrizedPowerSum₂, h2, lt]
      set S : Lr n := ∑ k ∈ range m, (SymmetrizedPowerSum (k : ℤ) * SymmetrizedPowerSum ((m : ℤ) - k) + SymmetrizedPowerSum ((m : ℤ) - 2 * k)) with hS
      have hc : (-2 : Lr n) * algebraMap ℂ (Lr n) (-(m : ℂ) / 2) = algebraMap ℂ (Lr n) (m : ℂ) := by
        rw [← map_ofNat (algebraMap ℂ (Lr n)) 2, ← map_neg, ← map_mul]; congr 1; ring
      simp only [Algebra.smul_def]
      rw [show (algebraMap ℂ (Lr n)) (-2 : ℂ) = -2 by rw [map_neg, map_ofNat]]
      linear_combination (-(hq t * S * SymplecticWeylDenominator)) * hc

end ArtinGaloisProofs.SymplecticWeylMoments
