import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.FixerImageOpen
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Eigenfunctions

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem io_chi_one {g : ℕ} (G : GaussField₂ p g) : G.io (chi p ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) = 1 := by simp [chi]

theorem norm_io_chi_le_one {g : ℕ} (G : GaussField₂ p g) (u : padicAbsGaloisGroup p) : ‖G.io (chi p u)‖ ≤ 1 := by
  rw [G.io_norm, chi, AbsoluteGrothendieck.W71.Fn.norm_zc_eq]
  exact PadicInt.norm_le_one _

theorem weight_one_cocycle_is_coboundary (hp : 3 ≤ p) {g : ℕ} (G : GaussField₂ p g) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) (hres : GaussFieldAbelConverse.IsRes A res)
    (φ : isometricAutFixing A.H → G.CC)
    (hco : ∀ σ τ, φ (σ * τ) = φ σ + G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 (φ τ))
    (h0 : ∀ σ, res σ = 1 → φ σ = 0)
    (hsm : ∀ ε : ℝ, 0 < ε → ∃ O : Set (padicInertiaSubgroup p), IsOpen O ∧ (1 : padicInertiaSubgroup p) ∈ O ∧
      ∀ v ∈ O, ∃ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) = v ∧ ‖φ σ‖ < ε) :
    ∃ y, ∀ σ, φ σ = G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 y - y := by
  classical
  obtain ⟨-, -, -, -, hall⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p G.CC (G.ext hL) A
  obtain ⟨-, hone, hop, -⟩ := hall res hres
  have exists_place_above₆ : ∀ σ τ, res σ = res τ → φ σ = φ τ := by
    intro σ τ h
    have h1 := hco σ (σ⁻¹ * τ)
    rw [mul_inv_cancel_left, h0 (σ⁻¹ * τ) (by rw [map_mul, map_inv, h, inv_mul_cancel]), map_zero, mul_zero,
      add_zero] at h1
    exact h1.symm
  let c : padicInertiaSubgroup p → G.CC := fun u => if h : ∃ σ, (res σ : padicInertiaSubgroup p) = u then φ h.choose else 0
  have hc : ∀ σ, c (res σ) = φ σ := by
    intro σ
    have h : ∃ τ, (res τ : padicInertiaSubgroup p) = res σ := ⟨σ, rfl⟩
    exact (dif_pos h).trans (exists_place_above₆ _ _ (Subtype.ext h.choose_spec))
  have hχ : ∀ u : padicInertiaSubgroup p, (G.ext hL).zp ((inertiaCyclotomicChar p u ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) =
      G.io (chi p (u : padicAbsGaloisGroup p)) := fun u => by rw [zpow_one]; rfl
  refine Exists.elim (GaussFieldAbelConverse.tateTwistH1VanishingCompletion_holds₂ p G.CC (G.ext hL) A res (A.U.subtype.comp res).range 1 c hp hres hop
    (fun u hu => hu) one_ne_zero ?_ ?_ ?_)
    fun y hy => ⟨y, fun σ => by rw [← hc, ← hχ]; exact hy.2 σ ⟨σ, rfl⟩⟩
  · rintro _ ⟨σ, rfl⟩
    change Tendsto c (𝓝[_] (res σ : padicInertiaSubgroup p)) (𝓝 (c (res σ)))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨O, hO, h1, hv⟩ := hsm ε hε
    have hn : (fun u => (res σ : padicInertiaSubgroup p)⁻¹ * u) ⁻¹' O ∈ 𝓝 (res σ : padicInertiaSubgroup p) :=
      (hO.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using h1)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with u hu
    obtain ⟨ρ, hρ, hs⟩ := hv _ hu
    have e : u = (res (σ * ρ) : padicInertiaSubgroup p) := by
      rw [map_mul, Subgroup.coe_mul, hρ, mul_inv_cancel_left]
    rw [e, hc, hc, hco, dist_eq_norm, add_sub_cancel_left, norm_mul, σ.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_io_chi_le_one G _)).trans_lt hs
  · rintro _ ⟨σ, rfl⟩
    change c (res σ) ∈ _
    rw [hc]
    refine (GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂ p G.CC (G.ext hL) A res hp hres).1 _ fun τ => ?_
    have h1 : res (GaussFieldAbelConverse.inc A τ) = 1 := (hone _).2 τ.2.2
    have h2 := hco (GaussFieldAbelConverse.inc A τ) σ
    rw [exists_place_above₆ _ σ (by rw [map_mul, h1, one_mul]), h0 _ h1, h1, zero_add, OneMemClass.coe_one, io_chi_one,
      one_mul] at h2
    exact h2.symm
  · intro σ τ _ _
    rw [← Subgroup.coe_mul, ← map_mul, hc, hc, hc, hχ, hco]

end
end AbsoluteGrothendieck.W71.Pn
