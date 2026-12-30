import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.ComponentDivisibility
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.WeightAdditivity

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped TensorProduct
open PadicHodge PadicHodge.G PadicHodge.W ArtinSoluble.P ArtinGalois.TateSenFontaineInputs Filter Topology

namespace ArtinGaloisProofs.CrystallineDeRhamInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem no_inv (hT1 : @TateSenSemilinearTwist p _) {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ} (ho : IsOpen (H : Set (Γ p)))
    (hμ : IsChar H μ) {δ : Γ p} (hw : wt μ δ⁻¹ ≠ 0) (x : ℂ_[p])
    (hx : (∀ g ∈ H, ((δ (μ g : Qp p) : Qp p) : ℂ_[p]) * σC g x = x) ∨
      ∀ g ∈ H, ((δ ((μ g)⁻¹ : (Qp p)ˣ).val : Qp p) : ℂ_[p]) * σC g x = x) : x = 0 := by
  by_contra h0
  have hδ : IsChar H fun g => Units.map (δ : Qp p →* Qp p) (μ g) :=
    ⟨fun a ha b hb => by simp only [hμ.1 a ha b hb, map_mul],
      (isometry_gal δ).continuous.comp_continuousOn hμ.2⟩
  obtain ⟨U, uo, hU⟩ := fix_char ho hδ
  have hc : IsChar (H ⊓ U) μ := ⟨fun a ha b hb => hμ.1 a ha.1 b hb.1, hμ.2.mono fun a ha => ha.1⟩
  refine hw ((hT1.1 (H ⊓ U) μ δ⁻¹ (ho.inter uo) hc ?_).1.1 ?_)
  · intro a ha b hb
    rw [inv_inv]
    exact hU a ha.2 b hb.1
  · rcases hx with hx | hx
    · exact ⟨x, h0, fun g hg => by rw [inv_inv]; exact hx g hg.1⟩
    · refine ⟨x⁻¹, inv_ne_zero h0, fun g hg => ?_⟩
      have h := hx g hg.1
      rw [Units.val_inv_eq_inv_val, map_inv₀, PadicComplex.coe_eq, map_inv₀] at h
      rw [inv_inv, map_inv₀, ← inv_inj, mul_inv, inv_inv, inv_inv]
      simpa [PadicComplex.coe_eq] using h

theorem eps_fix (δ g : Γ p) : δ (epsL g : Qp p) = epsL g := AlgEquiv.commutes δ _

theorem tD_pow_dvd_iff_xB_pow_dvd {v : BdRPlus p} (K : ℕ) : tD p ^ K ∣ v ↔ xiBdRPlus p ^ K ∣ v :=
  (tBdRPlus_associated_xi.pow_pow).dvd_iff_dvd_left

theorem dvd_inv (H : Subgroup (Γ p)) (a : Γ p → (Qp p)ˣ) (v : BdRPlus p)
    (hv : ∀ g ∈ H, fD p (a g) * σDp g v = v) (K : ℕ)
    (hN : ∀ i < K, ∀ x : ℂ_[p],
      (∀ g ∈ H, (((a g * epsL g ^ (i : ℤ) : (Qp p)ˣ) : Qp p) : ℂ_[p]) * σC g x = x) → x = 0) :
    ∀ i ≤ K, tD p ^ i ∣ v := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    obtain ⟨u, rfl⟩ := ih (Nat.le_of_succ_le hi)
    rw [pow_succ]
    refine mul_dvd_mul_left _ (tBdRPlus_associated_xi.dvd_iff_dvd_left.2 ((thetaBdR_eq_zero_iff_xi_dvd u).1 (hN i hi _ fun g hg => ?_)))
    have h := hv g hg
    rw [map_mul, map_pow, galois_tBdRPlus, mul_pow, ← map_pow] at h
    have e : fD p (((a g * epsL g ^ (i : ℤ) : (Qp p)ˣ)) : Qp p) * σDp g u = u := by
      refine mul_left_cancel₀ (pow_ne_zero i (tBdRPlus_associated_xi.ne_zero_iff.2 xB_ne_zero)) ?_
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, zpow_natCast, map_mul]
      linear_combination h
    have := congrArg (thD p) e
    rwa [map_mul, thetaBdR_algClosureToBdRPlus, thetaBdR_galois] at this

theorem comp_inv {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {μ : Γ p → (Qp p)ˣ}
    {z : Qp p ⊗[ℤ_[p]] BdRPlus p} (hz : ∀ g ∈ H, (μ g : Qp p) • algClosureTensorMap (σP g) z = z) (δ : Γ p) :
    ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ V ≤ H ∧
      ∀ g ∈ V, fD p (δ (μ g : Qp p)) * σDp g (evP δ z) = evP δ z := by
  obtain ⟨U, uo, hU⟩ := exists_open_subgroup_evP_mul_eq z δ
  refine ⟨H ⊓ U, ho.inter uo, inf_le_left, fun g hg => ?_⟩
  have h := congrArg (evP δ) (hz g hg.1)
  rwa [evP_smul, evP_tmap_galois, hU _ (U.inv_mem hg.2)] at h

variable (hT1 : @TateSenSemilinearTwist p _) (hT2 : @TateWeightUnique p _) {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ}
include hT1 hT2

theorem pos_zero (ho : IsOpen (H : Set (Γ p))) (hμ : IsChar H μ)
    (hw : ∀ s, ∃ m : ℤ, 0 < m ∧ wt μ s = m) (z : Qp p ⊗[ℤ_[p]] BdRPlus p)
    (hz : ∀ g ∈ H, (μ g : Qp p) • algClosureTensorMap (σP g) z = z) : z = 0 := by
  refine eq_zero_of_forall_evP_eq_zero fun δ => ?_
  obtain ⟨V, vo, hVH, hV⟩ := comp_inv ho hz δ
  refine haus_dvd (xiBdRPlus p) fun K => (tD_pow_dvd_iff_xB_pow_dvd K).1 ?_
  refine dvd_inv V (fun g => Units.map (δ : Qp p →* Qp p) (μ g)) _ hV K (fun i _ x hx => ?_) K le_rfl
  have hc : IsChar V μ := ⟨fun a ha b hb => hμ.1 a (hVH ha) b (hVH hb), hμ.2.mono hVH⟩
  refine no_inv hT1 vo (char_eps hc i) (δ := δ) ?_ x (Or.inl fun g hg => ?_)
  · obtain ⟨m, hm, e⟩ := hw δ⁻¹
    rw [wt_add hT2 vo hc, e, ← Int.cast_add, Int.cast_ne_zero]
    omega
  · refine Eq.trans ?_ (hx g hg)
    simp [eps_fix]

theorem per_dvd (ho : IsOpen (H : Set (Γ p))) (hμ : IsChar H μ)
    (hw : ∀ s, ∃ m : ℤ, 0 < m ∧ wt μ s = m) (k : ℕ) (z : Qp p ⊗[ℤ_[p]] BdRPlus p)
    (hz : ∀ g ∈ H, (((μ g)⁻¹ * epsL g ^ (-(k : ℤ)) : (Qp p)ˣ) : Qp p) • algClosureTensorMap (σP g) z = z) (δ : Γ p) :
    tD p ^ (k + 1) ∣ evP δ z := by
  obtain ⟨V, vo, hVH, hV⟩ := comp_inv ho hz δ
  refine dvd_inv V (fun g => Units.map (δ : Qp p →* Qp p) ((μ g)⁻¹ * epsL g ^ (-(k : ℤ)))) _ hV (k + 1)
    (fun i hi x hx => ?_) (k + 1) le_rfl
  have hc : IsChar V μ := ⟨fun a ha b hb => hμ.1 a (hVH ha) b (hVH hb), hμ.2.mono hVH⟩
  refine no_inv hT1 vo (char_eps hc ((k : ℤ) - i)) (δ := δ) ?_ x (Or.inr fun g hg => ?_)
  · obtain ⟨m, hm, e⟩ := hw δ⁻¹
    rw [wt_add hT2 vo hc, e, ← Int.cast_add, Int.cast_ne_zero]
    omega
  · refine Eq.trans ?_ (hx g hg)
    congr 2
    simp [eps_fix, zpow_sub₀, mul_comm, div_eq_mul_inv]
    ring

end
end ArtinGaloisProofs.CrystallineDeRhamInclusion
