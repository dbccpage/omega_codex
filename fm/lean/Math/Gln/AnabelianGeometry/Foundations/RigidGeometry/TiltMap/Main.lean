import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.ReadingOnPoints
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.Uniqueness
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltMap.TranslateLifts
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem U0_of (hE1 : E1) (hM1 : M1) (hM3 : M3) (hL1 : L1) (hN1 : N1) (hN2 : N2) (hN4 : N4) (hW1 : W1) (hE2 : E2)
    (hG1 : G1) (hL0 : L0) (hL2 : L2) : U0 := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u
  obtain ⟨c, p, δ, hNr⟩ := exists_translate_near_lift hE1 hM1 hM3 hL1 X E i u
  have hex : ∃ c p δ, LiftsPointOnDiscs X E i (u + ct a c) p δ := ⟨c, p, δ, hNr⟩
  obtain ⟨hρδ, hδ1, x, hx, y, hy, hco, hdisc⟩ := hNr
  have hreg : ∀ j, (X.w j).1 = i → ∀ n < (0 : ℤ), S.C.co (X.ex x) j n = 0 ∧ S.C.co (X.ex y) j n = 0 :=
    fun j hj => ((hdisc j).2 hj).1
  obtain ⟨KB, iKB, CB, hCι, hla, h2B, hlaB1, hlaB2⟩ := exists_cover_of_lift_over_tilt hL0 hL2 Y U
  obtain ⟨-, hyp146⟩ := sub_mem_nearOriginSubgroup_iff_coords CB hG1 E.ok.2.2.2.2.2.1 Y.tt.1.ul.2.1 h2B hlaB1 hlaB2 hla
  obtain ⟨J₀, hJ₀⟩ := exists_systemHom_eq_pushforward hN1 hW1 hE2 U hx hy hco hreg hyp146
  have hRd := fun c' p' δ' (h : LiftsPointOnDiscs X E i (u + ct a c') p' δ') => tiltMap_read_on_points_mem_eb hN1 hW1 hE2 hG1 hL0 hL2 U J₀ hJ₀ h
  have hGaE : ReadsClassesAsPointsNearZero E.C E.la.1 E.γ := E.ok.2.2.2.2.2.2
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by have := (Fact.out : l.Prime).pos; positivity) P.ul.2.2.1
  obtain ⟨δ', hδ'1, hδ'⟩ := hRd c p δ ⟨hρδ, hδ1, x, hx, y, hy, hco, hdisc⟩
  have hCt : S.C.toCe.IsRadiusContinuous E.C.toCe J₀ := by
    refine ⟨ρ, hρ0, max δ' 0, max_lt hδ'1 zero_lt_one, fun z n hz => ?_⟩
    have h := hδ' z n 0 (by simp) (by
      have : S.dv (0 : Fin (r + 1) × ℂ_[l] →₀ ℤ) = 0 := by simp [Sv.dv]
      rw [this, sub_zero]; exact hz)
    simp only [Finsupp.sum_zero_index, sub_zero] at h
    exact (classToPoint_mem_nearOriginSubgroup_iff E.C hGaE (le_max_right _ _) (max_le hδ'1.le zero_le_one) ((J₀ z).1 n).2).1
      (nearOriginSubgroup_mono₃ _ (le_max_left _ _) h)
  have hlS := ck_norm_prime_lt_one S.C
  have hlE := ck_norm_prime_lt_one E.C
  have hlin := ((hN4 l S.K S.C.toCe hlS).2 E.K E.C.toCe hlE).2 J₀ S.V.md.2.1 E.V.md.2.1 hCt
  let J : CoverHom E S := { toFun := J₀, map_add' := J₀.map_add, map_smul' := fun c z => hlin c z }
  have hUc : IsInducedByPoint X E i u J := fun c' p' δ' h => hRd c' p' δ' h
  have huniq : ∀ J', IsInducedByPoint X E i u J' → J' = J := fun J' hJ' => isInducedByPoint_unique hW1 hN1 hN2 X E i u hex J' J hJ' hUc
  refine ⟨hex, ⟨J, hUc, huniq⟩, fun J' hJ' => ?_⟩
  rw [huniq J' hJ']
  exact ⟨hCt, fun z n => hJ₀ z n⟩
end PadicSections.G.LocalCurveModels
