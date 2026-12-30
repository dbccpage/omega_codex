import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.UnitLogarithm
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.CoefficientTwist
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ClassTwist
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section V3
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}

theorem second_difference_log_eq_zero (hN1 : N1) (hN3 : N3) (hL3 : L3) (S : Sv P r) (ζ : S.K ≃+* S.K) (s : Module.End ℚ_[l] S.Z)
    (hZt : AutomorphismActsOnCover S ζ s) {m : ℕ} (p : Fin m → PolarIndex r) (c : Fin m → k.1) (σ : Au l) (hσ : IsIsometryFixingField k σ) (z : S.Z) (u : S.K)
    (hu : U1 u) (hz0 : S.at z 0 = S.C.toCe.cl u - S.C.toCe.cl (CoeffTwist S.C.toLr σ u) -
      S.C.toCe.cl (CoeffTwist S.C.toLr σ.symm u) + S.C.toCe.cl u)
    (hW : ∑ i, P.al (c i) * S.V.lg (p i) (s z - z) = 0) :
    PolarCombination S ζ p c (lo l u) + PolarCombination S ζ p c (lo l u) - PolarCombination S ζ p c (CoeffTwist S.C.toLr σ (lo l u)) -
      PolarCombination S ζ p c (CoeffTwist S.C.toLr σ.symm (lo l u)) = 0 := by
  have hN := hN1 S.K S.C.toCe
  have hQl := bundledCover_splitting_padic_condition hL3 S
  have hσ' := galois_fixing_symm σ hσ
  have hcl : ∀ a b : S.K, IsUnit a → IsUnit b → S.C.toCe.cl (a * b) = S.C.toCe.cl a + S.C.toCe.cl b :=
    fun a b ha hb => (hN.2.1 a b ha hb).1
  have hunit : ∀ w : S.K, U1 w → IsUnit w := fun w hw => by
    obtain ⟨v, -, hv, -⟩ := hN.1 w hw
    exact isUnit_iff_exists_inv.2 ⟨v, hv⟩
  have hcl1 : S.C.toCe.cl (1 : S.K) = 0 := by
    have h := hcl 1 1 isUnit_one isUnit_one
    rw [mul_one] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hN3a := (hN3 l S.K S.C.toCe hQl).1
  have hlo1 : lo l (1 : S.K) = 0 := by
    have h := (hN3a 1 (by simp [U1])).2.2.2.2 1 (by simp [U1])
    rw [mul_one] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have htwistOneUnit : ∀ (τ' : Au l), IsIsometryFixingField k τ' → U1 (CoeffTwist S.C.toLr τ' u) := fun τ' h' => by
    unfold U1 at *
    rw [show CoeffTwist S.C.toLr τ' u - 1 = CoeffTwist S.C.toLr τ' (u - 1) by
      rw [coeffTwist_sub S.C.toLr τ' h'.1, coeffTwist_one S.C.toLr τ' h'.1], norm_coeffTwist S.C.toLr τ' h'.1]
    exact hu
  have hinv : ∀ w : S.K, U1 w → ∃ v, U1 v ∧ w * v = 1 := fun w hw => by
    obtain ⟨v, hv1, hv, -⟩ := hN.1 w hw
    exact ⟨v, lt_of_le_of_lt hv1 hw, hv⟩
  obtain ⟨vb, hvb, hbv⟩ := hinv _ (htwistOneUnit σ hσ)
  obtain ⟨vc, hvc, hcv⟩ := hinv _ (htwistOneUnit σ.symm hσ')
  have hclinv : ∀ w v : S.K, U1 w → U1 v → w * v = 1 → S.C.toCe.cl v = -S.C.toCe.cl w := fun w v hw hv hwv => by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← hcl _ _ (hunit w hw) (hunit v hv), hwv, hcl1]
  have hloinv : ∀ w v : S.K, U1 w → U1 v → w * v = 1 → lo l v = -lo l w := fun w v hw hv hwv => by
    have h := (hN3a w hw).2.2.2.2 v hv
    rw [hwv, hlo1] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h.symm
  have hUU := principalUnit_mul₂ S.C.toCe _ _ hu hu
  have hUb := principalUnit_mul₂ S.C.toCe _ _ hUU hvb
  have hU := principalUnit_mul₂ S.C.toCe _ _ hUb hvc
  have hzU : S.at z 0 = S.C.toCe.cl (u * u * vb * vc) := by
    rw [hz0, hcl _ _ (hunit _ hUb) (hunit _ hvc), hcl _ _ (hunit _ hUU) (hunit _ hvb), hcl _ _ (hunit _ hu) (hunit _ hu),
      hclinv _ _ (htwistOneUnit σ hσ) hvb hbv, hclinv _ _ (htwistOneUnit σ.symm hσ') hvc hcv]
    abel
  have hT := polarCombination_log_eq_zero hN1 hN3 hL3 S ζ s hZt p c z _ hU hzU hW
  have hl1 : lo l (CoeffTwist S.C.toLr σ u) = CoeffTwist S.C.toLr σ (lo l u) :=
    log_map_eq_map_log hN3 S hQl (CoefficientTwistRingHom S σ hσ) (fun x => (norm_coeffTwist S.C.toLr σ hσ.1 x).le) u hu (htwistOneUnit σ hσ)
  have hl2 : lo l (CoeffTwist S.C.toLr σ.symm u) = CoeffTwist S.C.toLr σ.symm (lo l u) :=
    log_map_eq_map_log hN3 S hQl (CoefficientTwistRingHom S σ.symm hσ') (fun x => (norm_coeffTwist S.C.toLr σ.symm hσ'.1 x).le) u hu
      (htwistOneUnit σ.symm hσ')
  rw [(hN3a _ hUb).2.2.2.2 vc hvc, (hN3a _ hUU).2.2.2.2 vb hvb, (hN3a u hu).2.2.2.2 u hu,
    hloinv _ _ (htwistOneUnit σ hσ) hvb hbv, hloinv _ _ (htwistOneUnit σ.symm hσ') hvc hcv, hl1, hl2] at hT
  simp only [← polarCombinationHom_apply] at hT ⊢
  simp only [map_add, map_neg] at hT
  linear_combination hT
end V3
end PadicSections.G.LocalCurveModels
