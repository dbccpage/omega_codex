import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.NonzeroUniformWeights.CharacterTwist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.U1
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments Polynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Classical

theorem twist_keeps_weight_multiplicity_atEveryPrime : TwistKeepsWeightMultiplicityAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hyp V M hVo hMo hMn hMV ψ ψ' hψ hψ'M hψ'Z Th hTh k hk
  obtain ⟨hfdM, -, -, ⟨S, hS⟩, hC⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_main_atEveryPrime p H0 F ρ hyp M hMn hMo
  choose c' hc' using fun x => (hC x).1
  have hcom : ∀ x, Commute Th (c' x) := fun x => (hC x).2.2 Th (c' x) hTh (hc' x)
  have : Finite (V ⧸ M.subgroupOf V) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ V M hVo hMo
  let _ : Fintype (V ⧸ M.subgroupOf V) := Fintype.ofFinite _
  have hS' := hS Th hTh
  obtain ⟨h1, h2, -⟩ := u1_proj p Th S k hS'
  have hE := u1_eproj p Th S k hS' h1
  have hce : ∀ x, Commute (aeval Th (u1_P p S k)) (c' x) := fun x =>
    u1_comm_aeval p Th (c' x) (hcom x) _
  have key : ∀ χ : V →* ℂ_[p]ˣ, (∀ m : V, (m : F) ∈ M → χ m = 1) →
      (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V χ :
          Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) : ℂ_[p]) =
        (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p])⁻¹ * ∑ x : V ⧸ M.subgroupOf V,
          (((χ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
            LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S k) * c' ((Quotient.out x : V) : F)) := by
    intro χ hχ
    have hcA : Commute (aeval Th (u1_P p S k)) (u1_avg p M V χ c') := by
      unfold u1_avg
      exact (Commute.sum_right _ _ _ fun x _ => (hce _).smul_right _).smul_right _
    rw [← u1_trace_inf p _ _ _ _ hE (u1_avg_proj p M V hMn χ hχ c' hc') hcA]
    unfold u1_avg
    rw [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  have hmul : ∀ m : V, (m : F) ∈ M → (ψ * ψ') m = 1 := fun m hm => by
    rw [MonoidHom.mul_apply, hψ m hm, hψ'M m hm, mul_one]
  have hterm : ∀ x : V ⧸ M.subgroupOf V,
      ((((ψ * ψ') (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
          LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S k) * c' ((Quotient.out x : V) : F)) =
        (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
          LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S k) * c' ((Quotient.out x : V) : F)) := by
    intro x
    by_cases hx : ∃ m ∈ M, ((Quotient.out x : V) : F) * m ∈ GaloisEigenclassElements p ρ
    · obtain ⟨m, hm, hZm⟩ := hx
      have h3 := hψ'Z (Quotient.out x * ⟨m, hMV hm⟩) hZm
      rw [map_mul, hψ'M ⟨m, hMV hm⟩ hm, mul_one] at h3
      rw [MonoidHom.mul_apply, h3, mul_one]
    · push Not at hx
      rw [AbsoluteGrothendieck.SenOperatorFreeProP.Top.galois_weightSpaceTraceVanishing_holds_atEveryPrime p H0 F ρ hyp M hMn hMo k _ Th _ _ hk hTh (hc' _) h1 h2 hx,
        mul_zero, mul_zero]
  have e1 := key (ψ * ψ') hmul
  have e2 := key ψ hψ
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← e2] at e1
  exact_mod_cast e1

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.U1
