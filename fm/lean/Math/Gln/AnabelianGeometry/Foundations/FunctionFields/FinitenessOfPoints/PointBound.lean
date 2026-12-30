import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.Defs

universe u

namespace PadicSections
namespace H

variable {A : Type} [AddCommGroup A]

theorem tAct_mem (σ : TOm ≃ₐ[ℚ] TOm) (q : TOm × TOm) (hq : q ∈ testPts TOm) :
    tAct σ q ∈ testPts TOm := by
  have h : q.2 ^ 2 = q.1 ^ 8 + 14 * q.1 ^ 4 + 1 := hq
  show (σ q.2) ^ 2 = (σ q.1) ^ 8 + 14 * (σ q.1) ^ 4 + 1
  have := congrArg σ h
  simpa [map_add, map_mul, map_pow, map_ofNat] using this

theorem levelSetsFinite_of_homothety_rigidity (D : JacobianGaloisData A) (hE : TEquiv D) (hH : HasGaloisHomothety D) (hR : HomothetyRigidity D) : TZm D := by
  intro m hm
  obtain ⟨d, σ, hd, hσ⟩ := hH m hm
  refine (hR d hd).subset ?_
  rintro c ⟨hc, a, ha⟩
  refine ⟨hc, tAct σ c, tAct_mem σ c hc, ?_⟩
  rw [hE σ c hc]
  exact hσ _ ⟨a, ha⟩

theorem TestOm_of (D : JacobianGaloisData A) (hZ : TZm D) (hC : TCount D) : TestOm := by
  intro L hL
  by_contra hinf
  obtain ⟨m, hm, hN⟩ := hC L hL hinf
  obtain ⟨S, hS, hsub⟩ := hN ((hZ m hm).toFinset.card + 1)
  have : S.card ≤ (hZ m hm).toFinset.card :=
    Finset.card_le_card (fun x hx => (Set.Finite.mem_toFinset _).2 (hsub hx))
  omega

theorem TestOm_of_jac (h : ExistsJacobianData) : TestOm := by
  obtain ⟨A, _, D, hE, hH, hR, hC⟩ := h
  exact TestOm_of D (levelSetsFinite_of_homothety_rigidity D hE hH hR) hC

theorem test_of_stages (hT : TransferStatement₂.{u}) (hJ : ExistsJacobianData) : TestCurveFinitePoints.{u} :=
  hT (TestOm_of_jac hJ)

end H
end PadicSections
