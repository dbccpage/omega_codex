import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassCombinationCoefficients
open Function Module

theorem exists_coeff {k Ω I K : Type} [Field k] [CommRing Ω] [Algebra k Ω] [Fintype K] (f : I → K → k) (P : I → Ω)
    (h : ∀ ν : Ω →ₗ[k] k, ∃ c, ∀ i, ν (P i) = f i c) : ∃ y : K → Ω, ∀ i, P i = ∑ c, algebraMap k Ω (f i c) * y c := by
  classical
  let Pl := Finsupp.linearCombination k P
  let fl := Finsupp.linearCombination k f
  have le : LinearMap.ker fl ≤ LinearMap.ker Pl := fun u hu => by
    rw [LinearMap.mem_ker] at hu ⊢
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun ν => ?_
    obtain ⟨c, hc⟩ := h ν
    have : ν ∘ₗ Pl = LinearMap.proj c ∘ₗ fl := by
      ext i
      simp [Pl, fl, hc]
    exact (LinearMap.congr_fun this u).trans (by simp [hu])
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (((LinearMap.ker fl).liftQ Pl le).comp fl.quotKerEquivRange.symm.toLinearMap)
  refine ⟨fun c => φ (Pi.single c 1), fun i => ?_⟩
  have e := LinearMap.congr_fun hφ (fl.quotKerEquivRange (Submodule.Quotient.mk (Finsupp.single i 1)))
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply,
    LinearMap.quotKerEquivRange_apply_mk] at e
  have ef : fl (Finsupp.single i 1) = f i := by simp [fl]
  have eP : Pl (Finsupp.single i 1) = P i := by simp [Pl]
  rw [ef, eP] at e
  rw [← e]
  conv_lhs => rw [pi_eq_sum_univ' (f i), map_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [map_smul, Algebra.smul_def]

end ArtinAllFieldsProofs.ClassCombinationCoefficients
