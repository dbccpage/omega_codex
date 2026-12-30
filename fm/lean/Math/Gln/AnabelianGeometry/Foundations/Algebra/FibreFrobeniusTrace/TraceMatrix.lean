import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.Specialisation

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsFib2

open Polynomial FibPtsFib

variable {A0 R : Type} [CommRing A0] [CommRing R] (η : A0 →+* R) (F : A0[X])
  (σ : AdjoinRoot F →+* AdjoinRoot F)
  (hσ : ∀ c, fibreSpecialization η F (σ (AdjoinRoot.of F c)) = fibreSpecialization η F (AdjoinRoot.of F c))

theorem finite_B [Finite R] (hF : F.Monic) : Finite (AdjoinRoot (F.map η)) := by
  have := (AdjoinRoot.powerBasis' (hF.map η)).finite
  exact Module.finite_of_finite R

theorem phi_root : phi η F σ hσ (AdjoinRoot.root (F.map η)) = fibreSpecialization η F (σ (AdjoinRoot.root F)) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem phi_bij [Finite R] (hF : F.Monic) (y0 : A0)
    (hy0 : ∃ r, fibreSpecialization η F (AdjoinRoot.of F y0) = algebraMap R _ r)
    (hcl : ∀ a, a ∈ Subring.closure (Set.range σ ∪ {AdjoinRoot.of F y0})) :
    Function.Bijective (phi η F σ hσ) := by
  have := finite_B η F hF
  have hs := phi_surj η F σ hσ y0 hy0 hcl
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem deriv_unit (h : IsUnit (aeval (AdjoinRoot.root F) (derivative F))) :
    IsUnit (aeval (AdjoinRoot.root (F.map η)) (derivative (F.map η))) := by
  have e : fibreSpecialization η F (aeval (AdjoinRoot.root F) (derivative F)) =
      aeval (AdjoinRoot.root (F.map η)) (derivative (F.map η)) := by
    rw [aeval_def, hom_eval₂, derivative_map, aeval_def, eval₂_map, fibreSpecialization_root]
    congr 1
    ext c
    simp [AdjoinRoot.algebraMap_eq, fibreSpecialization_of]
  rw [← e]
  exact h.map _

theorem phi_cong (N p0 : ℕ)
    (h : ∃ c, σ (AdjoinRoot.root F) - AdjoinRoot.root F ^ N = (p0 : AdjoinRoot F) * c) :
    ∃ c, phi η F σ hσ (AdjoinRoot.root (F.map η)) - AdjoinRoot.root (F.map η) ^ N =
      (p0 : AdjoinRoot (F.map η)) * c := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fibreSpecialization η F c, ?_⟩
  rw [phi_root, ← fibreSpecialization_root, ← map_pow, ← map_sub, hc, map_mul, map_natCast]

theorem trace_eq [Nontrivial R] (hF : F.Monic) (e : AdjoinRoot (F.map η) ≃ₐ[R] AdjoinRoot (F.map η))
    (he : ∀ a, e (fibreSpecialization η F a) = fibreSpecialization η F (σ a)) (b : AdjoinRoot F)
    (M : Fin F.natDegree → Fin F.natDegree → A0)
    (hM : ∀ l : Fin F.natDegree, b * AdjoinRoot.root F ^ (l : ℕ) =
      ∑ j, AdjoinRoot.of F (M j l) * σ (AdjoinRoot.root F ^ (j : ℕ))) :
    LinearMap.trace R (AdjoinRoot (F.map η))
        (e.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft R (fibreSpecialization η F b)) =
      ∑ l, η (M l l) := by
  have hd : (F.map η).natDegree = F.natDegree := hF.natDegree_map η
  set pb := AdjoinRoot.powerBasis' (hF.map η) with hpb
  have hdim : pb.dim = F.natDegree := by rw [hpb, AdjoinRoot.powerBasis'_dim]; exact hd
  let bas := pb.basis.reindex (finCongr hdim)
  have hbas : ∀ i : Fin F.natDegree, bas i = AdjoinRoot.root (F.map η) ^ (i : ℕ) := by
    intro i
    simp [bas, Module.Basis.reindex_apply, PowerBasis.coe_basis, hpb, AdjoinRoot.powerBasis'_gen]
  have hf : ∀ l : Fin F.natDegree,
      (e.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft R (fibreSpecialization η F b)) (bas l) =
        ∑ j, η (M j l) • bas j := by
    intro l
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hbas, ← fibreSpecialization_root, ← map_pow, ← map_mul,
      hM l, map_sum]
    change e.symm _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, fibreSpecialization_of, ← he, map_mul, AlgEquiv.commutes, AlgEquiv.symm_apply_apply, hbas,
      ← fibreSpecialization_root, ← map_pow, Algebra.smul_def]
  rw [LinearMap.trace_eq_matrix_trace R bas, Matrix.trace]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hf l, Module.Basis.repr_sum_self]

end FibPtsFib2
end G
end PadicSections
