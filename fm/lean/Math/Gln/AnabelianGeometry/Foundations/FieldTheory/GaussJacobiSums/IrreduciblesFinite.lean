import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.MonicCharacterSums
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.MonicIrreducibleProducts
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.NewtonStatement

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset

variable {F R : Type} [Field F] [Fintype F] [CommRing R]

theorem mk_coeff_of {n : ℕ} {f : F[X]} (hf : f.Monic) (hn : f.natDegree = n) :
    mk n (fun i => f.coeff i) = f := by
  subst hn; exact mk_coeff hf

theorem effSum_eq (χ : MulChar F R) (ψ : AddChar F R) (n : ℕ) :
    EffectiveDivisorNewtonIdentity.effSum (fun x : MonicIrreducible F => x.1.natDegree) (fun x => lam χ ψ x.1) n = A χ ψ n := by
  unfold EffectiveDivisorNewtonIdentity.effSum A
  trans ∑ᶠ a ∈ (Set.univ : Set (Fin n → F)), lam χ ψ (mk n a)
  swap
  · rw [finsum_mem_univ, finsum_eq_sum_of_fintype]
  refine finsum_mem_eq_of_bijOn (fun (D : MonicIrreducible F →₀ ℕ) (i : Fin n) => (Phi D).coeff i) ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩ ?_
  · intro D hD E hE h
    simp only [Set.mem_setOf_eq] at hD hE
    apply Phi_injective
    rw [← mk_coeff_of (Phi_monic D) ((natDegree_Phi D).trans hD),
      ← mk_coeff_of (Phi_monic E) ((natDegree_Phi E).trans hE)]
    exact congrArg (mk n) h
  · intro a _
    obtain ⟨D, hD⟩ := Phi_surjective (mk_monic n a)
    refine ⟨D, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq]
      rw [← natDegree_Phi, hD, natDegree_mk]
    · funext i; simp only [hD, coeff_mk]
  · intro D hD
    simp only [Set.mem_setOf_eq] at hD
    rw [← lam_Phi, mk_coeff_of (Phi_monic D) ((natDegree_Phi D).trans hD)]

theorem MI_one_le_natDegree (x : MonicIrreducible F) : 1 ≤ x.1.natDegree :=
  Irreducible.natDegree_pos x.2.2

theorem MI_finite_setOf_natDegree_eq (n : ℕ) : {x : MonicIrreducible F | x.1.natDegree = n}.Finite := by
  refine (Set.finite_range (mk (F := F) n)).preimage Subtype.val_injective.injOn |>.subset ?_
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  exact ⟨_, mk_coeff_of x.2.1 hx⟩

end HasseDavenportLift
end G
end PadicSections
