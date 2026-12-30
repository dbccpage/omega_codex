import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

def PadicIntToSubring (S : Subring (PadicAlgCl p))
    (h : ∀ x : ℤ_[p], ((x : ℚ_[p]) : PadicAlgCl p) ∈ S) : ℤ_[p] →+* S :=
  ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).codRestrict S h

theorem padicIntToSubring_coe (S : Subring (PadicAlgCl p))
    (h : ∀ x : ℤ_[p], ((x : ℚ_[p]) : PadicAlgCl p) ∈ S) (x : ℤ_[p]) :
    ((PadicIntToSubring S h x : S) : PadicAlgCl p) = ((x : ℚ_[p]) : PadicAlgCl p) := rfl

theorem cont_coe : Continuous fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p) := by
  have h1 : Continuous fun y : ℚ_[p] => (y : PadicAlgCl p) := by
    have : (fun y : ℚ_[p] => (y : PadicAlgCl p)) = fun y => y • (1 : PadicAlgCl p) := by
      funext y; exact Algebra.algebraMap_eq_smul_one y
    rw [this]; exact (continuous_id (X := ℚ_[p])).smul (continuous_const (y := (1 : PadicAlgCl p)))
  exact h1.comp continuous_subtype_val

theorem finite_free_of_padicInt_basis (S : Subring (PadicAlgCl p))
    (h : ∀ x : ℤ_[p], ((x : ℚ_[p]) : PadicAlgCl p) ∈ S) (f : ℕ) (b : Fin f → S)
    (hb : ∀ x : S, ∃! a : Fin f → ℤ_[p],
      (x : PadicAlgCl p) = ∑ i, ((a i : ℚ_[p]) : PadicAlgCl p) * (b i : PadicAlgCl p)) :
    @WRing p _ S _ _ (PadicIntToSubring S h).toAlgebra _ := by
  let _ : Algebra ℤ_[p] S := (PadicIntToSubring S h).toAlgebra
  let L : (Fin f → ℤ_[p]) →ₗ[ℤ_[p]] S :=
    { toFun := fun a => ∑ i, a i • b i
      map_add' := by intro a c; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r a; simp [Finset.smul_sum, mul_smul] }
  have hL : ∀ a, ((L a : S) : PadicAlgCl p) =
      ∑ i, ((a i : ℚ_[p]) : PadicAlgCl p) * (b i : PadicAlgCl p) := by
    intro a
    show ((∑ i, a i • b i : S) : PadicAlgCl p) = _
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  have hinj : Function.Injective L := by
    intro a c hac
    obtain ⟨a0, -, hu⟩ := hb (L a)
    have h1 := hu a (hL a)
    have h2 := hu c (by rw [hac]; exact hL c)
    rw [h1, h2]
  have hsurj : Function.Surjective L := by
    intro x
    obtain ⟨a, ha, -⟩ := hb x
    exact ⟨a, Subtype.ext ((hL a).trans ha.symm)⟩
  let e : (Fin f → ℤ_[p]) ≃ₗ[ℤ_[p]] S := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  have hc : Continuous e := by
    apply continuous_induced_rng.2
    have : (Subtype.val ∘ e) = fun a : Fin f → ℤ_[p] =>
        ∑ i, ((a i : ℚ_[p]) : PadicAlgCl p) * (b i : PadicAlgCl p) := by
      funext a; exact hL a
    rw [this]
    exact continuous_finsetSum _ fun i _ =>
      (cont_coe.comp (continuous_apply i)).mul continuous_const
  let H := hc.homeoOfEquivCompactToT2 (f := e.toEquiv)
  let E : (Fin f → ℤ_[p]) ≃L[ℤ_[p]] S :=
    { e with continuous_toFun := hc, continuous_invFun := H.symm.continuous }
  exact ⟨Module.Free.of_basis (Module.Basis.ofEquivFun e.symm),
    Module.Finite.of_basis (Module.Basis.ofEquivFun e.symm), IsModuleTopology.iso E⟩

end Hzk
end G
end PadicSections
