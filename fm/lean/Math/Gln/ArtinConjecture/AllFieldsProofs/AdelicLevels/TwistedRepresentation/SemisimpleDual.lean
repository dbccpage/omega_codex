import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.GaloisRepresentations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis

noncomputable section
open ArtinSoluble ArtinSoluble.L NumberField
open scoped Matrix
namespace ArtinAllFieldsProofs.TwistedDualRep.SemisimpleDual
variable {p n : ℕ} [Fact p.Prime] {k : DworkFamily.St.Fld}

theorem rep_inv {ρ : DworkFamily.St.Rep p n} (hρ : DworkFamily.St.IsRep k ρ) {g : DworkFamily.St.AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal k) :
    ρ g⁻¹ = (ρ g)⁻¹ := by
  have h1 : ρ 1 = 1 := mul_eq_left.1 ((hρ.1 1 (one_mem _) 1 (one_mem _)).symm.trans (by rw [mul_one]))
  exact eq_inv_of_mul_eq_one_left (by rw [← hρ.1 _ (inv_mem hg) _ hg, inv_mul_cancel, h1])

def E : Submodule (DworkFamily.St.Ql p) (Fin n → DworkFamily.St.Ql p) ≃o (Submodule (DworkFamily.St.Ql p) (Fin n → DworkFamily.St.Ql p))ᵒᵈ :=
  Subspace.orderIsoFiniteDimensional.trans
    (Submodule.orderIsoMapComap (dotProductEquiv (DworkFamily.St.Ql p) (Fin n)).symm).dual

theorem mem_E {U : Submodule (DworkFamily.St.Ql p) (Fin n → DworkFamily.St.Ql p)} {y : Fin n → DworkFamily.St.Ql p} :
    y ∈ OrderDual.ofDual (E U) ↔ ∀ x ∈ U, y ⬝ᵥ x = 0 := by
  change y ∈ U.dualAnnihilator.map ((dotProductEquiv (DworkFamily.St.Ql p) (Fin n)).symm : Module.Dual _ _ →ₗ[DworkFamily.St.Ql p] _) ↔ _
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, Submodule.mem_dualAnnihilator]
  simp

theorem semisimple_dual₃ {ρ τ : DworkFamily.St.Rep p n} (hρ : DworkFamily.St.IsRep k ρ) (hs : RegularReciprocity.St.IsSemisimpleOver k ρ)
    (hd : ∀ g ∈ DworkFamily.St.Gal k, (τ g).val = (ρ g)⁻¹.valᵀ) : RegularReciprocity.St.IsSemisimpleOver k τ := by
  intro U hU
  have hUp : ∀ g ∈ DworkFamily.St.Gal k, ∀ y ∈ OrderDual.ofDual (E U), (ρ g).val *ᵥ y ∈ OrderDual.ofDual (E U) := by
    intro g hg y hy
    rw [mem_E] at hy ⊢
    intro x hx
    have e : (ρ g).valᵀ = (τ g⁻¹).val := by rw [hd _ (inv_mem hg), rep_inv hρ hg, inv_inv]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, e, dotProduct_comm]
    exact hy _ (hU _ (inv_mem hg) x hx)
  obtain ⟨Z, hZ, hc⟩ := hs (OrderDual.ofDual (E U)) hUp
  refine ⟨E.symm (OrderDual.toDual Z), fun g hg x hx => ?_, ?_⟩
  · have mz : ∀ {x : Fin n → DworkFamily.St.Ql p}, x ∈ E.symm (OrderDual.toDual Z) ↔ ∀ z ∈ Z, z ⬝ᵥ x = 0 := by
      intro x
      refine ⟨fun h z hz => ?_, fun h => ?_⟩
      · rw [← OrderDual.ofDual_toDual Z, ← E.apply_symm_apply (OrderDual.toDual Z)] at hz
        exact mem_E.1 hz x h
      · by_contra hn
        obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
        obtain ⟨z, rfl⟩ := (dotProductEquiv (DworkFamily.St.Ql p) (Fin n)).surjective φ
        refine hφ (h z ?_)
        rw [← OrderDual.ofDual_toDual Z, ← E.apply_symm_apply (OrderDual.toDual Z), mem_E]
        exact fun w hw => (Submodule.mem_bot _).1 (hφ' ▸ Submodule.mem_map_of_mem hw)
    rw [mz] at hx ⊢
    intro z hz
    rw [hd g hg, ← rep_inv hρ hg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    exact hx _ (hZ _ (inv_mem hg) z hz)
  · have h := E.symm.isCompl hc.dual
    rwa [OrderDual.toDual_ofDual, E.symm_apply_apply] at h

end ArtinAllFieldsProofs.TwistedDualRep.SemisimpleDual
