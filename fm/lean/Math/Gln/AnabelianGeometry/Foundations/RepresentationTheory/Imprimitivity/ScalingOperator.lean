import Mathlib

namespace PadicSections
namespace G

open Module

variable {k : Type} [Field k] {M : Type} [AddCommGroup M] [Module k M]

theorem exists_end_smul_on_summands {ι : Type} [DecidableEq ι] (Y : ι → Submodule k M) (hind : iSupIndep Y)
    (htop : iSup Y = ⊤) (c : ι → k) :
    ∃ S : Module.End k M, ∀ i, ∀ v ∈ Y i, S v = c i • v := by
  have hI : DirectSum.IsInternal Y :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap Y) hI
  refine ⟨(DirectSum.toModule k ι M (fun i => c i • (Y i).subtype)) ∘ₗ
    (e.symm : M →ₗ[k] DirectSum ι (fun i => Y i)), ?_⟩
  intro i v hv
  have h1 : (e.symm : M →ₗ[k] DirectSum ι (fun i => Y i)) v =
      DirectSum.lof k ι (fun i => Y i) i ⟨v, hv⟩ := by
    apply e.injective
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of Y i ⟨v, hv⟩).symm
  rw [LinearMap.comp_apply, h1, DirectSum.toModule_lof]
  rfl

theorem exists_injective_end_smul_on_summands {ι : Type} [DecidableEq ι] (Y : ι → Submodule k M) (hind : iSupIndep Y)
    (htop : iSup Y = ⊤) (c : ι → k) (hc : ∀ i, c i ≠ 0) :
    ∃ S : Module.End k M, Function.Injective S ∧ ∀ i, ∀ v ∈ Y i, S v = c i • v := by
  obtain ⟨S, hS⟩ := exists_end_smul_on_summands Y hind htop c
  obtain ⟨S', hS'⟩ := exists_end_smul_on_summands Y hind htop (fun i => (c i)⁻¹)
  refine ⟨S, ?_, hS⟩
  have hleft : ∀ v, S' (S v) = v := by
    intro v
    have hv : v ∈ iSup Y := by rw [htop]; trivial
    refine Submodule.iSup_induction Y (motive := fun v => S' (S v) = v) hv ?_ ?_ ?_
    · intro i x hx
      rw [hS i x hx, hS' i ((c i) • x) ((Y i).smul_mem _ hx), smul_smul,
        inv_mul_cancel₀ (hc i), one_smul]
    · simp
    · intro x y hx hy
      simp only [map_add, hx, hy]
  exact Function.LeftInverse.injective hleft

end G
end PadicSections
