import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.W83.GenusFunctionFields
open Module

theorem lin_main : DiagonalFormKernelOrthogonal := by
  intro K _ d n Y a C ha hC hB
  classical
  let Φ : (Fin d → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun la => ∑ i, la i • Y i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, smul_smul] }
  have hR : LinearMap.range Φ = Submodule.span K (Set.range Y) := by
    ext v; rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]; exact Iff.rfl
  let ψ : (Fin d → K) →ₗ[K] Module.Dual K (Fin d → K) :=
    LinearMap.mk₂ K (fun la μ => ∑ i, a i * la i * μ i)
      (fun x y z => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
      (fun c x y => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring))
      (fun x y z => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun c x y => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring))
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro la hla
    funext i
    have h1 : ψ la (Pi.single i 1) = 0 := by rw [LinearMap.mem_ker.mp hla]; rfl
    have h2 : ψ la (Pi.single i 1) = a i * la i := by
      show ∑ j, a j * la j * (Pi.single i (1 : K) : Fin d → K) j = a i * la i
      simp [Pi.single_apply]
    rw [h2] at h1
    simpa [ha i] using h1
  let P : Submodule K (Fin d → K) := C.comap Φ
  have hA : P.map ψ ≤ (LinearMap.ker Φ).dualAnnihilator := by
    rintro _ ⟨la, hla, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    exact hB la w hla (LinearMap.mem_ker.mp hw)
  have h1 : finrank K P ≤ finrank K (LinearMap.ker Φ).dualAnnihilator :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ψ hψ P)).le.trans (Submodule.finrank_mono hA)
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker Φ)
  have h3 := LinearMap.finrank_range_add_finrank_ker Φ
  let Φ' := Φ.domRestrict P
  have h5 := LinearMap.finrank_range_add_finrank_ker Φ'
  have h6 : LinearMap.range Φ' = C := by
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq, hR]
    exact inf_eq_right.mpr hC
  have h7 : (LinearMap.ker Φ').map P.subtype = LinearMap.ker Φ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hy ▸ rfl)
    · intro hx
      have hxP : x ∈ P := by
        show Φ x ∈ C
        rw [LinearMap.mem_ker.mp hx]; exact C.zero_mem
      exact ⟨⟨x, hxP⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx), rfl⟩
  have h8 := Submodule.finrank_map_subtype_eq P (LinearMap.ker Φ')
  rw [h7] at h8
  rw [h6] at h5
  rw [Module.finrank_fin_fun] at h2 h3
  rw [← hR]
  omega

end AbsoluteGrothendieck.W83.GenusFunctionFields
