import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.CuspGroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs

noncomputable section
open Pointwise

namespace PadicSections.G.Kal

open B MultiplicityOne₂

theorem mem_stabilizer_iff_conj_mem_cuspGroup {l n : ℕ} {G E : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* G) (c : Fin n → π.ker) (C : Cv l) (S : Set (HPlace C.k C.L))
    (al : towerGaloisGroup₂ C.k C.L C.A l S ≃ₜ* π.ker) (W : towerPlace C.k C.L C.A l S) (i : Fin n) (f₀ : π.ker)
    (hf₀ : (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj f₀ • GenusZeroNumberField.KernelMarkedClosure π.ker c i) (σ : towerGaloisGroup₂ C.k C.L C.A l S) :
    σ ∈ twStab W ↔ f₀⁻¹ * al σ * f₀ ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i := by
  have h1 : σ ∈ twStab W ↔ al σ ∈ (twStab W).map al.toMulEquiv.toMonoidHom := by
    rw [Subgroup.mem_map_equiv]
    simp
  rw [h1, hf₀, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [MulAut.smul_def]

theorem cuspGroup_malnormal_and_nontrivial {l n : ℕ} [Fact l.Prime] {G E : Type} [Group G] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* G) (c : Fin n → π.ker) (C : Cv l) (S : Set (HPlace C.k C.L))
    (lab : Fin n → HPlace C.k C.L) (Q : ℕ) (al : towerGaloisGroup₂ C.k C.L C.A l S ≃ₜ* π.ker)
    (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S) (e : E) (hW : FrobeniusMarkingWitness π c C S lab Q al ph e) (i : Fin n) :
    (∀ f : π.ker, ∀ z ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i, z ≠ 1 → f * z * f⁻¹ ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i → f ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i) ∧
      ∃ z ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i, z ≠ 1 := by
  obtain ⟨-, hran, hS, -, -, hcu, -⟩ := hW
  obtain ⟨W, hWl, f₀, hf₀⟩ := hcu i
  have hy : lab i ∈ S := hran ▸ ⟨i, rfl⟩
  obtain ⟨⟨ι⟩, hmal⟩ := CuspGroupTorsion.cuspGroupProcyclic_holds l C S hS (lab i) hy W hWl
  have hmem := mem_stabilizer_iff_conj_mem_cuspGroup π c C S al W i f₀ hf₀
  refine ⟨fun f z hz hz1 hfz => ?_, ?_⟩
  · set x := al.symm (f₀ * z * f₀⁻¹) with hx
    set σ := al.symm (f₀ * f * f₀⁻¹) with hσ
    have hxm : x ∈ twStab W := by
      rw [hmem, hx, ContinuousMulEquiv.apply_symm_apply]; group; exact hz
    have hx1 : x ≠ 1 := by
      intro h
      apply hz1
      have : al x = 1 := by rw [h, map_one]
      rw [hx, ContinuousMulEquiv.apply_symm_apply] at this
      calc z = f₀⁻¹ * (f₀ * z * f₀⁻¹) * f₀ := by group
        _ = 1 := by rw [this]; group
    have hc : σ * x * σ⁻¹ ∈ twStab W := by
      rw [hmem, map_mul, map_mul, map_inv, hx, hσ, ContinuousMulEquiv.apply_symm_apply,
        ContinuousMulEquiv.apply_symm_apply]
      convert hfz using 1; group
    have := (hmem σ).1 (hmal σ x hxm hx1 hc)
    rw [hσ, ContinuousMulEquiv.apply_symm_apply] at this
    group at this; exact this
  · set y := ι (Multiplicative.ofAdd 1) with hy
    set x : towerGaloisGroup₂ C.k C.L C.A l S := (y : towerGaloisGroup₂ C.k C.L C.A l S) with hx
    refine ⟨f₀⁻¹ * al x * f₀, (hmem x).1 y.2, fun h => ?_⟩
    have h2 : al (x : towerGaloisGroup₂ C.k C.L C.A l S) = 1 := by
      calc al (x : towerGaloisGroup₂ C.k C.L C.A l S) = f₀ * (f₀⁻¹ * al x * f₀) * f₀⁻¹ := by group
        _ = 1 := by rw [h]; group
    have h3 : (x : towerGaloisGroup₂ C.k C.L C.A l S) = 1 := by
      rw [← map_one al] at h2; exact al.injective h2
    have h4 : y = 1 := Subtype.ext h3
    rw [hy] at h4
    rw [← map_one ι] at h4
    have h5 := ι.injective h4
    exact one_ne_zero (Multiplicative.ofAdd.injective h5)

end PadicSections.G.Kal
