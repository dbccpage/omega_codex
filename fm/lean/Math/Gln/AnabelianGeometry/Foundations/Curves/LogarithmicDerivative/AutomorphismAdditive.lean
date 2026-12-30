import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Part01
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.ResidueRational
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueNondegenerate
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.PrincipalGenerator

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace CharacterProjectionAdditive

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)

theorem sh_add (γ : C.F ≃ₐ[Ω] C.F) (x y : C.F) : Δ.sh γ (x + y) = Δ.sh γ x + Δ.sh γ y := by
  unfold CoordinateDerivation₂.sh; rw [map_add, add_mul]

theorem sh_sub (γ : C.F ≃ₐ[Ω] C.F) (x y : C.F) : Δ.sh γ (x - y) = Δ.sh γ x - Δ.sh γ y := by
  unfold CoordinateDerivation₂.sh; rw [map_sub, sub_mul]

theorem sh_nsmul (γ : C.F ≃ₐ[Ω] C.F) (n : ℕ) (x : C.F) : Δ.sh γ (n • x) = n • Δ.sh γ x := by
  unfold CoordinateDerivation₂.sh; rw [map_nsmul, smul_mul_assoc]

def shA (γ : C.F ≃ₐ[Ω] C.F) : C.F →+ C.F where
  toFun := Δ.sh γ
  map_zero' := by unfold CoordinateDerivation₂.sh; simp
  map_add' := sh_add Δ γ

variable {G : Type} [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ)

theorem eh_map_sub (x y : C.F) : Δ.eh ρ ε (x - y) = Δ.eh ρ ε x - Δ.eh ρ ε y := by
  unfold CoordinateDerivation₂.eh; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [sh_sub, smul_sub]

theorem eh_map_nsmul (n : ℕ) (x : C.F) : Δ.eh ρ ε (n • x) = n • Δ.eh ρ ε x := by
  unfold CoordinateDerivation₂.eh; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [sh_nsmul, smul_comm]

end CharacterProjectionAdditive

open CharacterProjectionAdditive

theorem characterSum_mem_regularForms (hAu0 : CurveAutomorphismProperties) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) (hρ : ∀ g, ρ g ∈ RationalAutomorphisms k C) (h : C.F)
    (hh : h ∈ Δ.FormsWithBoundedPoles 0) : Δ.eh ρ ε h ∈ Δ.FormsWithBoundedPoles 0 := by
  unfold CoordinateDerivation₂.eh
  exact sum_mem fun g _ => zsmul_mem ((hAu0 p K k Ω hp hU C hC Δ (ρ g) (hρ g)).1 h hh) (ε g)

theorem characterSum_characterSum (hAu0 : CurveAutomorphismProperties) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) (hρ : ∀ g, ρ g ∈ RationalAutomorphisms k C) (hOd : IsAdmissibleClassFunction p Δ ρ ε)
    (h : C.F) : Δ.eh ρ ε (Δ.eh ρ ε h) = Fintype.card G • Δ.eh ρ ε h := by
  have h1 : ∀ g : G, Δ.sh (ρ g) (∑ g' : G, ε g' • Δ.sh (ρ g') h) =
      ∑ g' : G, ε g' • Δ.sh (ρ (g * g')) h := by
    intro g
    rw [show Δ.sh (ρ g) (∑ g' : G, ε g' • Δ.sh (ρ g') h) =
      shA Δ (ρ g) (∑ g' : G, ε g' • Δ.sh (ρ g') h) from rfl, map_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [map_zsmul]
    congr 1
    rw [map_mul, (hAu0 p K k Ω hp hU C hC Δ (ρ g') (hρ g')).2.2.1 (ρ g) (hρ g) h]
    rfl
  have h2 : ∀ g : G, ∑ g' : G, (ε g * ε g') • Δ.sh (ρ (g * g')) h =
      ∑ x : G, (ε g * ε (g⁻¹ * x)) • Δ.sh (ρ x) h := by
    intro g
    exact Fintype.sum_equiv (Equiv.mulLeft g) (fun g' => (ε g * ε g') • Δ.sh (ρ (g * g')) h)
      (fun x => (ε g * ε (g⁻¹ * x)) • Δ.sh (ρ x) h) (fun g' => by
        show _ = (ε g * ε (g⁻¹ * (g * g'))) • Δ.sh (ρ (g * g')) h
        rw [inv_mul_cancel_left])
  unfold CoordinateDerivation₂.eh
  simp_rw [h1, Finset.smul_sum, smul_smul, h2]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hOd.2.2.1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_smul, natCast_zsmul]

theorem residue_zero₃ {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) : Δ.rs V 0 = 0 := by
  have h := residue_smul_add hp hU hC Δ V 1 0 0
  simp only [smul_zero, add_zero, one_mul] at h
  have : Δ.rs V 0 + Δ.rs V 0 - Δ.rs V 0 = 0 := by rw [← h, sub_self]
  simpa using this

def ResiduePairingLinearMap {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (ξ : C.CurvePlace₂ →₀ C.F) : C.F →ₗ[Ω] Ω where
  toFun := Δ.pr ξ
  map_add' x y := by
    unfold CoordinateDerivation₂.pr; rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun V _ => ?_
    have h := residue_smul_add hp hU hC Δ V 1 (ξ V * x) (ξ V * y)
    rw [one_smul, one_mul, ← mul_add] at h; exact h
  map_smul' a x := by
    unfold CoordinateDerivation₂.pr
    rw [RingHom.id_apply, smul_eq_mul, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun V _ => ?_
    have h := residue_smul_add hp hU hC Δ V a (ξ V * x) 0
    rw [add_zero, residue_zero₃ hp hU hC Δ V, add_zero] at h
    rw [mul_smul_comm, h]

end PadicSections.G.Mv
