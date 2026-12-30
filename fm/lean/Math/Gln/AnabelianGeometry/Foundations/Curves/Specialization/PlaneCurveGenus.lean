import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.GrowthPowers
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.RiemannRochHypotheses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace G
namespace PlaneCurveGenusBound

open Polynomial PadicSections.B UltralimitFunctionField

variable {k0 L0 : Type} [Field k0] [Field L0] [Algebra k0 L0]

theorem linearIndependent_pow_fin_of_transcendental₃ (x : L0) (hx : Transcendental k0 x) (n : ℕ) :
    LinearIndependent k0 (fun a : Fin n => x ^ (a : ℕ)) := by
  have hb := (Polynomial.basisMonomials k0).linearIndependent
  have hker : LinearMap.ker (Polynomial.aeval x : k0[X] →ₐ[k0] L0).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx)
  have h2 := (hb.map' _ hker).comp (fun a : Fin n => (a : ℕ)) Fin.val_injective
  have he : (fun a : Fin n => x ^ (a : ℕ)) =
      ((⇑(Polynomial.aeval x : k0[X] →ₐ[k0] L0).toLinearMap ∘ ⇑(Polynomial.basisMonomials k0)) ∘
        fun a : Fin n => (a : ℕ)) := by
    ext a
    simp [Polynomial.coe_basisMonomials]
  rw [he]
  exact h2

theorem pole_y (hk : IsAlgClosed k0) (hF : IsFunField k0 L0) (y : L0) :
    ∃ Dy : HDiv k0 L0, (∀ V, 0 ≤ Dy V) ∧ InL Dy y ∧ Dy.deg ≤ UltralimitFunctionField.functionDegree₂ k0 L0 y := by
  have := hk
  by_cases hy0 : y = 0
  · refine ⟨0, fun V => le_refl _, fun V t ht => by simp [hy0], by simp [HDiv.deg]⟩
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base k0 L0 hF
  obtain ⟨Ey, hEy⟩ := hdiv y hy0
  refine ⟨poleDiv Ey, poleDiv_nonneg Ey, inL_poles ⟨Ey, hEy, rfl⟩, ?_⟩
  by_cases hy : Transcendental k0 y
  · have h := ((PadicSections.K.poleDegreeEqFieldDegree_holds k0 L0 hF y hy).2 Ey hEy).2
    have he : PadicSections.O.DivisorPolePart₂ Ey = poleDiv Ey := by
      ext V; simp [poleDiv, PadicSections.O.DivisorPolePart₂, max_comm]
    rw [he] at h
    unfold UltralimitFunctionField.functionDegree₂
    omega
  · have halg : IsAlgebraic k0 y := not_not.1 hy
    have h1 : (minpoly k0 y).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible k0 (minpoly.irreducible halg.isIntegral)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k0 y h1
    have hc0 : c ≠ 0 := by rintro rfl; exact hy0 (by rw [← hc, map_zero])
    have hE0 : Ey = 0 := PadicSections.V.divisor_eq_zero_of_isDivOf_const hunif hc0 (by rw [hc]; exact hEy)
    subst hE0
    have : poleDiv (K := k0) (F := L0) 0 = 0 := by ext V; simp [poleDiv]
    rw [this]
    simp [HDiv.deg]


theorem genus_le (hk : IsAlgClosed k0) (hF : IsFunField k0 L0) (t y : L0) (ht : Transcendental k0 t)
    (hli : LinearIndependent (IntermediateField.adjoin k0 ({t} : Set L0))
      (fun b : Fin (UltralimitFunctionField.functionDegree₂ k0 L0 t) => y ^ (b : ℕ)))
    (hd1 : 1 ≤ UltralimitFunctionField.functionDegree₂ k0 L0 t) (g : ℤ) (hg : IsGenus k0 L0 g) :
    g ≤ ((UltralimitFunctionField.functionDegree₂ k0 L0 t : ℤ) - 1) * (UltralimitFunctionField.functionDegree₂ k0 L0 y : ℤ) := by
  classical
  have := hk
  set A := IntermediateField.adjoin k0 ({t} : Set L0)
  set d := UltralimitFunctionField.functionDegree₂ k0 L0 t with hd
  obtain ⟨Et, hEt⟩ := (PadicSections.K.poleDegreeEqFieldDegree_holds k0 L0 hF t ht).1
  have hdt := ((PadicSections.K.poleDegreeEqFieldDegree_holds k0 L0 hF t ht).2 Et hEt).2
  have he : PadicSections.O.DivisorPolePart₂ Et = poleDiv Et := by
    ext V; simp [poleDiv, PadicSections.O.DivisorPolePart₂, max_comm]
  rw [he] at hdt
  set Dt := poleDiv Et
  have hdegt : Dt.deg = (d : ℤ) := by rw [← hdt]; rfl
  have hDt0 : ∀ V, 0 ≤ Dt V := poleDiv_nonneg Et
  have htL : InL Dt t := inL_poles ⟨Et, hEt, rfl⟩
  obtain ⟨Dy, hDy0, hyL, hDyd⟩ := pole_y hk hF y
  set N : ℕ := (2 * g).toNat
  set AN : HDiv k0 L0 := ((d : ℤ) - 1) • Dy + (N : ℤ) • Dt
  have hmem : ∀ p : Fin (N + 1) × Fin d, t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) ∈ LSp AN := by
    intro p
    have h1 : InL ((N : ℤ) • Dt) (t ^ (p.1 : ℕ)) := by
      refine inRiemannRoch_mono_divisor (fun V => ?_) (pow_inRiemannRoch_smul htL _)
      simp only [Finsupp.smul_apply, smul_eq_mul]
      have : ((p.1 : ℕ) : ℤ) ≤ (N : ℤ) := by have := p.1.2; omega
      exact mul_le_mul_of_nonneg_right this (hDt0 V)
    have h2 : InL (((d : ℤ) - 1) • Dy) (y ^ (p.2 : ℕ)) := by
      refine inRiemannRoch_mono_divisor (fun V => ?_) (pow_inRiemannRoch_smul hyL _)
      simp only [Finsupp.smul_apply, smul_eq_mul]
      have : ((p.2 : ℕ) : ℤ) ≤ (d : ℤ) - 1 := by have := p.2.2; omega
      exact mul_le_mul_of_nonneg_right this (hDy0 V)
    exact (PadicSections.V.CPMove_mem _ _).2 (PadicSections.V.CPMove_mul_mem h1 h2)
  let sA : A := ⟨t, IntermediateField.mem_adjoin_simple_self k0 t⟩
  have hsA : Transcendental k0 sA :=
    (transcendental_algebraMap_iff (algebraMap A L0).injective).1 ht
  have hφ0 := linearIndependent_smul (linearIndependent_pow_fin_of_transcendental₃ sA hsA (N + 1)) hli
  have hφe : (fun p : Fin (N + 1) × Fin d => sA ^ (p.1 : ℕ) • y ^ (p.2 : ℕ)) =
      fun p => t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) := by
    ext p
    rw [Algebra.smul_def]
    rfl
  rw [hφe] at hφ0
  let ψ : Fin (N + 1) × Fin d → LSp AN := fun p => ⟨_, hmem p⟩
  have hψ : LinearIndependent k0 ψ := LinearIndependent.of_comp (LSp AN).subtype hφ0
  have := (hg.1 AN).1
  have hcard := hψ.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hrr : 2 * g - 1 ≤ AN.deg → (Module.finrank k0 (LSp AN) : ℤ) = AN.deg + 1 - g :=
    riemannRochLargeDegree_holds k0 L0 hk hF g hg AN
  have hdegA : AN.deg = ((d : ℤ) - 1) * Dy.deg + (N : ℤ) * d := by
    rw [PadicSections.V.CPMove_deg_add, divisor_deg_zsmul₇, divisor_deg_zsmul₇, hdegt]
  have hDyn : 0 ≤ Dy.deg := deg_nonneg_of_effective₄ hDy0
  have hN : 2 * g ≤ (N : ℤ) := Int.self_le_toNat _
  have hd1' : (1 : ℤ) ≤ d := by exact_mod_cast hd1
  have hN0 : (0 : ℤ) ≤ N := Int.natCast_nonneg _
  have hcond : 2 * g - 1 ≤ AN.deg := by rw [hdegA]; nlinarith
  have hfin := hrr hcond
  rw [hdegA] at hfin
  have hc : ((N : ℤ) + 1) * d ≤ (Module.finrank k0 (LSp AN) : ℤ) := by exact_mod_cast hcard
  have hDyd' : Dy.deg ≤ (UltralimitFunctionField.functionDegree₂ k0 L0 y : ℤ) := hDyd
  nlinarith

end PlaneCurveGenusBound
end G
end PadicSections
