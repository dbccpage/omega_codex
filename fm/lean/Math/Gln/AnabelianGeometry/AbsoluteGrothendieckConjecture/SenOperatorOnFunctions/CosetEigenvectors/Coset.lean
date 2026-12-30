import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.CosetEigenvectors.LeftEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.DerivativeNaturality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.CosetEigenvectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open Classical in
def base_nu {F : Type} [Group F] (V : Subgroup F) (q : F) {R : ℕ} (μ : V → List (Fin R) → ℤ_[p]) :
    F → W0 R 2 → ℤ_[p] :=
  fun y s => if h : q⁻¹ * y ∈ V then μ ⟨q⁻¹ * y, h⟩ s.1 else 0

theorem base_co_smul {X I : Type} [Fintype I] (a : ℂ_[p]) (d : I → ℂ_[p]) (ν : X → I → ℤ_[p]) :
    co p (a • d) ν = a • co p d ν := by
  funext y; simp [co, Finset.mul_sum, mul_assoc]

theorem base_co_add {X I : Type} [Fintype I] (d d' : I → ℂ_[p]) (ν : X → I → ℤ_[p]) :
    co p (d + d') ν = co p d ν + co p d' ν := by
  funext y; simp [co, add_mul, Finset.sum_add_distrib]

theorem base_co_zero {X I : Type} [Fintype I] (ν : X → I → ℤ_[p]) : co p (0 : I → ℂ_[p]) ν = 0 := by
  funext y; simp [co]

variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] {ρ : H0 →* MulAut F}

theorem base_coset (hp : p ≠ 2) {T : Module.End ℂ_[p] (F → ℂ_[p])} (hT : IsSen p (ac p ρ) T)
    {V : Subgroup F} {H1 : Subgroup (padicInertiaSubgroup p)} (h10 : H1 ≤ H0) {ρ1 : H1 →* MulAut V}
    (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v) {R : ℕ}
    {μ : V → List (Fin R) → ℤ_[p]} (q : F) {c : H1 → V}
    (hnear : Near p H1 fun σ => (c σ : F) = q⁻¹ * ρ ⟨σ, h10 σ.2⟩ q)
    {Θ : W0 R 2 → W0 R 2 → ℂ_[p]} (hΘ : Der p ρ1 μ 2 c (fun _ => 1) Θ) (hs : isDiagonalisableIntEigen p Θ)
    (d : W0 R 2 → ℂ_[p]) : co p d (base_nu p V q μ) ∈ IntegerEigenvectorSpan T Set.univ := by
  classical
  obtain ⟨Hd, B, hdo, hdle, hBm, hBr, hBd⟩ := hΘ
  obtain ⟨Hn, hno, hnle, hN⟩ := hnear
  set H := Hd ⊓ Hn with hH
  have hHo : IsOpen (H : Set (padicInertiaSubgroup p)) := hdo.inter hno
  have hRep : isContinuousPadicRep p H B :=
    ⟨fun σ hσ τ hτ => hBr.1 σ hσ.1 τ hτ.1, fun k => (hBr.2 k).mono fun σ h hσ => h hσ.1⟩
  obtain ⟨ΘH, hΘH⟩ := continuousRep_has_derivative (p := p) (W0 R 2) H B hp hHo hRep
  have hEq : ΘH = Θ := by
    have hn := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p (W0 R 2) (W0 R 2) H H Hd (repMatrixComplexPadic p B) (repMatrixComplexPadic p B) ΘH Θ
      (fun j i => if j = i then 1 else 0) hHo le_rfl inf_le_left (fun σ _ j i => by
        simp only [padicIntToComplexPadic, apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]) hΘH hBd
    funext j i
    have := hn j i
    simp only [padicIntToComplexPadic, apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this
  subst hEq
  have hDat : Dat p (ac p ρ) H (base_nu p V q μ) B := by
    refine ⟨hHo, hRep, fun σ hσ y i => ?_⟩
    have hσ1 : σ ∈ H1 := hdle hσ.1
    have hσ0 : σ ∈ H0 := h10 hσ1
    have hac : ac p ρ σ y = ρ ⟨σ, hσ0⟩ y := by unfold ac; rw [dif_pos hσ0]
    have hc := hN ⟨σ, hσ1⟩ hσ.2
    have key : q⁻¹ * ρ ⟨σ, hσ0⟩ y = (c ⟨σ, hσ1⟩ : F) * ρ ⟨σ, hσ0⟩ (q⁻¹ * y) := by
      rw [hc, map_mul, map_inv]; group
    rw [hac]
    by_cases hy : q⁻¹ * y ∈ V
    · have hm : q⁻¹ * ρ ⟨σ, hσ0⟩ y ∈ V := by
        rw [key]
        exact V.mul_mem (c _).2 (by rw [← hρ1 ⟨σ, hσ1⟩ ⟨_, hy⟩]; exact (ρ1 _ _).2)
      have e1 := hBm ⟨σ, hσ1⟩ hσ.1 ⟨_, hy⟩ i
      rw [inv_one, mul_one] at e1
      simp only [base_nu, dif_pos hm, dif_pos hy]
      rw [← e1]
      congr 2
      rw [key, hρ1]
    · have hm : q⁻¹ * ρ ⟨σ, hσ0⟩ y ∉ V := by
        intro hm
        rw [key] at hm
        have h2 : ρ ⟨σ, hσ0⟩ (q⁻¹ * y) ∈ V := by
          have := V.mul_mem (V.inv_mem (c ⟨σ, hσ1⟩).2) hm
          simpa using this
        apply hy
        have e := hρ1 (⟨σ, hσ1⟩⁻¹) ⟨_, h2⟩
        have e2 : ρ ⟨(⟨σ, hσ1⟩⁻¹ : H1), h10 (⟨σ, hσ1⟩⁻¹ : H1).2⟩ (ρ ⟨σ, hσ0⟩ (q⁻¹ * y)) = q⁻¹ * y := by
          rw [← MulAut.mul_apply, ← map_mul]
          have : (⟨((⟨σ, hσ1⟩⁻¹ : H1) : padicInertiaSubgroup p), h10 (⟨σ, hσ1⟩⁻¹ : H1).2⟩ : H0) * ⟨σ, hσ0⟩ = 1 := by
            apply Subtype.ext; simp
          rw [this, map_one]; rfl
        rw [← e2, ← e]
        exact (ρ1 _ _).2
      simp only [base_nu, dif_neg hm, dif_neg hy, mul_zero, Finset.sum_const_zero]
  have hrow : ∀ e ∈ integerLeftEigenvectors p ΘH, co p e (base_nu p V q μ) ∈ IntegerEigenvectorSpan T Set.univ := by
    rintro e ⟨k, hk⟩
    refine Submodule.subset_span ⟨Set.mem_univ _, k, ?_⟩
    rw [hT (W0 R 2) H _ B ΘH hDat hΘH e, hk, base_co_smul]
  have hd := base_rows p ΘH hs d
  induction hd using Submodule.span_induction with
  | mem e he => exact hrow e he
  | zero => rw [base_co_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [base_co_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [base_co_smul]; exact Submodule.smul_mem _ _ hx

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.CosetEigenvectors
