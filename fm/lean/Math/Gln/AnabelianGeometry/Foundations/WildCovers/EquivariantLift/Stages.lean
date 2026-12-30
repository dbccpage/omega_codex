import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.WildPlaceGaloisData
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.DeckTransformation

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

def EquivariantLiftByAveraging : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Type) [Group Γ]
    (ρ : Γ →* Matrix ι ι ℤ_[p]) (P : Subgroup Γ) (T : Submodule ℤ_[p] (ι → ℤ_[p])),
    (ρ '' (P : Set Γ)).Finite → Nat.Coprime (Nat.card (ρ '' (P : Set Γ))) p →
    (∀ σ ∈ P, ∀ v ∈ T, ρ σ *ᵥ v ∈ T) →
    ∀ φ : Matrix ι ι ℤ_[p] →+ (ι → ZMod p),
      (∀ X, φ X ∈ Set.range fun v : T => fun i => PadicInt.toZMod ((v : ι → ℤ_[p]) i)) →
      (∀ σ ∈ P, ∀ X, φ (ρ σ * X * ρ σ⁻¹) = (ρ σ).map PadicInt.toZMod *ᵥ φ X) →
      ∃ Φ : Matrix ι ι ℤ_[p] →ₗ[ℤ_[p]] (ι → ℤ_[p]), (∀ X, Φ X ∈ T) ∧
        (∀ σ ∈ P, ∀ X, Φ (ρ σ * X * ρ σ⁻¹) = ρ σ *ᵥ Φ X) ∧
        ∀ X, (fun i => PadicInt.toZMod (Φ X i)) = φ X

def EquivariantMatrixMapPrimitivePart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
    (P : Subgroup (AbsGaloisGroup k)) (d : ℕ) (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
    WildOut p g k ρ χ q m m0 Dt ζ P d κ w →
    ∀ Ψ : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p) →ₗ[PadicAlgCl p]
        (Fin g × Bool → PadicAlgCl p),
      (∀ X, Ψ X ∈ PrimitiveSubmodule q m d w) →
      (∀ σ ∈ P, ∀ X, Ψ (PadicAlgClMatrix (ρ σ) * X * PadicAlgClMatrix (ρ σ⁻¹)) = PadicAlgClMatrix (ρ σ) *ᵥ Ψ X) →
      ∀ X, X * PadicAlgClMatrix Dt = PadicAlgClMatrix Dt * X → Ψ X = 0

def EquivariantMatrixMapBaseChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
    (P : Subgroup (AbsGaloisGroup k)) (d : ℕ) (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
    WildOut p g k ρ χ q m m0 Dt ζ P d κ w →
    ∀ Φ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p] →ₗ[ℤ_[p]] (Fin g × Bool → ℤ_[p]),
      (∀ X, MemPrimitivePart q m Dt (Φ X)) →
      (∀ σ ∈ P, ∀ X, Φ (ρ σ * X * ρ σ⁻¹) = ρ σ *ᵥ Φ X) →
      ∃ Ψ : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p) →ₗ[PadicAlgCl p]
          (Fin g × Bool → PadicAlgCl p),
        (∀ X, Ψ X ∈ PrimitiveSubmodule q m d w) ∧
        (∀ σ ∈ P, ∀ X, Ψ (PadicAlgClMatrix (ρ σ) * X * PadicAlgClMatrix (ρ σ⁻¹)) = PadicAlgClMatrix (ρ σ) *ᵥ Ψ X) ∧
        ∀ X, Ψ (PadicAlgClMatrix X) = L9_ext (Φ X)

noncomputable def PrimitiveTateSubmodule {p : ℕ} [Fact p.Prime] {g : ℕ} (q m : ℕ)
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) : Submodule ℤ_[p] (Fin g × Bool → ℤ_[p]) :=
  LinearMap.ker (∑ i ∈ Finset.range q, Matrix.toLin' (Dt ^ (i * q ^ (m - 1))))

theorem mem_primitiveTateSubmodule_iff {p : ℕ} [Fact p.Prime] {g : ℕ} {q m : ℕ}
    {Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {v : Fin g × Bool → ℤ_[p]} :
    v ∈ PrimitiveTateSubmodule q m Dt ↔ MemPrimitivePart q m Dt v := by
  unfold PrimitiveTateSubmodule MemPrimitivePart
  rw [LinearMap.mem_ker, LinearMap.sum_apply]
  simp only [Matrix.toLin'_apply]

theorem injective_padicIntToAlgCl {p : ℕ} [Fact p.Prime] : Function.Injective (L9_toΩ (p := p)) := by
  unfold L9_toΩ
  intro a b h
  exact PadicInt.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective h)

theorem commutantModP_of_wildData (hL : EquivariantLiftByAveraging) (hE : EquivariantMatrixMapBaseChange) (hO : EquivariantMatrixMapPrimitivePart)
    (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : PadicAlgCl p)
    (P : Subgroup (AbsGaloisGroup k)) (d : ℕ) (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p))
    (hW : WildOut p g k ρ χ q m m0 Dt ζ P d κ w) : NoMapToPrimitivePartModP ρ P Dt q m := by
  have hW' := hW
  obtain ⟨-, -, -, -, -, -, -, hDt2, -, -, -, -, -, -, -, -, -, -, -, hfin, hcop, -, -⟩ := hW'
  intro φ hφT hφeq X hX
  have hstab : ∀ σ ∈ P, ∀ v ∈ PrimitiveTateSubmodule q m Dt, ρ σ *ᵥ v ∈ PrimitiveTateSubmodule q m Dt := by
    intro σ _ v hv
    rw [mem_primitiveTateSubmodule_iff] at hv ⊢
    unfold MemPrimitivePart at hv ⊢
    have hc : ∀ n : ℕ, Dt ^ n * ρ σ = ρ σ * Dt ^ n := fun n =>
      ((Commute.pow_left (hDt2 σ) n))
    have : ∑ i ∈ Finset.range q, Dt ^ (i * q ^ (m - 1)) *ᵥ (ρ σ *ᵥ v) =
        ρ σ *ᵥ ∑ i ∈ Finset.range q, Dt ^ (i * q ^ (m - 1)) *ᵥ v := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc]
    rw [this, hv, Matrix.mulVec_zero]
  have hφT' : ∀ X, φ X ∈ Set.range fun v : PrimitiveTateSubmodule q m Dt =>
      fun i => PadicInt.toZMod ((v : Fin g × Bool → ℤ_[p]) i) := by
    intro X
    obtain ⟨⟨v, hv⟩, hv'⟩ := hφT X
    exact ⟨⟨v, mem_primitiveTateSubmodule_iff.mpr hv⟩, hv'⟩
  obtain ⟨Φ, hΦT, hΦe, hΦr⟩ := hL p (Fin g × Bool) (AbsGaloisGroup k) ρ P (PrimitiveTateSubmodule q m Dt) hfin hcop
    hstab φ hφT' hφeq
  obtain ⟨Ψ, hΨV, hΨe, hΨx⟩ := hE p g k ρ χ q m m0 Dt ζ P d κ w hW Φ
    (fun X => mem_primitiveTateSubmodule_iff.mp (hΦT X)) hΦe
  have hcomm : PadicAlgClMatrix X * PadicAlgClMatrix Dt = PadicAlgClMatrix Dt * PadicAlgClMatrix X := by
    unfold PadicAlgClMatrix
    rw [← Matrix.map_mul, ← Matrix.map_mul, hX]
  have h0 := hO p g k ρ χ q m m0 Dt ζ P d κ w hW Ψ hΨV hΨe (PadicAlgClMatrix X) hcomm
  rw [hΨx] at h0
  have hz : Φ X = 0 := by
    funext i
    have := congrFun h0 i
    unfold L9_ext at this
    exact injective_padicIntToAlgCl (by simpa using this)
  rw [← hΦr X, hz]
  funext i
  simp

end Y
end PadicSections
