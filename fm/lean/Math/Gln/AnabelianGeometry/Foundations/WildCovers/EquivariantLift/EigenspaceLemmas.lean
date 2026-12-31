import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.WildPlaceGaloisData

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

theorem wild_eigenmatrix_of_other_character {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (q m : ℕ)
    (P : Subgroup (AbsGaloisGroup k)) (d : ℕ) (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) (hq0 : q ≠ 0)
    (hl2 : ∀ j : ZMod (q ^ m), IsUnit j → ∀ (i : Fin d) (σ : P),
      PadicAlgClMatrix (ρ σ) *ᵥ w j i = ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ j.val • w j i)
    (hli : LinearIndependent (PadicAlgCl p)
      (fun x : {j : ZMod (q ^ m) // IsUnit j} × Fin d => w x.1.1 x.2))
    (Ψ : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p) →ₗ[PadicAlgCl p]
        (Fin g × Bool → PadicAlgCl p))
    (hΨV : ∀ X, Ψ X ∈ PrimitiveSubmodule q m d w)
    (hΨe : ∀ σ ∈ P, ∀ X, Ψ (PadicAlgClMatrix (ρ σ) * X * PadicAlgClMatrix (ρ σ⁻¹)) = PadicAlgClMatrix (ρ σ) *ᵥ Ψ X)
    (θ : P → PadicAlgCl p) (E : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p))
    (hE : ∀ σ : P, PadicAlgClMatrix (ρ σ) * E * PadicAlgClMatrix (ρ (σ : AbsGaloisGroup k)⁻¹) = θ σ • E)
    (hθ : ∀ j : ZMod (q ^ m), IsUnit j → ∀ i : Fin d,
      ∃ σ : P, ((κ i σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ j.val ≠ θ σ) : Ψ E = 0 := by
  classical
  haveI : NeZero (q ^ m) := ⟨pow_ne_zero _ hq0⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (PadicAlgCl p)).mp (hΨV E)
  have key : ∀ (σ : P) (x : {j : ZMod (q ^ m) // IsUnit j} × Fin d),
      c x * ((κ x.2 σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ x.1.1.val - θ σ * c x = 0 := by
    intro σ
    have h1 := hΨe σ σ.2 E
    rw [hE σ, map_smul, ← hc, Matrix.mulVec_sum, Finset.smul_sum] at h1
    have h3 : ∀ x : {j : ZMod (q ^ m) // IsUnit j} × Fin d,
        PadicAlgClMatrix (ρ σ) *ᵥ (c x • w x.1.1 x.2) =
          c x • (((κ x.2 σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ x.1.1.val • w x.1.1 x.2) := by
      intro x
      rw [Matrix.mulVec_smul, hl2 x.1.1 x.1.2 x.2 σ]
    have h2 : ∑ x : {j : ZMod (q ^ m) // IsUnit j} × Fin d,
        (c x * ((κ x.2 σ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ x.1.1.val - θ σ * c x) •
          w x.1.1 x.2 = 0 := by
      calc _ = ∑ x : {j : ZMod (q ^ m) // IsUnit j} × Fin d,
            PadicAlgClMatrix (ρ σ) *ᵥ (c x • w x.1.1 x.2) -
              ∑ x : {j : ZMod (q ^ m) // IsUnit j} × Fin d, θ σ • (c x • w x.1.1 x.2) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [h3, sub_smul, mul_smul, mul_smul, smul_comm (c x)]
        _ = 0 := by rw [← h1, sub_self]
    exact fun x => Fintype.linearIndependent_iff.mp hli _ h2 x
  have hc0 : ∀ x, c x = 0 := by
    intro x
    obtain ⟨σ, hσ⟩ := hθ x.1.1 x.1.2 x.2
    have h4 := key σ x
    rw [mul_comm (θ σ) (c x), ← mul_sub] at h4
    exact (mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr hσ)
  rw [← hc]
  simp [hc0]

end Y
end PadicSections
