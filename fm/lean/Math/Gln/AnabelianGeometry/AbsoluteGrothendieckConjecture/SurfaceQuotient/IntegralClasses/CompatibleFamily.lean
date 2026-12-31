import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.Defs

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ]

theorem lm_fam_inv {R : Subgroup Φ} {V : ℕ → Subgroup Φ} {la : ℕ → Φ → Φ → ℤ_[p]}
    (hLa : isCompatibleEquivariantFamily p R V la) (i : ℕ) : Inv R (V i) (fun r : Φ => la i r 1) := by
  obtain ⟨hri, -, hco, hadd, heq⟩ := hLa
  refine ⟨⟨hco i 1, fun r hr r' hr' => hadd i r hr r' hr' 1⟩, fun u hu r hr => ?_⟩
  show la i (u * r * u⁻¹) 1 = la i r 1
  rw [heq i u r hr 1, mul_one, ← one_mul u⁻¹]
  exact hri i r 1 u⁻¹ ((V i).inv_mem hu)

theorem lm_fam {R : Subgroup Φ} {V : ℕ → Subgroup Φ} {la : ℕ → Φ → Φ → ℤ_[p]}
    (hLa : isCompatibleEquivariantFamily p R V la) : Fam R V (fun (i : ℕ) (r : Φ) => la i r 1) := by
  refine ⟨fun i => lm_fam_inv p hLa i, fun i r hr => ?_⟩
  obtain ⟨-, hcp, -, -, heq⟩ := hLa
  show la i r 1 = cor (V i) (V (i + 1)) (fun r : Φ => la (i + 1) r 1) r
  rw [hcp i r hr 1]
  unfold cor
  refine finsum_congr fun t => ?_
  have h := heq (i + 1) ((t.out : Φ))⁻¹ r hr 1
  rw [inv_inv, mul_one] at h
  rw [one_mul]
  exact h.symm

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
