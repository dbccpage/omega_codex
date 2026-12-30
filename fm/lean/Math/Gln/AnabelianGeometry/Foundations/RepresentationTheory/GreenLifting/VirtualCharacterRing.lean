import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.KroneckerProductTrace

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix

private noncomputable def sumRep {G : Type} [Group G] {a c : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ) (σ : G →* Matrix.GeneralLinearGroup (Fin c) ℂ) :
    G →* Matrix.GeneralLinearGroup (Fin (a + c)) ℂ :=
  BlockKroneckerTrace.toGL (BlockKroneckerTrace.re finSumFinEquiv (BlockKroneckerTrace.blk ρ σ))

private theorem trace_sumRep {G : Type} [Group G] {a c : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ) (σ : G →* Matrix.GeneralLinearGroup (Fin c) ℂ) (g : G) :
    ((sumRep ρ σ g).1 : Matrix (Fin (a + c)) (Fin (a + c)) ℂ).trace
      = ((ρ g).1 : Matrix (Fin a) (Fin a) ℂ).trace + ((σ g).1 : Matrix (Fin c) (Fin c) ℂ).trace := by
  rw [sumRep, BlockKroneckerTrace.toGL_val, BlockKroneckerTrace.trace_re, BlockKroneckerTrace.trace_blk]

private noncomputable def prodRep {G : Type} [Group G] {a c : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ) (σ : G →* Matrix.GeneralLinearGroup (Fin c) ℂ) :
    G →* Matrix.GeneralLinearGroup (Fin (a * c)) ℂ :=
  BlockKroneckerTrace.toGL (BlockKroneckerTrace.re finProdFinEquiv (BlockKroneckerTrace.kr ρ σ))

private theorem trace_prodRep {G : Type} [Group G] {a c : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin a) ℂ) (σ : G →* Matrix.GeneralLinearGroup (Fin c) ℂ) (g : G) :
    ((prodRep ρ σ g).1 : Matrix (Fin (a * c)) (Fin (a * c)) ℂ).trace
      = ((ρ g).1 : Matrix (Fin a) (Fin a) ℂ).trace * ((σ g).1 : Matrix (Fin c) (Fin c) ℂ).trace := by
  rw [prodRep, BlockKroneckerTrace.toGL_val, BlockKroneckerTrace.trace_re, BlockKroneckerTrace.trace_kronecker_rep]

theorem virtualCharactersFormRing_holds : VirtualCharactersFormRing := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨1, 0, 1, 1, fun g => ?_⟩
    simp [Matrix.trace_fin_one]
  · rintro φ ψ ⟨a, b, ρ₁, ρ₂, hφ⟩ ⟨c, d, σ₁, σ₂, hψ⟩
    refine ⟨⟨a + c, b + d, sumRep ρ₁ σ₁, sumRep ρ₂ σ₂, fun g => ?_⟩,
      ⟨a * c + b * d, a * d + b * c, sumRep (prodRep ρ₁ σ₁) (prodRep ρ₂ σ₂),
        sumRep (prodRep ρ₁ σ₂) (prodRep ρ₂ σ₁), fun g => ?_⟩⟩
    · rw [Pi.add_apply, hφ, hψ, trace_sumRep, trace_sumRep]; ring
    · rw [Pi.mul_apply, hφ, hψ, trace_sumRep, trace_sumRep, trace_prodRep, trace_prodRep,
        trace_prodRep, trace_prodRep]; ring
  · rintro φ ⟨a, b, ρ₁, ρ₂, hφ⟩
    exact ⟨b, a, ρ₂, ρ₁, fun g => by rw [Pi.neg_apply, hφ]; ring⟩

end GreenBrauerCharacters
end G
end PadicSections
