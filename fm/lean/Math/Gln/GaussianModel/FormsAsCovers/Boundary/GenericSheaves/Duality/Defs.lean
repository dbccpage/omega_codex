import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Defs

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

def form {E : Type} [Field E] [NumberField E] {k : ℕ} (φ : RamanujanBound.Cusp.GA k E → ℂ) (g : RamanujanBound.Cusp.GA k E) : ℂ := φ (Grand.Cusp.dual g)

def profile (ψ : ℝ → ℝ) (s : ℝ) : ℝ := s.exp * ψ (-s)

def factor {V : Type} [SMul ℝ V] (k : ℕ) (χ : ℝ → V) (s : ℝ) : V := (-s.exp) ^ (k - 1) • χ (-s)

end FormsAsCovers.Boundary.Long.Mirror
