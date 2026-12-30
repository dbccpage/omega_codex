import Gln.GaussianModel.AllRanks.Chain.Fixed

noncomputable section

namespace Grand

open NumberField 𝔸 Matrix

variable {n j : ℕ} [HasField n] {N : Window} (ρ : Fld n →ₐ[ℚ] Matrix (Fin j) (Fin j) ℚ) (w : InfinitePlace (Fld n))

structure BallForms.IsLinear (F : BallForms n j) (ρ : Fld n →ₐ[ℚ] Matrix (Fin j) (Fin j) ℚ) (w : InfinitePlace (Fld n)) : Prop where
  g_mul (a) : F.g * (ρ a).map (algebraMap ℚ ℝ) = multIn n ℝ a * F.g
  q_eq (a) : ((ρ a).map (algebraMap ℚ ℝ))ᵀ * F.q * (ρ a).map (algebraMap ℚ ℝ) = w a ^ 2 • F.q
  q'_eq (a) : multIn n ℝ a * F.q' * (multIn n ℝ a)ᵀ = w a ^ 2 • F.q'

structure BlurredBall.IsLinear (b : BlurredBall n j) (ρ : Fld n →ₐ[ℚ] Matrix (Fin j) (Fin j) ℚ) (w : InfinitePlace (Fld n)) : Prop
    extends forms : b.toBallForms.IsLinear ρ w where
  fin_eq (a t) : b.fin (ρ a *ᵥ t) = multIn n 𝔸f a *ᵥ b.fin t

structure FramedBall.IsLinear (f : FramedBall n N j) (ρ : Fld n →ₐ[ℚ] Matrix (Fin j) (Fin j) ℚ) (w : InfinitePlace (Fld n)) : Prop
    extends forms : f.toBallForms.IsLinear ρ w where
  integral {a} {A : Matrix (Fin n) (Fin n) ℤ} : A.map (Int.cast : ℤ → ℚ) = mult n a → ∃ R : Matrix (Fin j) (Fin j) ℤ, R.map (Int.cast : ℤ → ℚ) = ρ a ∧
    ∀ t : Fin j → ZMod N.size, ∀ x ∈ f.tors,
      A.map (Int.cast : ℤ → ZMod N.size) *ᵥ (f.cell *ᵥ t + x) - f.cell *ᵥ R.map (Int.cast : ℤ → ZMod N.size) *ᵥ t ∈ f.tors

def Chain.shift (c : Chain n) (M : ℕ) (a : (Fld n)ˣ) (t : ℝ) : ℝ := (multGL n a • c).time M (c.radius M t)

end Grand
