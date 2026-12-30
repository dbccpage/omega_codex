import Gln.AutomorphicForms.GeneralLinear.TwistsAndSmoothing.BoxMeans

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockUnipotentElements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.TwistsAndSmoothing

section mat
variable {A : Type} [CommRing A] {n i : ℕ}

theorem blk_add (x y : Blk n i → A) : blk (x + y) = blk x + blk y := by
  ext a b; simp only [blk, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

theorem uni_add (x y : Blk n i → A) : uni (x + y) = uni x * uni y := by
  apply Units.ext
  show (1 + blk (x + y) : Matrix (Fin n) (Fin n) A) = (1 + blk x) * (1 + blk y)
  rw [blk_add]; simp only [add_mul, mul_add, one_mul, mul_one, blk_mul, add_zero]; abel
end mat

variable {k : Type} [Field k] [NumberField k]

theorem uni_rat {n i : ℕ} (ξ : Blk n i → k) :
    uni (fun p => algebraMap k (Ad k) (ξ p)) = rat (uni ξ) := by
  apply Units.ext; ext a b
  simp [rat, uni, blk]
  split_ifs <;> simp [Matrix.one_apply]

theorem cont_uni {n i : ℕ} : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩

end GeneralLinearForms.Proofs₂.BlockUnipotentElements
