import Gln.GaussianModel.Arakelov.HermitianLineBundles.Main
import Gln.GaussianModel.Arakelov.MatrixModules.KoszulExactness

noncomputable section
namespace Arakelov.Locus
open Filter Finset Real
variable {σ ι A : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A] (Y : Locus σ ι A) (τ : Maass.Scale) {r : ℕ}

instance (D) : SumClosed (Y.Small (τ := τ) D) := ⟨.congr, .neg, fun p h => .long_sum p (by simpa using! h)⟩

abbrev small : Forms τ A (MetrisedLineBundle σ ι) := { deg := Y.Small, one := .one, mul := .mul }

variable (A) in
def varpi (b : ℝ) (i : τ) : A := algebraMap ℂ A (exp (-b * τ.N i))

variable {Y τ}

theorem small_varpi (b) : Y.Small (.const (-b)) (varpi A τ b) := .of_sec (.of_forall fun _ => (Sec.number (Complex.norm_of_nonneg (exp_nonneg _)).le).cast)

theorem varpi_add (a b) : varpi A τ (a + b) = varpi A τ a * varpi A τ b := funext (by simp [varpi, add_mul, Complex.exp_add, mul_comm])

theorem varpi_nsmul (n : ℕ) (b) : varpi A τ (n * b) = varpi A τ b ^ n := funext (by simp [varpi, ← map_pow, ← Complex.exp_nat_mul, mul_assoc])

variable {x : Fin (r + 1) → τ → A} (h : Y.IsAxes x)

abbrev IsAxes.axes : (Y.small τ).Axes r := ⟨Y.cone, .unit, Positive.unit, x, h.small⟩

theorem IsAxes.isRegular : h.axes.graded.IsRegular := h.axes.isRegular fun D pos V _ c small z => by
  obtain ⟨g, a, b⟩ := exists_small (Y := Y) (fun i (p : V i × Finset (Fin (r + 1))) => D + #p.2 • .unit) (P := fun i g => ∀ v, RamanujanBound.Koszul.d (x · i) (g ⟨v, ·⟩) = c i v) fun ε p => by
    filter_upwards [z, h.exact pos _ (half_pos p), eventually_all.2 fun U => Small.uniform (s := fun i => .range (c i · U)) (small U) (half_pos p)] with i z h sec
    choose b sec d using fun v => h ((exp (-(τ.N i * (ε / 2))) : ℂ) • c i v) (fun U => ((sec U _ ⟨v, rfl⟩).smul (Complex.norm_of_nonneg (exp_nonneg _)).le).cast) (by simp [z])
    exact ⟨fun p => ((exp (τ.N i * (ε / 2)) : ℂ) • b p.1) p.2, fun _ => ((sec ..).smul (Complex.norm_of_nonneg (exp_nonneg _)).le).cast,
      fun v => (LinearMap.map_smul_of_tower _ _ (b v)).trans (by simp [d, Complex.exp_neg])⟩
  exact ⟨fun i v U => g i (v, U), fun U f k ε p => (k.and (a ε p)).mono fun i ⟨⟨v, e⟩, h⟩ => e ▸ h (v, U), b⟩

end Arakelov.Locus
