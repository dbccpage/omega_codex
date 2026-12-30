import Gln.GaussianModel.Ramanujan.Automorphic.Generic.Main
import Gln.GaussianModel.Ramanujan.Automorphic.HeckeLatticeSums

set_option backward.isDefEq.respectTransparency false
namespace UnramifiedPlaces
open NumberField GaussianFoundations.Ideles RamanujanBound RamanujanBound.Statement RamanujanBound.Cusp

variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {f : GA n E → ℂ} {α : Fin n → ℂ}

theorem absNorm_mul_ne (c : IsCuspForm f) (s : HasSatake v f α) (i j : Fin n) : (v.asIdeal.absNorm : ℂ) * α j ≠ α i := by
  intro e
  have g := isGeneric c s.1 (isEigen_latFun c s)
  rw [residues_eq] at g
  have zi := satake_ne_zero c s i
  have zj := satake_ne_zero c s j
  have inv : (α j)⁻¹ = (v.asIdeal.absNorm : ℂ) * (α i)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ zi, inv_mul_eq_iff_eq_mul₀ zj, ← e, mul_comm]
  exact g j i inv

end UnramifiedPlaces
