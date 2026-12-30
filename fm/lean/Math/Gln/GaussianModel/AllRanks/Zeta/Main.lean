import Gln.GaussianModel.AllRanks.Zeta.Defs
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.Main
import Gln.GaussianModel.AllRanks.Zeta.CommonZeros

set_option backward.isDefEq.respectTransparency false

namespace Grand.Jacquet

open Grand.Cusp
open Grand.Edge (power)

theorem ZeroWithTestFunctions.nonempty_zero {n : ℕ} [HasField n] (t : ZeroWithTestFunctions n) (two : 2 ≤ frank n) : Nonempty (Zeta.Zero n) := by
  obtain ⟨N, ne, dvd, l, l'⟩ := t.exists_level
  obtain ⟨R, e⟩ := t.root.exists_root two t.lower t.upper
  obtain ⟨R', e'⟩ := t.root'.exists_root two t.lower t.upper
  refine ⟨t.s, t.lower, t.upper, t.o, N, ne, t.ℓ, t.admissible.prime, t.admissible.ne, dvd, ⟨R, _, l, t.admissible⟩, ⟨R', _, l', t.admissible'⟩,
    ⟨_, restrictScalarsGL_mem n 1, ?_⟩, fun g m => ?_⟩ <;> dsimp only
  · rw [e]; simpa using t.lead_ne
  obtain ⟨g, rfl⟩ := exists_restrictScalarsGL_eq m
  rw [← restrictScalarsGL_dual (coe_dual g), e, e', ← map_inv, t.lead_dual, map_mul, ← mul_assoc, absDet_restrictScalarsGL, ← detNorm_apply, Real.rpow_def_of_pos (detNorm_pos g)]
  congr 1
  simp only [power, ← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; simp [log_detNorm, Complex.re_eq_add_conj]; ring

end Grand.Jacquet
