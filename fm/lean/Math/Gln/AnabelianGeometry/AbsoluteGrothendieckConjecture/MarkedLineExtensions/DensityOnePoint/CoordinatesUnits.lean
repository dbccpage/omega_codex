import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.ClassesAsPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.ValuesAndResidues

namespace AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity WithZero
noncomputable section

variable {k : Type} [Field k] [NumberField k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {ε : ℕ+ → Kb k} {m : ℕ}
  {x : Fin (m + 3) → E} {K : Type} [Field K] [Algebra k K] {y : Fin (m + 2) → K}
  {d : Fin (m + 2) → Fin (m + 2) → Hat k} {v : HeightOneSpectrum (𝓞 k)}
  {w : Valuation K (WithZero (Multiplicative ℤ))}

theorem valuation_eq_one_of_sq_eq_one {s : K} (hs : s ^ 2 = 1) : w s = 1 := by
  have h0 : w s ≠ 0 := (Valuation.ne_zero_iff w).2 (by rintro rfl; simp at hs)
  refine withZero_eq_one_of_log_eq_zero h0 ?_
  have : (2 : ℕ) • log (w s) = 0 := by rw [← log_pow, ← map_pow, hs, map_one, log_one]
  rw [nsmul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (by norm_num)

theorem uu_ne_zero_of_injective (hy : Function.Injective y) {i j : Fin (m + 2)} (hij : i < j) : uu y i j ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 (hy.ne hij.ne')) (sub_ne_zero.2 (hy.ne (by simp)))

theorem valuation_coordinate_eq_one (hL : EigenbasisWeightCount) (he : Eps ε) (hM : Mark pr x) (hy : Function.Injective y) (hd : Dcl pr ε x d)
    (hI : Imm v K w) (hu : ∀ B : ℕ, ∃ (M : ℕ+) (h : ZMod M), B < M ∧ IsUnit h ∧ Line pr ε x K y M h)
    (i j : Fin (m + 2)) (hij : i < j)
    (hdiv : ∀ M : ℕ+, ((M : ℕ) : ℤ) ∣ log (v.valuation k ((d i j).1 M : k))) : w (uu y i j) = 1 := by
  have hW : w (uu y i j) ≠ 0 := (Valuation.ne_zero_iff w).2 (uu_ne_zero_of_injective hy hij)
  refine withZero_eq_one_of_log_eq_zero hW (eq_zero_of_forall_dvd_coprime_mul fun B => ?_)
  obtain ⟨M, hz, hBM, hun, hl⟩ := hu B
  rw [← ZMod.natCast_zmod_val hz] at hl hun
  obtain ⟨Z, hZ, s, hs, -, -, e⟩ := re_all hL he hM hy hd M hz.val hl i j hij
  refine ⟨M, hz.val, hBM, (ZMod.isUnit_iff_coprime _ _).1 hun, ?_⟩
  have h1 := hdiv M
  have hZ0 : w Z ≠ 0 := (Valuation.ne_zero_iff w).2 hZ
  rw [← hI.1, e, Valuation.map_mul, Valuation.map_mul, valuation_eq_one_of_sq_eq_one hs, one_mul, Valuation.map_pow, Valuation.map_pow,
    log_mul (pow_ne_zero _ hW) (pow_ne_zero _ hZ0), log_pow, log_pow, nsmul_eq_mul, nsmul_eq_mul] at h1
  exact (dvd_add_left (dvd_mul_right ((M : ℕ) : ℤ) _)).1 h1

end
end AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
