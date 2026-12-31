import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.CoordinatesUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.InfinitelyDivisibleTrivial

namespace AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity WithZero
noncomputable section

variable {k : Type} [Field k] [NumberField k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {ε : ℕ+ → Kb k} {m : ℕ}
  {x : Fin (m + 3) → E} {K : Type} [Field K] [Algebra k K] {y : Fin (m + 2) → K}
  {d : Fin (m + 2) → Fin (m + 2) → Hat k} {v : HeightOneSpectrum (𝓞 k)}
  {w : Valuation K (WithZero (Multiplicative ℤ))}

theorem pt_tor {t : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : 0 < n) (h : t ^ n = 1) : t = 1 := by
  have h0 : t ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at h; exact zero_ne_one h
  refine withZero_eq_one_of_log_eq_zero h0 ?_
  have : n • log t = 0 := by rw [← log_pow, h, log_one]
  rw [nsmul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hn.ne')

theorem pt_ratio (hL : EigenbasisWeightCount) (he : Eps ε) (hM : Mark pr x) (hy : Function.Injective y) (hd : Dcl pr ε x d)
    (j : Fin (m + 2)) (hj : 0 < j) (u : kˣ) (hu : IsImageOfUnit (d 0 j) u) (M : ℕ+) (hl : Line pr ε x K y M 1) :
    ∃ V : K, uu y 0 j = algebraMap k K (u : k) * V ^ (M : ℕ) := by
  rw [← Nat.cast_one] at hl
  obtain ⟨Z, hZ, e⟩ := re_zero hL he hM hy hd M 1 hl j hj
  obtain ⟨z, hz⟩ := hu M
  rw [hz, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, pow_one] at e
  refine ⟨algebraMap k K (z : k) * Z⁻¹, ?_⟩
  rw [mul_pow, ← mul_assoc, e, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hZ)]

theorem pt_cong (hL : EigenbasisWeightCount) (he : Eps ε) (hM : Mark pr x) (hd : Dcl pr ε x d) (hG : Good pr ε x v K w y)
    (j : Fin (m + 2)) (hj : 0 < j) (u : kˣ) (hu : IsImageOfUnit (d 0 j) u) (hv : v.valuation k (u : k) = 1) :
    w (uu y 0 j - algebraMap k K (u : k)) < 1 := by
  obtain ⟨hI, hy, hlev, hun⟩ := hG
  have hW : w (uu y 0 j) = 1 := by
    refine valuation_coordinate_eq_one hL he hM hy hd hI hun 0 j hj fun M => ?_
    obtain ⟨z, hz⟩ := hu M
    have hz0 : v.valuation k (z : k) ≠ 0 := (Valuation.ne_zero_iff _).2 z.ne_zero
    rw [hz, Units.val_mul, Units.val_pow_eq_pow_val, Valuation.map_mul, hv, one_mul, Valuation.map_pow,
      log_pow, nsmul_eq_mul]
    exact dvd_mul_right _ _
  have hq := two_le_absNorm_asIdeal₂ v
  obtain ⟨V, hV⟩ := pt_ratio hL he hM hy hd j hj u hu ⟨Ideal.absNorm v.asIdeal - 1, by omega⟩
    (hlev _ (by simp only [PNat.mk_coe]; omega))
  have hwu : w (algebraMap k K (u : k)) = 1 := by rw [hI.1, hv]
  have hwV : w V = 1 := by
    refine pt_tor (n := Ideal.absNorm v.asIdeal - 1) (by omega) ?_
    have := hW
    rw [hV, Valuation.map_mul, Valuation.map_pow, hwu, one_mul] at this
    exact this
  have hf := fermat_valuation_pow_sub_one_lt_one hI hwV (M := Ideal.absNorm v.asIdeal - 1) (by omega)
  have e : uu y 0 j - algebraMap k K (u : k) = algebraMap k K (u : k) * (V ^ (Ideal.absNorm v.asIdeal - 1) - 1) := by
    rw [hV]; simp only [PNat.mk_coe]; ring
  rw [e, Valuation.map_mul, hwu, one_mul]; exact hf

theorem pt_eq (hL : EigenbasisWeightCount) (he : Eps ε) (hM : Mark pr x) (hd : Dcl pr ε x d) (hI : Imm v K w)
    (hy : Function.Injective y) (hl : ∀ M : ℕ+, Line pr ε x K y M 1)
    (j : Fin (m + 2)) (hj : 0 < j) (u : kˣ) (hu : IsImageOfUnit (d 0 j) u) : uu y 0 j = algebraMap k K (u : k) := by
  have hu0 : algebraMap k K (u : k) ≠ 0 := (map_ne_zero _).2 u.ne_zero
  have h1 : uu y 0 j * (algebraMap k K (u : k))⁻¹ = 1 := by
    refine eq_one_of_forall_exists_pow hI (mul_ne_zero (uu_ne_zero_of_injective hy hj) (inv_ne_zero hu0)) fun M => ?_
    obtain ⟨V, hV⟩ := pt_ratio hL he hM hy hd j hj u hu M (hl M)
    exact ⟨V, by rw [hV, mul_comm, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]⟩
  rwa [mul_inv_eq_one₀ hu0] at h1

end
end AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
