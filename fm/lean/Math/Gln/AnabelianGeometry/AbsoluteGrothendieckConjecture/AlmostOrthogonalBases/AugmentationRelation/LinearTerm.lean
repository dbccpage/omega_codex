import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormLemmas

namespace AbsoluteGrothendieck.UniformSenBounds.Core.ClassEvaluation

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def toPadicIntOrZero (x : ℚ_[p]) : ℤ_[p] := if h : ‖x‖ ≤ 1 then (⟨x, h⟩ : ℤ_[p]) else 0

theorem toPadicIntOrZero_coe {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : ((toPadicIntOrZero x : ℤ_[p]) : ℚ_[p]) = x := by
  unfold toPadicIntOrZero
  simp [hx]

theorem toPadicIntOrZero_add {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    toPadicIntOrZero (x + y) = toPadicIntOrZero x + toPadicIntOrZero y := by
  have hxy : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  apply Subtype.ext
  show ((toPadicIntOrZero (x + y) : ℤ_[p]) : ℚ_[p]) = ((toPadicIntOrZero x + toPadicIntOrZero y : ℤ_[p]) : ℚ_[p])
  rw [PadicInt.coe_add, toPadicIntOrZero_coe hxy, toPadicIntOrZero_coe hx, toPadicIntOrZero_coe hy]

theorem toPadicIntOrZero_int (z : ℤ_[p]) : toPadicIntOrZero (z : ℚ_[p]) = z :=
  Subtype.ext (toPadicIntOrZero_coe z.2)

variable (S : W4Base p Cp G)

theorem iota_small (x : ℤ_[p]) (k : ℕ) (hx : ‖x‖ ≤ ((p : ℝ) ^ k)⁻¹) :
    ‖S.ι x‖ ≤ ((p : ℝ) ^ k)⁻¹ := by
  have hx' : ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by rw [zpow_neg, zpow_natCast]; exact hx
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hx'
  obtain ⟨z, rfl⟩ := hx'
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, S.norm_p, inv_pow]
  exact mul_le_of_le_one_right (by positivity) (tateToGaussCompletion_le S z)

def scaledCoord (n : ℕ) (j : Fin S.h) (b : padicRationalSpace p S.h) : Cp :=
  S.ι (toPadicIntOrZero ((p : ℚ_[p]) ^ n * b j))

theorem norm_pow_mul_lattice_coord_le {m : ℕ} (n : ℕ) {b : padicRationalSpace p S.h} (hb : b ∈ S.lat m) (j : Fin S.h) :
    ‖(p : ℚ_[p]) ^ n * b j‖ ≤ (p : ℝ) ^ m * ((p : ℝ) ^ n)⁻¹ := by
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb j) (by positivity)

theorem norm_pow_mul_lattice_coord_le_one {n : ℕ} {b : padicRationalSpace p S.h} (hb : b ∈ S.lat n) (j : Fin S.h) :
    ‖(p : ℚ_[p]) ^ n * b j‖ ≤ 1 := by
  have h := norm_pow_mul_lattice_coord_le S n hb j
  have hp : (0 : ℝ) < (p : ℝ) ^ n := by
    have := (Fact.out : p.Prime).pos
    positivity
  rwa [mul_inv_cancel₀ hp.ne'] at h

theorem scaledCoord_add {n : ℕ} (j : Fin S.h) {b b' : padicRationalSpace p S.h} (hb : b ∈ S.lat n)
    (hb' : b' ∈ S.lat n) : scaledCoord S n j (b + b') = scaledCoord S n j b + scaledCoord S n j b' := by
  unfold scaledCoord
  rw [Pi.add_apply, mul_add, toPadicIntOrZero_add (norm_pow_mul_lattice_coord_le_one S hb j)
    (norm_pow_mul_lattice_coord_le_one S hb' j), map_add]

theorem scaledCoord_small {n m : ℕ} (hmn : m ≤ n) (j : Fin S.h) {t : padicRationalSpace p S.h}
    (ht : t ∈ S.lat m) : ‖scaledCoord S n j t‖ ≤ ((p : ℝ) ^ (n - m))⁻¹ := by
  have hle : ‖(p : ℚ_[p]) ^ n * t j‖ ≤ 1 :=
    norm_pow_mul_lattice_coord_le_one S (S.lat_mono hmn ht) j
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have heq : (p : ℝ) ^ m * ((p : ℝ) ^ n)⁻¹ = ((p : ℝ) ^ (n - m))⁻¹ := by
    rw [← Nat.sub_add_cancel hmn, pow_add, Nat.add_sub_cancel]
    field_simp
  unfold scaledCoord
  refine iota_small S _ _ ?_
  rw [PadicInt.norm_def, toPadicIntOrZero_coe hle, ← heq]
  exact norm_pow_mul_lattice_coord_le S n ht j

theorem scaledCoord_int (n : ℕ) (j : Fin S.h) {b : padicRationalSpace p S.h} (hb : b ∈ S.lat n)
    (g : Fin S.h → ℤ_[p]) :
    scaledCoord S n j (b + ((p : ℚ_[p]) ^ n)⁻¹ • fun i => (g i : ℚ_[p])) =
      scaledCoord S n j b + S.ι (g j) := by
  have hp : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  unfold scaledCoord
  have h1 : (p : ℚ_[p]) ^ n * (b + ((p : ℚ_[p]) ^ n)⁻¹ • fun i => (g i : ℚ_[p])) j =
      (p : ℚ_[p]) ^ n * b j + (g j : ℚ_[p]) := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hp,
      one_mul]
  rw [h1, toPadicIntOrZero_add (norm_pow_mul_lattice_coord_le_one S hb j) (g j).2, map_add, toPadicIntOrZero_int]

end

end AbsoluteGrothendieck.UniformSenBounds.Core.ClassEvaluation
