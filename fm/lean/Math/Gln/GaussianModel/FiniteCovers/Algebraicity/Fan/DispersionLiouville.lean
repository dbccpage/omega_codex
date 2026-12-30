import Gln.GaussianModel.Foundations.Motives.GaloisMarks.LipschitzAverages

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Fan
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Real
open Integers (placesOver)

structure Depths (d : Nat.Primes →₀ ℝ) : Prop where
  nonneg (p) : 0 ≤ d p
  pos : 0 < d.degree

variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) {d d' : Nat.Primes →₀ ℝ} {c c' : Nat.Primes → L.SubspaceFlag}
  {y : L.SubspaceFlag} {ρ δ e s : ℝ}

def blend (d : Nat.Primes →₀ ℝ) (c : Nat.Primes → L.SubspaceFlag) : L.SubspaceFlag := average D (d.degree⁻¹ • d) d.degree fun ω => c ω.1

namespace Depths
variable (h : Depths d)
include h

theorem smul (p : 0 < s) : Depths (s • d) := ⟨fun q => mul_nonneg p.le (h.nonneg q), by simpa using mul_pos p h.pos⟩

theorem degree_eq : (d.degree⁻¹ • d).degree = 1 := by simp [h.pos.ne']

theorem avg (c : Nat.Primes → L.SubspaceFlag) : Avg D (d.degree⁻¹ • d) d.degree fun ω => c ω.1 :=
  ⟨(h.smul (inv_pos.2 h.pos)).nonneg, h.pos, .of_prime c⟩

theorem integral_le {f : Integers.PrimePlace L → ℝ} (i : Integrable f (loads D (d.degree⁻¹ • d)))
    (l : ∀ p, d p ≠ 0 → ∫ v, f (p, v) ∂placesOver D p ≤ e) : ∫ ω, f ω ∂loads D (d.degree⁻¹ • d) ≤ e := by
  have n := (h.smul (inv_pos.2 h.pos)).nonneg
  rw [integral_loads n subset_rfl i]
  refine (Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left (l p (by simp_all)) (n p)).trans ?_
  rw [← Finset.sum_mul, ← Marks.degree_eq subset_rfl, h.degree_eq, one_mul]

theorem integral_prime_le {f : Nat.Primes → ℝ} (l : ∀ p, d p ≠ 0 → f p ≤ e) : ∫ ω, f ω.1 ∂loads D (d.degree⁻¹ • d) ≤ e :=
  h.integral_le D ((IsMarks.of_prime f).integrable id) (by simpa using l)

variable [Motives.Averages L]

theorem average_eq (p : 0 < s) (c : Nat.Primes → L.SubspaceFlag) : average D d s (fun ω => c ω.1) = d.degree • blend D (s • d) c := by
  have k := h.smul p
  have := average_congr (D := D) ⟨h.nonneg, p, .of_prime c⟩ (k.avg D c) fun q => .of_forall fun v => by
    rw [Finsupp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ k.pos.ne']; rfl
  have := congrArg (s⁻¹ • ·) this
  simp only [← blend.eq_1] at this
  rwa [Flag.smul_smul _ (inv_pos.2 p).le p.le, Flag.smul_smul _ (inv_pos.2 p).le k.pos.le, inv_mul_cancel₀ p.ne', Flag.one_smul,
    Marks.degree_smul, inv_mul_cancel_left₀ p.ne'] at this

theorem blend_aut (τ : Aut L) (c : Nat.Primes → L.SubspaceFlag) : blend D d (fun p => τ • c p) = τ • blend D d c := average_aut (h.avg D c) τ

theorem norm_le (n : ∀ p, ‖c p‖ = ρ) : ‖blend D d c‖ ≤ ρ :=
  (h.avg D c).norm_le.trans (h.integral_prime_le D (f := (‖c ·‖)) fun p _ => (n p).le)

theorem sq_norm_le (n : ∀ p, ‖c p‖ = ρ) : ‖blend D d c‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (Flag.norm_nonneg _) (h.norm_le D n) 2

theorem height_le (n : ∀ p, ‖c p‖ = ρ) : (blend D d c).height ≤ .ofReal (d.degree * ρ ^ 2 / 4) := by
  refine (h.avg D c).height_le.trans ?_
  have := h.pos
  gcongr
  exacts [integral_nonneg fun _ => Flag.norm_nonneg _, h.integral_prime_le D (f := (‖c ·‖)) fun p _ => (n p).le]

theorem d2_le (l : ∀ p, d p ≠ 0 → d2 (c p) (c' p) ≤ e) : d2 (blend D d c) (blend D d c') ≤ e :=
  ((h.avg D c).d2_le (.of_prime c')).trans (h.integral_prime_le D (f := fun p => d2 (c p) (c' p)) l)

theorem liouville (low : y.height ≤ .ofReal (d.degree / 2))
    (l : ∀ p, d p ≠ 0 → ∫ v, rampDist v (d p * D.ord p v) (c p) y ∂placesOver D p ≤ e) : d2 y (blend D d c) ≤ e + 1 := by
  have pos := h.pos
  have a := ((h.avg D c).d2_const_le h.degree_eq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top low)).trans <| sqrt_le_one.2 <|
    (div_le_one pos).2 (by linarith [ENNReal.toReal_le_of_le_ofReal (by positivity) low])
  have b := (d2_average_le (h.avg D c) (.const y)).trans <| h.integral_le D (e := e)
    ((IsMarks.of_prime c).integrable_rampDist (.const y) (by fun_prop)) fun p n => by simpa [markOrder, pos.ne'] using l p n
  exact (d2_comm ..).trans_le ((d2_triangle ..).trans (add_le_add b a))

theorem dispersion_le (k : y.In (Neutral ·)) (n : ∀ p, ‖c p‖ = ‖y‖) (near : ∀ p, d p ≠ 0 → d2 (c p) y ≤ δ) :
    ‖y‖ ^ 2 - ‖blend D d c‖ ^ 2 ≤ δ ^ 2 := by
  have a : _ ≤ pair (blend D d c) y := (h.avg D c).integral_pair_le k
  have b := h.integral_prime_le D (f := fun p => -pair (c p) y) (e := δ ^ 2 / 2 - ‖y‖ ^ 2) fun p m => by
    have := d2_sq (c p) y
    rw [n] at this
    linarith [pow_le_pow_left₀ (d2_nonneg ..) (near p m) 2]
  rw [integral_neg] at b
  linarith [d2_sq (blend D d c) y, sq_nonneg (d2 (blend D d c) y)]

theorem lower {r : ℝ} (h' : Depths d') (n : ∀ p, ‖c p‖ = ρ) (le : ∀ p, d' p ≤ d p) (hr : d.degree ≤ r * d'.degree) :
    d2 (blend D d c) (blend D d' c) ^ 2 + (ρ ^ 2 - ‖blend D d' c‖ ^ 2) ≤ r * (ρ ^ 2 - ‖blend D d c‖ ^ 2) := by
  have pos := h'.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 hr) (sub_nonneg.2 (h.sq_norm_le D n)))
  have sub (p) : 0 ≤ (d - d') p := sub_nonneg.2 (le p)
  obtain eq | lt := (Marks.degree_nonneg sub).eq_or_lt
  · obtain rfl : d = d' := sub_eq_zero.1 <| Finsupp.ext fun p => by_contra fun m =>
      m ((Finset.sum_eq_zero_iff_of_nonneg fun p _ => sub p).1 eq.symm p (Finsupp.mem_support_iff.2 m))
    simp [pos.ne']
  have a := Avg.d2_loads (D := D) (u := d - d') ⟨h.nonneg, one_pos, .of_prime c⟩ ⟨h'.nonneg, one_pos, .of_prime c⟩
    ((Flag.norm_nonneg _).trans (h.norm_le D n)) (fun ω => (n ω.1).le) fun p => (abs_of_nonneg (sub p)).le
  rw [map_sub] at lt a
  have r1 : 1 < d.degree / d'.degree := (one_lt_div pos).2 (by linarith)
  have e : d.degree = d'.degree * (d.degree / d'.degree) := by field_simp
  generalize d.degree / d'.degree = r at r1 e ⊢
  have r0 : 0 ≤ r := by linarith
  rw [h.average_eq D one_pos, h'.average_eq D one_pos, _root_.one_smul, _root_.one_smul, e, ← Flag.smul_smul _ pos.le r0, d2_smul _ _ pos.le] at a
  generalize blend D d c = y at a ⊢
  generalize blend D d' c = z at a ⊢
  have a : d2 (r • y) z ≤ (r - 1) * ρ := le_of_mul_le_mul_left (a.trans_eq (by simp; ring)) pos
  have a := pow_le_pow_left₀ (d2_nonneg ..) a 2
  rw [d2_sq, Flag.norm_smul _ r0, pair_smul_left _ _ r0] at a
  rw [d2_sq]
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 r1)
  linarith [d2_sq y z, sq_nonneg (d2 y z)]

end FiniteCoverTheory.DivisibilityMarkings.Fan.Depths
