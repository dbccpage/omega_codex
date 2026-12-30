import Gln.GaussianModel.FiniteCovers.Probes.Basic
import Gln.GaussianModel.FiniteCovers.Square.GoodPrimes
import Gln.GaussianModel.FiniteCovers.Cells.Energy

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {w : ℕ} {β φ : Z → ℝ} {ξ η h ℓ : ℝ} {z : Z}

namespace Probes.Zeros

theorem of_le_strip (n : 0 ≤ β) (l : β ≤ strip h ξ ℓ) (e : β z ≠ 0) : Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ β z ≤ h := by
  by_cases m : z ∈ Z.pos ⁻¹' Ioo ξ (ξ + ℓ)
  · exact ⟨m, (l z).trans (indicator_of_mem m _).le⟩
  · exact (e (((l z).trans (indicator_of_notMem m _).le).antisymm (n z))).elim

theorem exists_good (P : Plane L Z) : ∃ p, p ∈ P.good := P.eventually_good.exists

theorem log_pos (p : Nat.Primes) : 0 < log p := Real.log_pos (mod_cast p.2.one_lt)

end Probes.Zeros

namespace Plane.IsTestProfile

variable (b : P.IsTestProfile β ξ η)
include b

theorem pos_mem (e : β z ≠ 0) : Z.pos z ∈ Ioo ξ (ξ + η) := (Probes.Zeros.of_le_strip b.profile.nonneg b.le e).1

theorem exists_ne_zero : ∃ z, β z ≠ 0 := by by_contra! h; simpa [mass, h] using b.pos

theorem η_pos : 0 < η := let ⟨_, e⟩ := b.exists_ne_zero; by linarith [(b.pos_mem e).1, (b.pos_mem e).2]

theorem apply_le (z) : β z ≤ η := by
  by_cases e : β z = 0
  exacts [e.trans_le b.η_pos.le, (Probes.Zeros.of_le_strip b.profile.nonneg b.le e).2]

theorem mass_le_sq : mass β ≤ η ^ 2 :=
  (mass_mono b.profile.profile (Local.isOpenProfile_constIndicatorProfile_Icc b.η_pos.le (isOpen_Ioo.preimage Z.continuous_pos)
    (preimage_mono Ioo_subset_Icc_self)).profile b.le).trans (by rw [Cells.mass_strip (by linarith [b.η_pos])]; linarith)

theorem mass_le : mass β ≤ η := by nlinarith [b.mass_le_sq, b.η_pos, b.η_le]

theorem mass_lt (n : 0 < w) : mass β < w := by linarith [b.mass_le, b.η_le, (Nat.one_le_cast (α := ℝ)).2 n]

theorem exp_mem (e : β z ≠ 0) : Z.exp z ∈ Icc (exp ξ) ((1 + 2 * η) * exp ξ) := by
  refine ⟨exp_le_exp.2 (b.pos_mem e).1.le, (exp_le_exp.2 (b.pos_mem e).2.le).trans ?_⟩
  have a := abs_of_pos b.η_pos
  have := le_of_abs_le (abs_exp_sub_one_le (x := η) (by linarith [b.η_le]))
  rw [exp_add, mul_comm]; gcongr; linarith

theorem comass_mem (i : Integrable φ) (n : 0 ≤ φ) (l : ∀ z, β z = 0 → φ z = 0) : comass φ ∈ Icc (exp ξ * mass φ) ((1 + 2 * η) * exp ξ * mass φ) := by
  have k (z) : exp ξ * φ z ≤ Z.exp z * φ z ∧ Z.exp z * φ z ≤ (1 + 2 * η) * exp ξ * φ z := by
    by_cases e : β z = 0
    · simp [l z e]
    · exact ⟨mul_le_mul_of_nonneg_right (b.exp_mem e).1 (n z), mul_le_mul_of_nonneg_right (b.exp_mem e).2 (n z)⟩
  have j : Integrable fun z => Z.exp z * φ z :=
    integrable_of_le_of_le (Z.continuous_exp.aestronglyMeasurable.mul i.1) (.of_forall fun z => (k z).1) (.of_forall fun z => (k z).2) (i.const_mul _) (i.const_mul _)
  simp only [mass, ← integral_const_mul]
  exact ⟨integral_mono (i.const_mul _) j fun z => (k z).1, integral_mono j (i.const_mul _) fun z => (k z).2⟩

theorem le_comass : exp ξ * mass β ≤ comass β := (b.comass_mem b.profile.profile.integrable b.profile.nonneg fun _ => id).1

theorem comass_le : comass β ≤ (1 + 2 * η) * exp ξ * mass β := (b.comass_mem b.profile.profile.integrable b.profile.nonneg fun _ => id).2

theorem comass_pos : 0 < comass β := (mul_pos (exp_pos ξ) b.pos).trans_le b.le_comass

theorem fin : P.Fin β ∧ P.E β ≤ η * comass β := P.fin_of_energy_le (mul_pos b.η_pos b.comass_pos).le b.energy

theorem fibred (n : 0 < w) : Fibred (P.K w) β w P.IsSubspaceOfW := P.fibred b.profile (b.mass_lt n)

theorem redAt_mult_le {p v} (t : P.At p v) (r : RegularPlace v) (n : 0 < w) {s : ℝ} (l : 0 < s - η * log p) :
    letI a := (s - η * log p) * exp ξ * P.D.ord p v
    redAt v a (P.mult w p s) ≤ redAt v a (P.K w β) :=
  have a := mul_pos (mul_pos l (exp_pos ξ)) t.ord_pos
  have : 1 / 2 ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast p.2.two_le))
  ((FiniteCoverTheory.redLE_iff a).2 (t.mult b.profile.profile (b.mass_lt n) b.η_pos.le b.apply_le fun _ e =>
    ⟨(b.pos_mem e.ne').1, by linarith [(b.pos_mem e.ne').2, b.η_le]⟩)).le r a

end Plane.IsTestProfile

theorem Plane.ht_K_le_of_energy (P : Plane L Z) {E : ℝ} (m : mass φ < w) (n : 0 < w) (p : 0 ≤ E) (e : P.energy φ ≤ .ofReal E) :
    Bdl (P.K w φ) ∧ ht (P.K w φ) ≤ comass φ + E := by
  obtain ⟨f, l⟩ := P.fin_of_energy_le p e
  have w1 := (Nat.one_le_cast (α := ℝ)).2 n
  refine ⟨P.isBundle_K w f, le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 n)⟩
  rw [P.ht_K n f m]; nlinarith [mul_nonneg (mass_nonneg f.1.profile) (comass_nonneg f.1.profile)]

end FiniteCoverTheory
