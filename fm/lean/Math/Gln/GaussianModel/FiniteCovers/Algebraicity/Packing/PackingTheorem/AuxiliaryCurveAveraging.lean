import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.LocalTermsLiouville

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter Real
variable {E T ι : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [CompleteSpace E] [Lattice T] [BoundedOrder T] [Fintype ι]

variable (E T ι) in
structure Setup where
  j : E → T
  ν₀ : T → ℝ
  L₀ : Flag E → T → ℝ
  ν : ι → T → ℝ
  L : ι → Flag E → T → ℝ
  R : Flag E
  F : ι → Flag E
  σ : ℝ
  η : ℝ
  n : ℕ
  mesh : Mesh η n
  term₀ : Term j ν₀ L₀
  terms (x) : Term j (ν x) (L x)
  super₀ {G} : Within 1 G → Super fun A => L₀ G A - ν₀ A
  super (x) {G} : Within 1 G → Super fun A => L x G A + ν x A
  total : ν₀ ⊤ = 1
  stable (A) : ∑ x, ν x A ≤ ν₀ A + σ
  full : 1 - σ ≤ ∑ x, ν x ⊤
  withinOne : Within 1 R
  wF (x) : Within 1 (F x)

namespace Setup
variable (P : Setup E T ι) {k w s : ℝ}

structure Depth (w : ℝ) : Prop where
  pos : 0 < w
  le : 10 ^ 4 * (P.n * w) ≤ P.η
  cube : P.σ ≤ w ^ 3

def q (A : T) : ℝ := P.ν₀ A - ∑ x, P.ν x A
def ρ (A : T) : ℝ := dot P.j P.ν₀ P.R A
def root (k w : ℝ) (A : T) : ℝ := term P.L₀ w (k • P.R) A - P.q A / w
def ends (w : ℝ) (A : T) : ℝ := ∑ x, term (P.L x) w (P.F x) A
def G (k : ℝ) (x : ι) : Flag E := P.F x + k • P.R
def best (k s : ℝ) : ℝ := ∑ x, P.ν x ⊤ * tail (P.G k x) s

def slack (k w s : ℝ) (A : T) : ℝ := s * P.ν₀ A + P.best k s - P.root k w A - P.ends w A

theorem σ_nonneg : 0 ≤ P.σ := by linarith [P.stable ⊤, P.full, P.total]
theorem one_le_n : (1 : ℝ) ≤ P.n := by nlinarith [P.mesh.eq, P.mesh.le, P.mesh.pos]

theorem sub₀ (A B) : P.ν₀ (A ⊔ B) + P.ν₀ (A ⊓ B) ≤ P.ν₀ A + P.ν₀ B := by
  have := P.super₀ ((Within.const le_rfl).mono zero_le_one) A B
  simp only [Flag.const_zero, P.term₀.apply_zero] at this
  linarith

theorem super_ν (x) : Super (P.ν x) := by simpa [(P.terms x).apply_zero] using P.super x ((Within.const le_rfl).mono zero_le_one)

theorem sum_super (A B) : ∑ x, P.ν x A + ∑ x, P.ν x B ≤ ∑ x, P.ν x (A ⊔ B) + ∑ x, P.ν x (A ⊓ B) := by
  simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun x _ => P.super_ν x A B

theorem defect_le (x A B) :
    P.ν x (A ⊔ B) + P.ν x (A ⊓ B) - (P.ν x A + P.ν x B) ≤ P.q A + P.q B - P.q (A ⊔ B) - P.q (A ⊓ B) := by
  have := Finset.single_le_sum (fun x _ => sub_nonneg.2 (P.super_ν x A B)) (Finset.mem_univ x)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, q] at this ⊢
  linarith [P.sub₀ A B]

theorem le_q (A) : -P.σ ≤ P.q A := by rw [q]; linarith [P.stable A]
theorem q_bot : P.q ⊥ = 0 := by simp [q, P.term₀.zero, (P.terms _).zero]

theorem q_fresh (e) : P.q (P.j e) ≤ P.σ := by
  simp only [q, P.term₀.fresh, (P.terms _).fresh, ← Finset.sum_mul, P.total]
  nlinarith [P.full, P.σ_nonneg, rk_nonneg e, (rk_le_top e).trans_eq P.term₀.one]

theorem q_inf (A e) : P.q (A ⊓ P.j e) ≤ P.q A + 2 * P.σ := by
  have a := P.q_fresh e
  simp only [q] at a ⊢
  linarith [P.sub₀ A (P.j e), P.sum_super A (P.j e), P.stable (A ⊔ P.j e)]

theorem wR3 : Within 3 P.R := P.withinOne.mono (by norm_num)
theorem wF3 (x) : Within 3 (P.F x) := (P.wF x).mono (by norm_num)
theorem wkR (h : k ∈ Icc 0 2) : Within 3 (k • P.R) := (P.withinOne.smul h.1).mono (by linarith [h.2])
theorem wG (h : k ∈ Icc 0 2) (x) : Within 3 (P.G k x) := ((P.wF x).add (P.withinOne.smul h.1)).mono (by linarith [h.2])

theorem ρ_le (A) : P.ρ A ≤ ∑ x, dot P.j (P.ν x) P.R A + 4 * (P.q A + 2 * P.σ) + P.η := by
  have a := ((P.term₀.falls P.wR3 A).riemann P.mesh).2
  have b := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => sub_nonneg.1 (((P.terms x).falls P.wR3 A).riemann P.mesh).1
  have c := P.mesh.sum_le fun a _ => P.q_inf A (P.R (P.η * (a + 1)))
  have d := mul_le_of_le_one_right P.mesh.pos.le ((P.term₀.mono (le_top (a := A ⊓ P.j (P.R 0)))).trans_eq P.total)
  rw [Finset.sum_comm] at b
  rw [P.mesh.sum_const] at c
  generalize P.q A = z at c
  simp only [q, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at c
  simp only [ρ, dot]
  linarith

theorem root_mul (k0 : 0 < k) (w0 : 0 < w) (A) : P.root k w A = k * P.root 1 (k * w) A := by
  simp only [root, term, Flag.one_smul, Flag.smul_smul _ w0.le k0.le, mul_comm w]
  field_simp

namespace Depth
variable {P} (h : P.Depth w)
include h

theorem small : 10 ^ 4 * w ≤ P.η := by nlinarith [h.le, h.pos, P.one_le_n]
theorem third : w * 3 ≤ 1 := by linarith [h.small, P.mesh.le]
theorem σ_div : P.σ / w ≤ w := by rw [div_le_iff₀ h.pos]; nlinarith [h.cube, h.third, mul_pos h.pos h.pos]
theorem σ_le : P.σ ≤ w := by nlinarith [(div_le_iff₀ h.pos).1 h.σ_div, h.third, h.pos]
theorem mass_le : ∑ x, P.ν x ⊤ ≤ 2 := by linarith [P.stable ⊤, P.total, h.σ_le, h.third]
theorem mul_mass_le : w * ∑ x, P.ν x ⊤ ≤ w * 2 := mul_le_mul_of_nonneg_left h.mass_le h.pos.le

theorem root_le (hk : k ∈ Ioc 0 2) (A) : P.root k w A ≤ k * P.ρ A + 2 * P.η := by
  have f := P.wkR (Ioc_subset_Icc_self hk)
  have := P.term₀.liouville h.pos h.third f (A := A) (H := fun A => P.q A / w) (ε := w) P.mesh (fun A B => by
      simp only [term, ← sub_div, ← add_div, q]
      exact div_le_div_of_nonneg_right (by linarith [P.super₀ ((f.smul h.pos.le).mono h.third) A B, P.sum_super A B]) h.pos.le)
    (by simp [P.q_bot]) (fun A => by linear_combination h.σ_div + div_le_div_of_nonneg_right (P.le_q A) h.pos.le)
    (fun e => (div_le_div_of_nonneg_right (P.q_fresh e) h.pos.le).trans h.σ_div) le_rfl fun _ _ => by simpa only [add_zero] using P.sub₀ ..
  rw [dot_smul hk.1, P.total] at this
  rw [root, ρ]
  linarith [h.le, P.mesh.pos]

theorem ends_le (hk : k ∈ Ioc 0 2) (A) : k * P.ρ A + P.ends w A ≤ ∑ x, term (P.L x) w (P.G k x) A + 8 * P.q A + 3 * P.η := by
  have a := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    (P.terms x).term_add h.pos h.third (P.wF3 x) (P.wkR (Ioc_subset_Icc_self hk)) A
  simp only [dot_smul hk.1, Finset.sum_add_distrib, ← Finset.mul_sum] at a
  have b : 0 ≤ 4 * (P.q A + 2 * P.σ) + P.η := by linarith [P.le_q A, P.σ_nonneg, P.mesh.pos]
  simp only [ends, G]
  linarith [mul_le_mul_of_nonneg_left (P.ρ_le A) hk.1.le, mul_le_mul_of_nonneg_right hk.2 b, h.mul_mass_le, h.σ_le, h.small, h.pos]

theorem gain_le (hk : k ∈ Ioc 0 2) (hs : s ∈ Icc 0 4) (A) : k * P.ρ A - P.root k w A ≤ P.slack k w s A + 8 * P.q A + 4 * P.η := by
  have a := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (P.terms x).term_le h.pos h.third (P.wG (Ioc_subset_Icc_self hk) x) hs.1 A
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at a
  rw [slack, best]
  linarith [h.ends_le hk A, mul_le_mul_of_nonneg_left (P.stable A) hs.1, mul_le_mul_of_nonneg_right hs.2 P.σ_nonneg, h.mul_mass_le,
    h.σ_le, h.small, h.pos]

theorem q_le (hk : k ∈ Ioc 0 2) (hs : 0 ≤ s) {A c} (l : P.slack k w s A ≤ c) : P.q A ≤ (c + 10) * w := by
  have a := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (P.terms x).term_sub h.pos h.third (P.wF3 x) (bot_le (a := A))
  have b := P.term₀.term_sub h.pos h.third (P.wkR (Ioc_subset_Icc_self hk)) (bot_le (a := A))
  simp only [term.eq_1 _ _ _ (⊥ : T), P.term₀.bot, (P.terms _).bot, P.term₀.zero, (P.terms _).zero, zero_div, sub_zero, P.total,
    Finset.sum_add_distrib, ← Finset.mul_sum] at a b
  have c : 0 ≤ P.best k s := Finset.sum_nonneg fun x _ => mul_nonneg ((P.terms x).nonneg _) (tail_nonneg ..)
  rw [slack, root, ends] at l
  rw [← div_le_iff₀ h.pos]
  linarith [mul_nonneg hs (P.term₀.nonneg A), P.stable A, (P.term₀.mono (le_top (a := A))).trans_eq P.total, h.mul_mass_le, h.σ_le,
    h.small, P.mesh.le]

theorem le_slack (hk : k ∈ Ioc 0 2) (hs : s ∈ Icc 0 4) (A) : 0 ≤ P.slack k w s A + 7 * P.η := by
  rcases le_total (P.slack k w s A) 0 with l | l
  · linarith [h.q_le hk hs.1 l, h.gain_le hk hs A, h.root_le hk A, h.small, h.pos]
  · linarith [P.mesh.pos]

theorem super (hk : k ∈ Ioc 0 2) (hs : 0 ≤ s) : Super fun A => P.root k w A + P.ends w A - s * P.ν₀ A := fun A B => by
  have a := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => P.super x (((P.wF3 x).smul h.pos.le).mono h.third) A B
  have b := P.super₀ (((P.wkR (Ioc_subset_Icc_self hk)).smul h.pos.le).mono h.third) A B
  simp only [Finset.sum_add_distrib] at a b
  simp only [root, ends, term, q, ← Finset.sum_div]
  linear_combination div_le_div_of_nonneg_right (add_le_add a b) h.pos.le + s * P.sub₀ A B

theorem fresh (hk : k ∈ Ioc 0 2) (e) :
    k * P.R.meanOn e + ∑ x, P.ν x ⊤ * (P.F x).meanOn e ≤ P.root k w (P.j e) + P.ends w (P.j e) + P.η := by
  have a := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (P.terms x).dot_le h.pos h.third (P.wF3 x) (P.j e)
  have b := P.term₀.dot_le h.pos h.third (P.wkR (Ioc_subset_Icc_self hk)) (P.j e)
  simp only [dot_smul hk.1, P.term₀.dot_fresh P.withinOne, (P.terms _).dot_fresh (P.wF _), P.total, Finset.sum_add_distrib, ← Finset.mul_sum] at a b
  rw [root, ends]
  linarith [(div_le_div_of_nonneg_right (P.q_fresh e) h.pos.le).trans h.σ_div, h.mul_mass_le, h.small, h.pos]

theorem liouville {t : ℝ} (ht : P.Depth t) (l : w ≤ t) (deep : 10 ^ 4 * (Fintype.card ι * P.n * w) ≤ P.η * t) {A} (tight : P.q A ≤ 138 * w) :
    ∑ x, term (P.L x) t (P.G 1 x) A ≤ ∑ x, dot P.j (P.ν x) (P.G 1 x) A + 3 * P.η := by
  have t0 := ht.pos
  have w0 := h.pos
  have σ : P.σ / t ≤ w := (div_le_div_of_nonneg_left P.σ_nonneg w0 l).trans h.σ_div
  have f := P.wG (k := 1) (by simp)
  have a := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    (P.terms x).liouville t0 ht.third (f x) (A := A) (H := fun A => P.q A / t) (ε := w) (d := 143 * w) P.mesh (fun A B => by
      simp only [term, ← sub_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith [P.super x (((f x).smul t0.le).mono ht.third) A B, P.defect_le x A B]) t0.le)
    (by simp [P.q_bot]) (fun A => by linear_combination σ + div_le_div_of_nonneg_right (P.le_q A) t0.le)
    (fun e => (div_le_div_of_nonneg_right (P.q_fresh e) t0.le).trans σ) (by positivity) fun e e' => by
      linarith [P.defect_le x (A ⊓ P.j e) (P.j e'), P.q_inf A e, P.q_fresh e', P.le_q (A ⊓ P.j e ⊔ P.j e'), P.le_q (A ⊓ P.j e ⊓ P.j e'), h.σ_le]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a
  have η0 := P.mesh.pos
  have b : Fintype.card ι * (P.q A / t) ≤ P.η / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ t0]
    linear_combination (Fintype.card ι : ℝ) * tight + 138 * Fintype.card ι * w * P.one_le_n + 138 / 10 ^ 4 * deep +
      (1 / 2 - 138 / 10 ^ 4) * (mul_pos η0 t0).le
  linarith [mul_le_mul_of_nonneg_left h.mass_le η0.le, mul_le_mul_of_nonneg_left ht.mul_mass_le P.n.cast_nonneg, ht.le,
    mul_le_mul_of_nonneg_left ht.third η0.le]

end Depth
end Setup
end FiniteCoverTheory.Pack
