import Gln.GaussianModel.FiniteCovers.Assembly.CoverTheorems
import Gln.GaussianModel.FiniteCovers.CuspForms.UnitaryCharacters
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Clifford

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations Automorphic FiniteCoverTheory.Statement
open QuaternionForms (WeilReal)
open Complex (I exp)
open FiniteCoverTheory.Forms (unitaryExpCharacter waves waves_apply unitExp exists_waves)
open scoped ComplexConjugate Real

variable {Z : Flow} {ι : WeilReal →ₜ* Z} {d : ℕ}

theorem unitaryExpCharacter_eq (p z : ℂ) : unitaryExpCharacter p z = exp ((2 * (p * z).im : ℝ) * I) := by rw [FiniteCoverTheory.Forms.unitaryExpCharacter, Complex.sub_conj]

theorem eq_of_waves {ν : Multiset ℂ} {z c : ℂ} (n : ‖c‖ = 1) (h : waves z ν = ν.card * c) {p} (m : p ∈ ν) : unitaryExpCharacter p z = c := by
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem m
  have one p : ‖unitaryExpCharacter p z‖ = 1 := by rw [unitaryExpCharacter_eq, Complex.norm_exp_ofReal_mul_I]
  have ne : c ≠ 0 := by rintro rfl; simp at n
  refine eq_of_div_eq_one ((eq_of_add_eq (m := 1) (n := s.card) (y := waves z s / c) (by simp [one, n]) ?_ ?_).trans Nat.cast_one)
  · simpa [waves_apply, one, n] using norm_multiset_sum_le (s.map (unitaryExpCharacter · z))
  · rw [← add_div, div_eq_iff ne]; simpa [waves_apply, add_comm] using h

theorem Stiff.character (h : Stiff ι) (pos : ∀ u, Z.pos (ι (toWeil u)) = Real.log (‖u.1‖ ^ 2)) {δ : Z → ℂ} (c : IsChar 1 δ) (still : ∀ t, δ (Z.real t) = 1)
    (t : ℝ) : δ (ι (toWeil (unitExp t))) = 1 := by
  obtain ⟨ν, card, e⟩ := exists_waves (c.comp (ι.comp toWeil).1 (ι.comp toWeil).continuous)
  obtain ⟨p, rfl⟩ := Multiset.card_eq_one.1 card
  replace e z : δ (ι (toWeil (unitExp z))) = unitaryExpCharacter p z := (e z).trans (by simp [waves_apply])
  replace pos (t : ℝ) : Z.pos (ι (toWeil (unitExp t))) = 2 * t := by simp [pos, unitExp]
  have : -p.im = 0 := h.frequency (fun t => ⟨_, (pos (t / 2)).trans (by ring)⟩) ((isChar_exp Z (-p.im)).mul c) (by simp [still]) fun u => by
    rw [show u * star u = unitExp (Real.log (‖u.1‖ ^ 2)) from Units.ext <| (Complex.mul_conj' _).trans <| by
      rw [unitExp, Units.val_mk0, ← Complex.ofReal_exp, Real.exp_log (by simp [sq]), Complex.ofReal_pow]]
    rw [Pi.mul_apply, pos, e, unitaryExpCharacter_eq, ← Complex.exp_add, Complex.im_mul_ofReal, ← Complex.exp_zero]
    congr 1; simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring
  simp [e, unitaryExpCharacter_eq, neg_eq_zero.1 this]

theorem exists_weight {ν : Multiset ℂ} {n : ℕ} (real : ∀ t : ℝ, waves t ν = ν.card * 1) (sign : waves (π * I) ν = ν.card * exp (n * (π * I))) :
    ∃ a : ℕ, (fun u : ℂˣ => ‖u.1‖ ^ a * waves u.1.log ν) ∈ monomials a := by
  have half p (m : p ∈ ν) : ∃ k : ℤ, p = n / 2 + k := by
    have im : p.im = 0 := by_contra fun ne => by
      have := eq_of_waves norm_one (real (π / 2 / p.im)) m
      rw [unitaryExpCharacter_eq, Complex.im_mul_ofReal, mul_div_cancel₀ _ ne, mul_div_cancel₀ _ two_ne_zero] at this
      norm_num at this
    obtain ⟨k, e⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((unitaryExpCharacter_eq ..).symm.trans (eq_of_waves (by simp [Complex.norm_exp]) sign m))
    replace e : 2 * (p.re * π) = n * π + k * (2 * π) := by simpa using congrArg Complex.im e
    exact ⟨k, Complex.ext (by simpa using show p.re = n / 2 + k from mul_right_cancel₀ Real.pi_ne_zero (by linarith)) (by simpa)⟩
  obtain ⟨b, large⟩ : ∃ b : ℕ, ∀ p ∈ ν, ∃ h ≤ 2 * b + n, p = h - (2 * b + n : ℕ) / 2 :=
    Filter.Eventually.exists (f := .atTop) <| ν.finite_toSet.eventually_all.2 fun p m => by
      obtain ⟨k, rfl⟩ := half p m
      filter_upwards [Filter.eventually_ge_atTop (k.natAbs + n)] with b l
      obtain ⟨h, e⟩ := Int.eq_ofNat_of_zero_le (a := b + n + k) (by omega)
      exact ⟨h, by omega, by rw [← Int.cast_natCast h, ← e]; push_cast; ring⟩
  generalize 2 * b + n = a at large
  refine ⟨a, ?_⟩
  clear real sign half
  induction ν using Multiset.induction with
  | empty => exact ⟨0, 0, by simp⟩
  | cons p s i =>
    obtain ⟨⟨h, l, rfl⟩, rest⟩ := Multiset.forall_mem_cons.1 large
    simp only [waves_apply, Multiset.map_cons, Multiset.sum_cons, mul_add]
    refine (monomials a).add_mem (x := fun _ => _) ⟨1, fun _ => h, fun _ => l, fun u => ?_⟩ (i rest)
    have e := Complex.exp_log u.ne_zero
    beta_reduce
    generalize u.1.log = z at e ⊢
    simp only [← e, Fin.sum_univ_one, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_conj, ← Complex.exp_nat_mul, FiniteCoverTheory.Forms.unitaryExpCharacter, ← Complex.exp_add,
      Complex.re_eq_add_conj, Nat.cast_sub l, map_mul, map_sub, map_div₀, map_natCast, map_ofNat]
    congr 1; ring

theorem central [FiniteCoverConverse.NoLegs] : Covers.Central := fun _ _ _ _ Z _ ι h abs i d ρ irr still => by
  let r : Z →* Matrix (Fin d) (Fin d) ℂ := (Submonoid.subtype _).comp (ρ.1.comp Subgroup.topEquiv.symm.toMonoidHom)
  have cont : Continuous r := continuous_subtype_val.comp (ρ.continuous.comp (continuous_id.subtype_mk _))
  have unitary z : r z ∈ Matrix.unitaryGroup (Fin d) ℂ := (ρ _).2
  constructor
  · rintro ⟨a, w⟩ u x y real e
    obtain ⟨n, l, w⟩ := w 1
    obtain ⟨z, k, tr⟩ := w u
    obtain rfl : z = x := Subtype.ext (by simp [e, k])
    simp only [Complex.conj_eq_iff_im.2 real, ← pow_add, Nat.add_sub_cancel' (l _)] at tr
    have un : (‖u.1‖ ^ a / u.1 ^ a) • (ρ z).1 ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, (ρ z).2.2, Complex.star_def, Complex.mul_conj']; simp
    have one : (‖u.1‖ ^ a / u.1 ^ a) • (ρ z).1 = 1 := congrArg Subtype.val (eq_one_of_trace (A := ⟨_, un⟩) (by simp [div_mul_eq_mul_div, tr]))
    rw [← eq_inv_smul_iff₀ (by simp)] at one
    exact Subtype.ext (by simp [one])
  intro commute
  let σ := r.comp (ι.comp toWeil).1
  have scalar (u : ℂˣ) (real : u.1.im = 0) : ∃ c : ℂ, σ u = c • 1 :=
    SlidingFunctions.Packets.exists_scalar (ρ := (Submonoid.subtype _).comp ρ.1) irr fun y => congrArg Subtype.val (commute u ⟨_, trivial⟩ y real rfl).symm
  have power (n : ℕ) z : σ (unitExp (n * z)) = σ (unitExp z) ^ n := by rw [← map_pow]; exact congrArg σ (Units.ext (Complex.exp_nat_mul ..))
  obtain ⟨ν, card, e⟩ := exists_waves (Automorphic.isChar_trace σ (cont.comp (ι.comp toWeil).continuous) fun _ => unitary _)
  obtain ⟨n, sign⟩ : ∃ n : ℕ, σ (unitExp (π * I)) = exp (n * (π * I)) • 1 := by
    obtain ⟨c, k⟩ := scalar (unitExp (π * I)) (by simp [unitExp])
    have := congrArg Matrix.trace (power 2 (π * I))
    rw [show unitExp ((2 : ℕ) * (π * I)) = 1 from Units.ext (by simp [unitExp, ← mul_assoc]), k] at this
    obtain rfl | rfl : c = 1 ∨ c = -1 := by simpa [smul_pow, irr.1.ne'] using this.symm
    exacts [⟨0, by simpa using k⟩, ⟨1, by simpa using k⟩]
  obtain ⟨a, m⟩ := exists_weight (ν := ν) (n := n) (fun t => by
    obtain ⟨c, k⟩ := scalar (unitExp (t / d : ℝ)) (Complex.exp_ofReal_im _)
    have det : (σ _).det = 1 := (stiff h abs i).character i.pos_toWeil (isChar_det r cont unitary)
      (fun t => (congrArg (·.1.det) (still t ⟨_, trivial⟩ rfl)).trans Matrix.det_one) (t / d)
    rw [k, Matrix.det_smul] at det
    rw [← e, show (t : ℂ) = d * (t / d : ℝ) by simp [mul_div_cancel₀, irr.1.ne'], power, k]
    simp [smul_pow, card, show c ^ d = 1 by simpa using det]) (by rw [← e, sign]; simp [card, mul_comm])
  refine ⟨a, (isAlgebraic_toRep i isOpen_univ still).1 ((isAlgebraic_iff _).2 fun g => ?_)⟩
  convert (show _ ∈ monomials (toRep isOpen_univ still a).a from m) with u
  rw [tr_of_mem (toRep isOpen_univ still a) trivial, ← e]
  refine congr($(congrArg Complex.ofReal (size_infinite i g u) |>.trans (Complex.ofReal_pow ..)) * $(?_))
  rw [show unitExp u.1.log = u from Units.ext (Complex.exp_log u.ne_zero)]
  exact (Automorphic.isChar_trace r cont unitary).map_conj _ g

end FiniteCoverTheory.Join
