import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TowerPoint₂
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem N_pos (C : Const p) : 0 < C.N := Nat.succ_pos _

theorem p_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

theorem p_ne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem norm_intCast (z : ℤ) : ‖(z : PadicAlgCl p)‖ = ‖(z : ℚ_[p])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p))]
  exact PadicAlgCl.norm_extends p _

theorem norm_natCast (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  simpa using norm_intCast (p := p) n

theorem norm_natCast_le (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  rw [norm_natCast]; simpa using Padic.norm_int_le_one (p := p) n

theorem norm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by rw [norm_natCast, Padic.norm_p]

theorem norm_p_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [norm_p]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

theorem norm_p_pos : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 p_ne

theorem root_sq_eq (C : Const p) : C.B.j C.B.root ^ 2 = ((-(C.B.d₀ : ℤ) : ℤ) : PadicAlgCl p) := by
  rw [← map_pow, C.B.root_sq]; simp

theorem norm_root (C : Const p) : ‖C.B.j C.B.root‖ = 1 := by
  have h : ‖((-(C.B.d₀ : ℤ) : ℤ) : ℚ_[p])‖ = 1 := by
    refine le_antisymm (Padic.norm_int_le_one _) (le_of_not_gt fun h => C.B.inert ?_)
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 ((Padic.norm_intCast_lt_one_iff).1 h)
    push_cast at this
    rw [this]
    exact IsSquare.zero
  have e : ‖C.B.j C.B.root‖ ^ 2 = 1 := by rw [← norm_pow, root_sq_eq, norm_intCast, h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e

theorem not_hasDeg_one (C : Const p) {𝒦 : PField p} (h : UnramifiedQuadraticBase C ≤ 𝒦) {s : PadicAbsoluteGaloisGroup₂ p} (m : s ∈ 𝒦.fixingSubgroup) :
    ¬ HasDeg s 1 := by
  intro d
  have fx : s (C.B.j C.B.root) = C.B.j C.B.root :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 m _ (h (IntermediateField.mem_adjoin_simple_self _ _))
  have lt := d _ (norm_root C).le
  rw [pow_one, fx] at lt
  have p2 : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by have := C.B.seven_le; omega)
  have e : C.B.j C.B.root ^ p - C.B.j C.B.root =
      C.B.j C.B.root * ((((-(C.B.d₀ : ℤ)) ^ (p / 2) - 1 : ℤ)) : PadicAlgCl p) := by
    rw [Int.cast_sub, Int.cast_pow, ← root_sq_eq, ← pow_mul, mul_sub, ← pow_succ', Int.cast_one, mul_one,
      show 2 * (p / 2) + 1 = p by omega]
  rw [e, norm_mul, norm_root, one_mul, norm_intCast, Padic.norm_intCast_lt_one_iff] at lt
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 lt
  push_cast at z
  have ne : (-(C.B.d₀ : ZMod p)) ≠ 0 := fun h0 => C.B.inert (by rw [h0]; exact IsSquare.zero)
  exact C.B.inert ((ZMod.euler_criterion p ne).2 (sub_eq_zero.1 z))

theorem norm_pow_finrank (K : PField p) [FiniteDimensional ℚ_[p] K] (x : K) :
    ‖Algebra.norm ℚ_[p] x‖ = ‖(x : PadicAlgCl p)‖ ^ Module.finrank ℚ_[p] K := ClassFieldTheory₃.norm_norm x

theorem resDeg_le (K : PField p) [FiniteDimensional ℚ_[p] K] (x : PadicAlgCl p) (hx : x ∈ K) (x0 : x ≠ 0) (n : ℕ)
    (n0 : 0 < n) (h : ‖x‖ ^ Module.finrank ℚ_[p] K = ((p : ℝ)⁻¹) ^ n) : resDeg K ≤ n :=
  Nat.sInf_le ⟨n0, _, (art K (Units.mk0 (⟨x, hx⟩ : K) fun e => x0 (congrArg Subtype.val e))).2,
    hasDeg_artinMap (by rw [Padic.norm_p]; exact h)⟩

theorem resDeg_set_nonempty (K : PField p) [FiniteDimensional ℚ_[p] K] :
    {f | 0 < f ∧ ∃ s ∈ K.fixingSubgroup, HasDeg s f}.Nonempty :=
  ⟨_, Module.finrank_pos (R := ℚ_[p]) (M := K), _,
    (art K (Units.mk0 (p : K) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))).2,
    hasDeg_artinMap (by rw [Padic.norm_p]; exact congrArg (· ^ _) norm_p)⟩

theorem two_le_resDeg (C : Const p) (K : PField p) [FiniteDimensional ℚ_[p] K] (h : UnramifiedQuadraticBase C ≤ K) : 2 ≤ resDeg K := by
  refine le_csInf (resDeg_set_nonempty K) fun f hf => ?_
  obtain ⟨f0, s, m, d⟩ := hf
  by_contra lt
  obtain rfl : f = 1 := by omega
  exact not_hasDeg_one C h m d

theorem fd_adjoin_of_pow {x : PadicAlgCl p} : FiniteDimensional ℚ_[p] ↥(IntermediateField.adjoin ℚ_[p] {x}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

theorem finrank_adjoin_le {x : PadicAlgCl p} {m : ℕ} (m0 : 0 < m) {c : ℚ_[p]}
    (h : x ^ m = algebraMap ℚ_[p] (PadicAlgCl p) c) :
    Module.finrank ℚ_[p] ↥(IntermediateField.adjoin ℚ_[p] {x}) ≤ m := by
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ_[p] x (p := Polynomial.X ^ m - Polynomial.C c) ?_)
    (Polynomial.X_pow_sub_C_ne_zero m0 c)).trans ?_
  · simp [h]
  · rw [Polynomial.natDegree_X_pow_sub_C]

theorem finiteDimensional_quadraticField (C : Const p) : FiniteDimensional ℚ_[p] (UnramifiedQuadraticBase C) := fd_adjoin_of_pow

theorem finrank_quadraticField_le_two (C : Const p) : Module.finrank ℚ_[p] (UnramifiedQuadraticBase C) ≤ 2 :=
  finrank_adjoin_le two_pos (c := ((-(C.B.d₀ : ℤ) : ℤ) : ℚ_[p])) (by rw [map_intCast]; exact root_sq_eq C)

theorem resDeg_quadraticField_eq_two (C : Const p) : resDeg (UnramifiedQuadraticBase C) = 2 := by
  have := finiteDimensional_quadraticField C
  refine le_antisymm ((resDeg_le _ (p : PadicAlgCl p) (natCast_mem _ _) p_ne _ Module.finrank_pos ?_).trans
    (finrank_quadraticField_le_two C)) (two_le_resDeg C _ le_rfl)
  rw [norm_p]

theorem finiteDimensional_towerField (C : Const p) (π : ℕ → PadicAlgCl p) (j : ℕ) : FiniteDimensional ℚ_[p] (RamifiedTowerField C π j) :=
  have := finiteDimensional_quadraticField C
  have := fd_adjoin_of_pow (x := π j)
  IntermediateField.finiteDimensional_sup _ _

section tower
variable (C : Const p) {π : ℕ → PadicAlgCl p} (hπ : ∀ j, π (j + 1) ^ C.N = π j)
include hπ

theorem pi_pow (i : ℕ) : ∀ k, π (i + k) ^ C.N ^ k = π i
  | 0 => by simp
  | k + 1 => by rw [pow_succ', pow_mul, ← add_assoc, hπ, pi_pow i k]

variable (h0 : π 0 = p)
include h0

theorem pi_pow_zero (j : ℕ) : π j ^ C.N ^ j = p := by rw [← h0]; simpa using pi_pow C hπ 0 j

theorem pi_ne (j : ℕ) : π j ≠ 0 := fun e => by
  have := pi_pow_zero C hπ h0 j
  rw [e, zero_pow (pow_ne_zero _ (N_pos C).ne')] at this
  exact p_ne this.symm

theorem norm_pi_lt (j : ℕ) : ‖π j‖ < 1 := by
  have := congrArg (‖·‖) (pi_pow_zero C hπ h0 j)
  rw [norm_pow] at this
  exact lt_of_not_ge fun h => (one_le_pow₀ h).not_gt (this ▸ norm_p_lt)

theorem resDeg_towerField (j : ℕ) : resDeg (RamifiedTowerField C π j) = 2 := by
  have := finiteDimensional_towerField C π j
  have := finiteDimensional_quadraticField C
  have := fd_adjoin_of_pow (x := π j)
  have N0 : 0 < C.N ^ j := pow_pos (N_pos C) j
  refine le_antisymm ?_ (two_le_resDeg C _ le_sup_left)
  have le : Module.finrank ℚ_[p] (RamifiedTowerField C π j) ≤ 2 * C.N ^ j :=
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (finrank_quadraticField_le_two C)
      (finrank_adjoin_le N0 (c := (p : ℚ_[p])) (by rw [map_natCast]; exact pi_pow_zero C hπ h0 j)))
  have m : π j ∈ RamifiedTowerField C π j := (le_sup_right : _ ≤ RamifiedTowerField C π j) (IntermediateField.mem_adjoin_simple_self _ _)
  set F := Module.finrank ℚ_[p] (RamifiedTowerField C π j) with hF
  have Fpos : 0 < F := Module.finrank_pos
  have x0 : Algebra.norm ℚ_[p] (⟨π j, m⟩ : RamifiedTowerField C π j) ≠ 0 :=
    Algebra.norm_ne_zero_iff.2 fun e => pi_ne C hπ h0 j (congrArg Subtype.val e)
  have e := norm_pow_finrank (RamifiedTowerField C π j) ⟨π j, m⟩
  rw [Padic.norm_eq_zpow_neg_valuation x0, ← hF] at e
  set v := (Algebra.norm ℚ_[p] (⟨π j, m⟩ : RamifiedTowerField C π j)).valuation
  have e2 : ((p : ℝ) ^ (-v)) ^ (C.N ^ j) = ((p : ℝ)⁻¹) ^ F := by
    rw [e, ← norm_p, ← pow_mul, mul_comm, pow_mul, ← norm_pow, pi_pow_zero C hπ h0 j]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, inv_zpow', zpow_right_inj₀ p_pos
    (ne_of_gt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))] at e2
  have v0 : 0 < v := by
    have : (0 : ℤ) < (F : ℤ) := by exact_mod_cast Fpos
    have : (0 : ℤ) < ((C.N ^ j : ℕ) : ℤ) := by exact_mod_cast N0
    by_contra hv
    nlinarith
  lift v to ℕ using v0.le with n hn
  have eF : F = n * C.N ^ j := by
    have : (F : ℤ) = ((n * C.N ^ j : ℕ) : ℤ) := by push_cast at *; linarith
    exact_mod_cast this
  refine (resDeg_le _ _ m (pi_ne C hπ h0 j) n (by omega) ?_).trans (Nat.le_of_mul_le_mul_right (eF ▸ le) N0)
  rw [← hF, ← e, zpow_neg, zpow_natCast, inv_pow]

end tower

theorem h_sum (C : Const p) (k : ℕ) :
    2 * ∑ l ∈ Finset.range k, (C.κ : ℤ) * (C.b - l) = C.κ * k * (C.N - k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem Hsum_eq (C : Const p) (w k : ℕ) (k0 : k ≠ 0) (hk : k ≤ C.N) :
    Hsum C w k = w + C.κ * k * (C.N - k) := by
  rw [Hsum, if_neg k0, ← h_sum]
  congr 2
  have e : (Finset.range C.N).filter (· < k) = Finset.range k := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← e, Finset.sum_filter, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem Hsum_last (C : Const p) (w : ℕ) : Hsum C w C.N = w := by
  rw [Hsum_eq C w _ (N_pos C).ne' le_rfl]; ring

theorem Hsum_gap (C : Const p) (w k : ℕ) (k0 : 0 < k) (hk : k < C.N) :
    0 < (C.N : ℤ) * Hsum C w k - k * Hsum C w C.N := by
  rw [Hsum_last, Hsum_eq C w k k0.ne' hk.le]
  have a : (0 : ℤ) < C.N - k := by omega
  have b : (0 : ℤ) < C.κ := by exact_mod_cast C.κ_pos
  have c : (0 : ℤ) < k := by exact_mod_cast k0
  have e : (C.N : ℤ) * (w + C.κ * k * (C.N - k)) - k * w = (C.N - k) * w + C.N * (C.κ * k * (C.N - k)) := by ring
  rw [e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg a.le (Int.natCast_nonneg _))
    (mul_pos (Int.natCast_pos.2 (N_pos C)) (mul_pos (mul_pos b c) a))

theorem norm_pow_sub_one_le {u : PadicAlgCl p} (hu : ‖u‖ ≤ 1) (i : ℕ) : ‖u ^ i - 1‖ ≤ ‖u - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun m _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu

theorem norm_geom_sub_le {u : PadicAlgCl p} (hu : ‖u‖ ≤ 1) (l : ℕ) :
    ‖∑ i ∈ Finset.range l, u ^ i - l‖ ≤ max (‖((l.choose 2 : ℕ) : PadicAlgCl p)‖ * ‖u - 1‖) (‖u - 1‖ ^ 2) := by
  have sq : ∀ i : ℕ, ‖u ^ i - 1 - i * (u - 1)‖ ≤ ‖u - 1‖ ^ 2 := fun i => by
    have e : u ^ i - 1 - i * (u - 1) = (∑ m ∈ Finset.range i, (u ^ m - 1)) * (u - 1) := by
      rw [Finset.sum_sub_distrib, sub_mul, geom_sum_mul]; simp
    rw [e, norm_mul, pow_two]
    exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun m _ => norm_pow_sub_one_le hu m) (norm_nonneg _)
  have e : ∑ i ∈ Finset.range l, u ^ i - l = ((l.choose 2 : ℕ) : PadicAlgCl p) * (u - 1) +
      ∑ i ∈ Finset.range l, (u ^ i - 1 - i * (u - 1)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.choose_two_right,
      ← Finset.sum_range_id, Nat.cast_sum]
    simp
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_mul _ _).le ?_)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (sq_nonneg _) fun i _ => sq i

theorem prime_root_near_one (hp : 3 ≤ p) {u : PadicAlgCl p} (hu : ‖u - 1‖ ≤ ‖(p : PadicAlgCl p)‖) {l : ℕ}
    (hl : l.Prime) (e : u ^ l = 1) : u = 1 := by
  have u1 : ‖u‖ ≤ 1 := by
    rw [← sub_add_cancel u 1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hu.trans norm_p_lt.le) norm_one.le)
  have z : (∑ i ∈ Finset.range l, u ^ i) * (u - 1) = 0 := by rw [geom_sum_mul, e, sub_self]
  refine sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left fun s0 => ?_)
  have b := norm_geom_sub_le u1 l
  rw [s0, zero_sub, norm_neg] at b
  set q := ‖(p : PadicAlgCl p)‖
  have q0 : 0 < q := norm_p_pos
  have q1 : q < 1 := norm_p_lt
  have t2 : ‖u - 1‖ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  by_cases h : l = p
  · subst l
    have c : ‖((p.choose 2 : ℕ) : PadicAlgCl p)‖ ≤ q := by
      obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_self (k := 2) two_ne_zero (by omega)
      rw [hc, Nat.cast_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le c)
    have : q ≤ q ^ 2 := b.trans (max_le ((mul_le_mul c hu (norm_nonneg _) q0.le).trans (pow_two q).ge) t2)
    nlinarith
  · have l1 : ‖(l : PadicAlgCl p)‖ = 1 := by
      rw [norm_natCast, Padic.norm_natCast_eq_one_iff]
      exact (Nat.coprime_primes (Fact.out : p.Prime) hl).2 fun e' => h e'.symm
    rw [l1] at b
    have : (1 : ℝ) ≤ q := b.trans (max_le ((mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le _)).trans hu)
      (t2.trans (by nlinarith)))
    linarith

theorem root_near_one (hp : 3 ≤ p) {u : PadicAlgCl p} (hu : ‖u - 1‖ ≤ ‖(p : PadicAlgCl p)‖) {d : ℕ} (d0 : 0 < d)
    (e : u ^ d = 1) : u = 1 := by
  induction d using Nat.strong_induction_on generalizing u with
  | _ d ih =>
    by_cases d1 : d = 1
    · simpa [d1] using e
    obtain ⟨m, hm⟩ := d.minFac_dvd
    have hl := Nat.minFac_prime d1
    have m0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm; omega
    have u1 : ‖u‖ ≤ 1 := by
      rw [← sub_add_cancel u 1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hu.trans norm_p_lt.le) norm_one.le)
    have : u ^ m = 1 := prime_root_near_one hp ((norm_pow_sub_one_le u1 m).trans hu) hl
      (by rw [← pow_mul, mul_comm, ← hm, e])
    refine ih m ?_ hu m0 this
    rw [hm]
    exact lt_mul_left m0 hl.one_lt

theorem pow_inj_near_one (hp : 3 ≤ p) {x y : PadicAlgCl p} (hx : ‖x‖ ≤ ‖(p : PadicAlgCl p)‖)
    (hy : ‖y‖ ≤ ‖(p : PadicAlgCl p)‖) {d : ℕ} (d0 : 0 < d) (e : (1 + x) ^ d = (1 + y) ^ d) : x = y := by
  have y1 : ‖1 + y‖ = 1 := by
    have h : ‖y‖ < ‖(1 : PadicAlgCl p)‖ := by rw [norm_one]; exact hy.trans_lt norm_p_lt
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le, norm_one]
  have y0 : 1 + y ≠ 0 := fun h => by rw [h, norm_zero] at y1; exact zero_ne_one y1
  have hu : ‖(1 + x) / (1 + y) - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    rw [div_sub_one y0, norm_div, y1, div_one, add_sub_add_left_eq_sub]
    simpa [sub_eq_add_neg] using (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))
  have := root_near_one hp hu d0 (by rw [div_pow, e, div_self (pow_ne_zero _ y0)])
  exact add_left_cancel ((div_eq_one_iff_eq y0).1 this)

open Polynomial in
def coef (C : Const p) (w : ℕ) (β c : PadicAlgCl p) (i : Fin C.N) : PadicAlgCl p :=
  (-((C.N.choose (i.val + 1) : PadicAlgCl p) * (-β) ^ (i.val + 1)) + if i = Fin.last _ then c else 0) *
    (p : PadicAlgCl p) ^ Hsum C w (i.val + 1)

open Polynomial in
theorem frobeniusPolyOfCoeffs_coef (C : Const p) (w : ℕ) (β c : PadicAlgCl p) :
    FrobeniusPolyOfCoeffs C w (coef C w β c) = (X - Polynomial.C β) ^ C.N - Polynomial.C c := by
  have e : ∀ i : Fin C.N, coef C w β c i * (p : PadicAlgCl p) ^ (-Hsum C w (i.val + 1)) =
      -((C.N.choose (i.val + 1) : PadicAlgCl p) * (-β) ^ (i.val + 1)) + if i = Fin.last _ then c else 0 := fun i => by
    rw [coef, mul_assoc, ← zpow_add₀ p_ne, add_neg_cancel, zpow_zero, mul_one]
  have l : ∑ i : Fin C.N, Polynomial.C (if i = Fin.last (2 * C.b) then c else 0) * X ^ (C.N - (i.val + 1)) =
      Polynomial.C c := by
    rw [Finset.sum_eq_single_of_mem (Fin.last (2 * C.b)) (Finset.mem_univ _) fun i _ h => by simp [h]]
    simp
  unfold FrobeniusPolyOfCoeffs
  simp only [e, map_add, map_neg, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [l, show X - Polynomial.C β = Polynomial.C (-β) + X by rw [map_neg]; ring, add_pow,
    Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, map_mul, map_pow,
    map_natCast, map_neg, mul_comm, mul_left_comm]
  ring

open Polynomial in
theorem prod_roots (N : ℕ) (hN : 0 < N) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ N) (β α : PadicAlgCl p) :
    ∏ i : Fin N, (X - Polynomial.C (β + ζ ^ i.val * α)) = (X - Polynomial.C β) ^ N - Polynomial.C (α ^ N) := by
  have h := congrArg (fun P : Polynomial (PadicAlgCl p) => P.comp (X - Polynomial.C β))
    (X_pow_sub_C_eq_prod hζ hN (α := α) (a := α ^ N) rfl)
  simp only [sub_comp, pow_comp, X_comp, C_comp, Polynomial.prod_comp] at h
  rw [h, ← Fin.prod_univ_eq_prod_range (fun i => X - Polynomial.C β - Polynomial.C (ζ ^ i * α))]
  exact Finset.prod_congr rfl fun i _ => by rw [map_add]; ring

section point
variable (C : Const p) (w : ℕ) {π : ℕ → PadicAlgCl p} (hπ : ∀ j, π (j + 1) ^ C.N = π j) (h0 : π 0 = p)

def beta (π : ℕ → PadicAlgCl p) : PadicAlgCl p := π 1 ^ (-Hsum C w C.N)

def cst (π : ℕ → PadicAlgCl p) (j : ℕ) : PadicAlgCl p := ((p : PadicAlgCl p) * beta C w π) ^ C.N * π j

include hπ h0

theorem beta_ne : beta C w π ≠ 0 := zpow_ne_zero _ (pi_ne C hπ h0 1)

theorem beta_pow : beta C w π ^ C.N = (p : PadicAlgCl p) ^ (-Hsum C w C.N) := by
  rw [beta, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    show π 1 ^ C.N = π 0 from hπ 0, h0]

theorem coef_last (j : ℕ) : coef C w (beta C w π) (cst C w π j) (Fin.last _) = 1 + (p : PadicAlgCl p) ^ C.N * π j := by
  have hN : (Fin.last (2 * C.b)).val + 1 = C.N := rfl
  have odd : Odd C.N := ⟨C.b, rfl⟩
  have one : beta C w π ^ C.N * (p : PadicAlgCl p) ^ Hsum C w C.N = 1 := by
    rw [beta_pow C w hπ h0, ← zpow_add₀ p_ne, neg_add_cancel, zpow_zero]
  rw [coef, hN, if_pos rfl, Nat.choose_self, Nat.cast_one, one_mul, odd.neg_pow, neg_neg, cst, mul_pow]
  calc _ = (beta C w π ^ C.N * (p : PadicAlgCl p) ^ Hsum C w C.N) * (1 + (p : PadicAlgCl p) ^ C.N * π j) := by ring
    _ = _ := by rw [one, one_mul]

theorem norm_coef_last (j : ℕ) : ‖coef C w (beta C w π) (cst C w π j) (Fin.last _)‖ = 1 := by
  rw [coef_last C w hπ h0]
  have lt : ‖(p : PadicAlgCl p) ^ C.N * π j‖ < ‖(1 : PadicAlgCl p)‖ := by
    rw [norm_mul, norm_pow, norm_one]
    exact mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one₀ (norm_nonneg _) norm_p_lt.le) (norm_nonneg _)
      (norm_pi_lt C hπ h0 j)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne', max_eq_left lt.le, norm_one]

theorem norm_coef_lt (j : ℕ) (i : Fin C.N) (hi : i ≠ Fin.last _) :
    ‖coef C w (beta C w π) (cst C w π j) i‖ < 1 := by
  rw [coef, if_neg hi, add_zero, norm_mul, norm_neg, norm_mul, norm_pow, norm_neg, mul_assoc]
  refine mul_lt_one_of_nonneg_of_lt_one_right (norm_natCast_le _)
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) ?_
  have hk : i.val + 1 < C.N := by
    have := i.isLt
    have : i.val ≠ 2 * C.b := fun e => hi (Fin.ext e)
    show i.val + 1 < 2 * C.b + 1
    simp only [Const.N] at *
    omega
  refine lt_of_not_ge fun ge => (one_le_pow₀ (n := C.N) ge).not_gt ?_
  rw [mul_pow, ← pow_mul, mul_comm (i.val + 1), pow_mul, ← norm_pow, beta_pow C w hπ h0, norm_zpow, norm_zpow,
    ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ norm_p_pos.ne']
  refine zpow_lt_one₀ norm_p_pos norm_p_lt ?_
  have := Hsum_gap C w (i.val + 1) i.val.succ_pos hk
  push_cast at *
  linarith

omit h0 in
theorem pi_one_mem (j : ℕ) (j1 : 1 ≤ j) : π 1 ∈ RamifiedTowerField C π j := by
  rw [← pi_pow C hπ 1 (j - 1), Nat.add_sub_cancel' j1]
  exact pow_mem ((le_sup_right : _ ≤ RamifiedTowerField C π j) (IntermediateField.mem_adjoin_simple_self _ _)) _

theorem beta_mem (j : ℕ) (j1 : 1 ≤ j) : beta C w π ∈ RamifiedTowerField C π j := zpow_mem (pi_one_mem C hπ j j1) _

theorem coef_mem (j : ℕ) (j1 : 1 ≤ j) (i : Fin C.N) : coef C w (beta C w π) (cst C w π j) i ∈ RamifiedTowerField C π j := by
  have hb := beta_mem C w hπ h0 j j1
  have hc : cst C w π j ∈ RamifiedTowerField C π j := mul_mem (pow_mem (mul_mem (natCast_mem _ _) hb) _)
    ((le_sup_right : _ ≤ RamifiedTowerField C π j) (IntermediateField.mem_adjoin_simple_self _ _))
  refine mul_mem (add_mem (neg_mem (mul_mem (natCast_mem _ _) (pow_mem (neg_mem hb) _))) ?_)
    (zpow_mem (natCast_mem _ _) _)
  split_ifs
  · exact hc
  · exact zero_mem _

end point

theorem point (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : UnramifiedQuadraticBase C ≤ 𝒦)
    (E : PField p) (π : ℕ → PadicAlgCl p) (j : ℕ) (h0 : π 0 = p) (hπ : ∀ j, π (j + 1) ^ C.N = π j) (j1 : 1 ≤ j)
    (hσ : ∀ ζ : PadicAlgCl p, ζ ^ C.N = 1 →
      ∃ σ ∈ (E ⊔ RamifiedTowerField C π j).fixingSubgroup, σ (π (j + 1)) = ζ * π (j + 1)) :
    FiniteDimensional ℚ_[p] (RamifiedTowerField C π j) ∧ UnramifiedQuadraticBase C ≤ RamifiedTowerField C π j ∧ resDeg (RamifiedTowerField C π j) = resDeg (UnramifiedQuadraticBase C) ∧
    ∃ a : Fin C.N → PadicAlgCl p, (∀ i, a i ∈ RamifiedTowerField C π j ∧ ‖a i‖ ≤ 1) ∧ ‖a (Fin.last _)‖ = 1 ∧
      (∀ i ≠ Fin.last _, ‖a i‖ < 1) ∧ ∃ β : Fin C.N → PadicAlgCl p,
        ∏ i, (Polynomial.X - Polynomial.C (β i)) = FrobeniusPolyOfCoeffs C w a ∧
        Function.Injective (fun i => β i ^ (resDeg 𝒦 / 2)) ∧
        ∀ i i', ∃ σ ∈ (E ⊔ RamifiedTowerField C π j).fixingSubgroup, σ (β i ^ (resDeg 𝒦 / 2)) = β i' ^ (resDeg 𝒦 / 2) := by
  have N0 : 0 < C.N := N_pos C
  have : NeZero (C.N : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 N0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) C.N
  set b := beta C w π with hb
  set x : ℕ → PadicAlgCl p := fun i => (p : PadicAlgCl p) * (ζ ^ i * π (j + 1)) with hx
  refine ⟨finiteDimensional_towerField C π j, le_sup_left, (resDeg_towerField C hπ h0 j).trans (resDeg_quadraticField_eq_two C).symm,
    coef C w b (cst C w π j), fun i => ⟨coef_mem C w hπ h0 j j1 i, ?_⟩, norm_coef_last C w hπ h0 j,
    norm_coef_lt C w hπ h0 j, fun i => b * (1 + x i.val), ?_, ?_, ?_⟩
  · by_cases hi : i = Fin.last _
    · rw [hi]; exact (norm_coef_last C w hπ h0 j).le
    · exact (norm_coef_lt C w hπ h0 j i hi).le
  · rw [frobeniusPolyOfCoeffs_coef, ← show ((p : PadicAlgCl p) * b * π (j + 1)) ^ C.N = cst C w π j by rw [cst, mul_pow, hπ],
      ← prod_roots C.N N0 hζ]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hx]
    congr 2
    ring
  · have ζ1 : ‖ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) N0.ne').1 (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
    have small : ∀ i : ℕ, ‖x i‖ ≤ ‖(p : PadicAlgCl p)‖ := fun i => by
      rw [hx, norm_mul, norm_mul, norm_pow, ζ1, one_pow, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_pi_lt C hπ h0 _).le
    have d0 : 0 < resDeg 𝒦 / 2 := Nat.div_pos (two_le_resDeg C 𝒦 h𝒦) two_pos
    intro i i' e
    simp only [mul_pow] at e
    have := pow_inj_near_one (by have := C.B.seven_le; omega) (small i) (small i') d0
      (mul_left_cancel₀ (pow_ne_zero _ (beta_ne C w hπ h0)) e)
    exact Fin.ext (hζ.pow_inj i.isLt i'.isLt
      (mul_right_cancel₀ (pi_ne C hπ h0 (j + 1)) (mul_left_cancel₀ p_ne this)))
  · intro i i'
    obtain ⟨s, ms, es⟩ := hσ (ζ ^ i.val) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
    obtain ⟨t, mt, et⟩ := hσ (ζ ^ i'.val) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
    have m : t * s⁻¹ ∈ (E ⊔ RamifiedTowerField C π j).fixingSubgroup := mul_mem mt (inv_mem ms)
    refine ⟨_, m, ?_⟩
    have fb : (t * s⁻¹) b = b := (IntermediateField.mem_fixingSubgroup_iff _ _).1 m _
      ((le_sup_right : _ ≤ E ⊔ RamifiedTowerField C π j) (beta_mem C w hπ h0 j j1))
    have fz : (t * s⁻¹) (ζ ^ i.val * π (j + 1)) = ζ ^ i'.val * π (j + 1) := by
      rw [← es, ← AlgEquiv.mul_apply, mul_assoc, inv_mul_cancel, mul_one, et]
    simp only [hx, map_pow, map_mul, map_add, map_one, map_natCast, fb]
    rw [← map_pow, ← map_mul, fz]

end ArtinAllFieldsProofs.TowerPoint₂
