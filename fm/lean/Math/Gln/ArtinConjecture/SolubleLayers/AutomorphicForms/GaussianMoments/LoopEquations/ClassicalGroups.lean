import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.GaussianMoments.LoopEquations.SchwingerDyson
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.GaussianMoments.LoopEquations.Stein

noncomputable section
open MeasureTheory Finset NormedSpace Matrix ArtinGalois.AW
open MvPolynomial (aeval)

namespace ArtinSoluble.X.Mom
variable {n : ℕ} {sp : Prop}

abbrev Mat (n : ℕ) := Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ

theorem mem_specialUnitary_iff (h : sp) {g : OddUnitaryGroup n} : g ∈ grp n sp ↔ g.1.det = 1 := (if_pos h).to_iff

theorem mem_symplectic_iff (h : ¬ sp) {g : OddUnitaryGroup n} : g ∈ grp n sp ↔ g.1ᵀ * DegenerateAlternatingMatrix n * g.1 = DegenerateAlternatingMatrix n ∧ g.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := (if_neg h).to_iff

scoped instance instBorelSpaceSubtypeMatrixFinHAddNatHMulOfNatComplexMemSubmonoidUNSubgroupGrp : BorelSpace (grp n sp) := ⟨rfl⟩

scoped instance instCompactSpaceSubtypeMatrixFinHAddNatHMulOfNatComplexMemSubmonoidUN : CompactSpace (OddUnitaryGroup n) := isCompact_iff_compactSpace.1 <| (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset
  (isClosed_unitary (R := Mat n)) fun _ h i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary h i j)

scoped instance instCompactSpaceSubtypeMatrixFinHAddNatHMulOfNatComplexMemSubmonoidUNSubgroupGrp : CompactSpace (grp n sp) := isCompact_iff_compactSpace.1 <| IsClosed.isCompact (s := {g | g ∈ grp n sp}) <| by
  by_cases h : sp
  · simp only [mem_specialUnitary_iff h]; exact isClosed_eq (by fun_prop) continuous_const
  · simp only [mem_symplectic_iff h]; exact .and (isClosed_eq (by fun_prop) continuous_const) (isClosed_eq (by fun_prop) continuous_const)

theorem exp_cancel (a : Mat n) : exp (-a) * exp a = 1 := by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl a).neg_left]; simp

theorem exp_unitary {a : Mat n} (h : star a = -a) : exp a ∈ OddUnitaryGroup n := by rw [mem_unitaryGroup_iff', star_exp, h, exp_cancel]

theorem exp_semi {x a b : Mat n} (h : x * a = b * x) : x * exp a = exp b * x := open scoped Matrix.Norms.Operator in SemiconjBy.exp_right h

theorem det_exp {a : Mat n} (h : star a = -a) : (exp a).det = exp a.trace := by
  obtain ⟨u, d, rfl⟩ : ∃ (u : (Mat n)ˣ) (d : _ → ℂ), a = u.1 * diagonal d * u⁻¹.1 := by
    have k : (Complex.I • a).IsHermitian := show star _ = _ by simp [h]
    obtain ⟨u, d, e⟩ : ∃ (u : (Mat n)ˣ) (d : _ → ℂ), Complex.I • a = u.1 * diagonal d * u⁻¹.1 := ⟨Unitary.toUnits k.eigenvectorUnitary, _, k.spectral_theorem⟩
    exact ⟨u, Complex.I⁻¹ • d, by rw [diagonal_smul, Matrix.mul_smul, smul_mul, ← e, inv_smul_smul₀ Complex.I_ne_zero]⟩
  rw [Matrix.exp_units_conj, det_units_conj, trace_units_conj, exp_diagonal]; simp [exp_sum]

theorem entry (A B : Mat n) (a b i j) : (A * (single a b 1 : Mat n) * B) i j = A i a * B b j := by simp [Matrix.mul_apply, single_apply, ite_and]

theorem sum_entry (A B : Mat n) : ∑ a, ∑ b, (A * (single a b 1 : Mat n) * B) a b = A.trace * B.trace := by simp [entry, trace, sum_mul_sum]

theorem sum_entry' (A B : Mat n) : ∑ a, ∑ b, (A * (single b a 1 : Mat n) * B) a b = (A * Bᵀ).trace := by simp only [entry]; rfl

def sc (ζ : Circle) : OddUnitaryGroup n := ⟨(ζ : ℂ) • 1, by simp [mem_unitaryGroup_iff, smul_smul, ← Circle.coe_inv_eq_conj]⟩

def tw (ζ : Circle) : C(grp n sp, (Mat n)ˣ) := ⟨fun h => Unitary.toUnits (sc ζ * h.1),
  have c : Continuous fun h : grp n sp => sc ζ * h.1 := by fun_prop
  Units.continuous_iff.2 ⟨by exact c.subtype_val, by exact c.inv.subtype_val⟩⟩

theorem tw_val (ζ) (h : grp n sp) : (tw ζ h).1 = (ζ : ℂ) • h.1.1 := smul_one_mul (ζ : ℂ) h.1.1

theorem tw_neg (ζ) (h : grp n sp) (j : ℤ) : (tw ζ h ^ (-j)).1 = star (tw ζ h ^ j).1 := by
  rw [_root_.zpow_neg, tw, ContinuousMap.coe_mk, ← map_zpow]; rfl

theorem tw_zpow (ζ) (h : grp n sp) (j : ℤ) : (tw ζ h ^ j).1 = (ζ : ℂ) ^ j • (h ^ j).1.1 := by
  have e (k : ℕ) : (tw ζ h ^ (k : ℤ)).1 = (ζ : ℂ) ^ (k : ℤ) • (h ^ (k : ℤ)).1.1 := by simp [tw_val, smul_pow]
  obtain ⟨k, rfl | rfl⟩ := j.eq_nat_or_neg
  · exact e k
  · rw [tw_neg, e]; simp [← Circle.coe_inv_eq_conj]

def tr (s : ℕ) (ζ : Circle) (j : ℤ) : C(grp n sp, ℂ) := ⟨fun h => (tw ζ h ^ j).1.trace - s * (j % 2 : ℤ), by fun_prop⟩

theorem tr_apply (s ζ j) (h : grp n sp) : tr s ζ j h = (tw ζ h ^ j).1.trace - s * (j % 2 : ℤ) := rfl

theorem tr_neg (s ζ j) (h : grp n sp) : tr s ζ (-j) h = starRingEnd ℂ (tr s ζ j h) := by
  rw [tr_apply, tw_neg, star_eq_conjTranspose, trace_conjTranspose]; simp [tr_apply]

variable (μ : Measure (grp n sp)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem stein_of {s ζ} (hs : s ≤ 1)
    (H : ∀ {k w : ℕ} {M}, k ≠ 0 → Mon w M → k + w ≤ n → mean μ (aeval (tr s ζ) (split s k * M + virasoroOrVirtualTraces s k M)) = 0) :
    Stein s n ((mean μ).1 ∘ₗ (aeval (tr s ζ)).toLinearMap) := by
  refine @Loop.stein _ _ _ ⟨fun P => ?_, fun P => ?_, H⟩ hs
  · simp [mean_apply, tr_apply, integral_const_mul]
  have e (h : grp n sp) : (aeval (tr s ζ) (cj P) : C(grp n sp, ℂ)) h = starRingEnd ℂ ((aeval (tr s ζ) P : C(grp n sp, ℂ)) h) := by
    clear H; induction P using MvPolynomial.induction_on <;> simp [*, tr_neg]
  simp [mean_apply, e, integral_conj]

theorem charge (hs : sp) (ζ) {w M} (h : Mon w M) (le : w ≤ n) : mean μ (aeval (tr 0 ζ) (virasoroOrVirtualTraces 0 0 M)) = 0 := by
  obtain ⟨z, prim⟩ : ∃ z : Circle, IsPrimitiveRoot (z : ℂ) (2 * n + 1) :=
    have k := Complex.isPrimitiveRoot_exp (2 * n + 1) (by omega)
    ⟨⟨_, mem_sphere_zero_iff_norm.2 (k.norm'_eq_one (by omega))⟩, k⟩
  obtain ⟨g, hg⟩ : ∃ g : grp n sp, ∀ h, tw ζ (g * h) = tw (ζ * z) h :=
    ⟨⟨sc z, (mem_specialUnitary_iff hs).2 (by simp [sc, prim.1])⟩, fun h => Units.ext (by simp [tw_val, sc, smul_smul])⟩
  obtain ⟨c, lt, v, e⟩ : ∃ c : ℤ, c.natAbs ≤ w ∧ virasoroOrVirtualTraces 0 0 M = c • M ∧
      ∀ h, (aeval (tr 0 ζ) M : C(grp n sp, ℂ)) (g * h) = (z : ℂ) ^ c * (aeval (tr 0 ζ) M : C(grp n sp, ℂ)) h := by
    clear le
    induction h with
    | one => exact ⟨0, by simp⟩
    | mul j _ _ ih =>
      obtain ⟨c, lt, v, e⟩ := ih
      refine ⟨j + c, by omega, by simp [v]; ring, fun h => ?_⟩
      simp only [map_mul, MvPolynomial.aeval_X, ContinuousMap.mul_apply, e, tr_apply, hg, tw_zpow]
      simp [zpow_add₀, mul_zpow]; ring
  rw [v, map_zsmul, map_zsmul, smul_eq_zero, mean_apply]
  have := integral_mul_left_eq_self (μ := μ) (aeval (tr 0 ζ) M : C(grp n sp, ℂ)) g
  simp only [e, integral_const_mul, mul_left_eq_self₀, prim.zpow_eq_one_iff_dvd] at this
  exact this.imp_left fun d => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)

theorem stein_specialUnitary (hs : sp) (ζ) : Stein 0 n ((mean μ).1 ∘ₗ (aeval (tr 0 ζ)).toLinearMap) := stein_of μ zero_le_one fun {k w M} k0 m le => by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c * (2 * n + 1) = 1 := ⟨_, inv_mul_cancel₀ (by norm_cast)⟩
  obtain ⟨π, hπ⟩ : ∃ π : Mat n →ₗ[ℂ] Mat n, ∀ a, π a = a - a.trace • c • 1 := ⟨.id - (traceLinearMap _ ℂ ℂ).smulRight (c • 1), fun _ => rfl⟩
  have a := loop_matrix μ (tw ζ) π (fun a h => ?_) (tr 0 ζ) (fun _ => ⟨_, fun _ => sub_eq_add_neg _ _⟩) k
    (virasoroOrVirtualTraces 0 k - (c • .X k : Pol) • virasoroOrVirtualTraces 0 0) (fun j h => ?_) (split 0 k - ∑ _l ∈ range k, (c • .X k : Pol)) (fun h => ?_) M
  · have b := congr($a + c • $(charge μ hs ζ (m.mul k (by omega)) le))
    simp only [← map_smul (mean μ), ← map_smul (aeval (R := ℂ) (tr (n := n) (sp := sp) 0 ζ)), ← map_add, smul_zero, add_zero] at b
    rw [← b]; congr 2
    simp [MvPolynomial.smul_eq_C_mul]; ring
  · have t : star a.trace = -a.trace := (trace_conjTranspose a).symm.trans ((congrArg trace h).trans (trace_neg a))
    refine ⟨⟨⟨_, exp_unitary (a := π a) ?s⟩, (mem_specialUnitary_iff hs).2 ((det_exp ?s).trans (by simp [hπ, hc]))⟩, by simp [tw_val]⟩
    simp only [hπ, star_sub, star_smul, t, h, star_one, show star c = c by simp [eq_inv_of_mul_eq_one_left hc]]; module
  · simp [hπ, tr_apply, _root_.zpow_add, sub_mul]; ring
  rw [split, ← sum_sub_distrib, map_sum, ContinuousMap.sum_apply]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (mem_range.1 hl).le
  have t (a b) : (single a b 1 : Mat n).trace = if a = b then 1 else 0 := by split_ifs with e <;> simp [e]
  rw [show κ 0 _ _ = 0 by rw [κ, if_neg (by omega), ite_self]]
  simp only [hπ, mul_sub, sub_mul, Matrix.sub_apply, sum_sub_distrib, sum_entry, Matrix.mul_smul, smul_mul, Matrix.smul_apply]
  simp [t, tr_apply, _root_.zpow_add, -Matrix.coe_units_zpow]; exact mul_sum ..

def par (j : ℤ) : ℂ := 1 - (j % 2 : ℤ)

theorem par_congr {i j : ℤ} (h : i % 2 = j % 2) : par i = par j := by rw [par, h, par]

theorem fold {f : ℤ → ℂ} (h : ∀ j, f (-j) = f j) : ∀ k : ℕ,
    ∑ l ∈ range k, f (l - (k - l)) = ∑ l ∈ range k, f l * par (k - l) + ∑ l ∈ range k, par l * f (k - l)
  | 0 => by simp
  | 1 => by simp [par, h]
  | k + 2 => by
    rw [sum_range_succ', sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ']
    push_cast
    simp only [fun l : ℤ => show l + 1 - (k + 2 - (l + 1)) = l - (k - l) by ring, fun l : ℤ => show k + 2 - (l + 1 + 1) = k - l by ring,
      fun l => @par_congr (k + 2 - l) (k - l) (by omega), fun l => @par_congr (l + 1 + 1) l (by omega), fold h k, zero_sub, h]
    simp [par]; ring

theorem sum_split_symplectic {f : ℤ → ℂ} (h : ∀ j, f (-j) = f j) (k : ℕ) :
    ∑ l ∈ range k, ((f l + par l) * (f (k - l) + par (k - l)) - l * κ 1 (-l) (k - l)) = ∑ l ∈ range k, (f l * f (k - l) + f (l - (k - l))) := by
  have a := fold (f := par) (fun _ => par_congr (by omega)) k
  simp only [fun l => @par_congr (l - (k - l)) k (by omega), sum_const, card_range, nsmul_eq_mul] at a
  have b : 2 * ∑ l ∈ range k, l * κ 1 (-l) (k - l) = k * (1 - k % 2) := by
    rw [sum_eq_single (k / 2)] <;> rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp only [κ, mem_range, e] <;> intros <;> split_ifs <;> omega
  replace b := congr(($b : ℂ))
  rw [Nat.cast_mul k, Nat.cast_sub (by omega)] at b
  rw [show par k = 1 - (k % 2 : ℕ) by rw [par]; norm_cast] at a
  push_cast at b
  simp only [mul_add, add_mul, sum_add_distrib, sum_sub_distrib]
  linear_combination -fold h k - (a + b) / 2

theorem J_t : (DegenerateAlternatingMatrix n)ᵀ = -DegenerateAlternatingMatrix n := by
  ext i j; simp only [DegenerateAlternatingMatrix, transpose_apply, Matrix.neg_apply, of_apply]; split_ifs <;> first | omega | simp

theorem J_star : star (DegenerateAlternatingMatrix n) = -DegenerateAlternatingMatrix n := by
  rw [← J_t]; ext i j; simp only [DegenerateAlternatingMatrix, transpose_apply, star_apply, of_apply]; split_ifs <;> simp

theorem J_sq : DegenerateAlternatingMatrix n * DegenerateAlternatingMatrix n = single 0 0 1 - 1 := by
  ext i j
  have v : i.1 = 0 ∨ i.1 + (-i).1 = 2 * n + 1 := by rw [Fin.val_neg]; split_ifs with h; exacts [by simp [h], by omega]
  generalize -i = k at v
  rw [Matrix.mul_apply, Fintype.sum_eq_single k fun l h => mul_eq_zero_of_left (show DegenerateAlternatingMatrix n i l = 0 from if_neg (by omega)) _]
  simp only [DegenerateAlternatingMatrix, of_apply, Matrix.sub_apply, one_apply, single_apply, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | omega | simp

theorem fix_iff {a : Mat n} : a *ᵥ Pi.single 0 1 = Pi.single 0 1 ↔ a * single 0 0 1 = (single 0 0 1 : Mat n) := by
  rw [single_eq_single_vecMulVec_single, mul_vecMulVec]
  exact ⟨fun h => by rw [h], fun h => funext fun i => by simpa [vecMulVec_apply] using congrFun₂ h i 0⟩

theorem stein_symplectic (hs : ¬ sp) : Stein 1 n ((mean μ).1 ∘ₗ (aeval (tr 1 1)).toLinearMap) := stein_of μ le_rfl fun {k _ M} _ _ _ => by
  obtain ⟨P, hP⟩ : ∃ P : Mat n, P = 1 - single 0 0 1 := ⟨_, rfl⟩
  have Je : DegenerateAlternatingMatrix n * (single 0 0 1 : Mat n) = 0 := by ext i j; simp [Matrix.mul_apply, single_apply, ite_and, DegenerateAlternatingMatrix, i.2.ne]
  have Pe : P * (single 0 0 1 : Mat n) = 0 := by simp [hP, sub_mul]
  have PP : P * P = P := by simp [hP, sub_mul, mul_sub]
  have Pt : Pᵀ = P := by simp [hP]
  have Ps : star P = P := by simp [hP, star_eq_conjTranspose]
  have JJ : DegenerateAlternatingMatrix n * DegenerateAlternatingMatrix n = -P := by rw [hP, J_sq, neg_sub]
  have JP : DegenerateAlternatingMatrix n * P = DegenerateAlternatingMatrix n := by simp [hP, mul_sub, Je]
  have PJ : P * DegenerateAlternatingMatrix n = DegenerateAlternatingMatrix n := by simpa [Pt, J_t] using congrArg transpose JP
  obtain ⟨π, hπ⟩ : ∃ π : Mat n →ₗ[ℂ] Mat n, ∀ a, π a = P * a * P + DegenerateAlternatingMatrix n * aᵀ * DegenerateAlternatingMatrix n :=
    ⟨.mulLeftRight ℂ (P, P) + .mulLeftRight ℂ (DegenerateAlternatingMatrix n, DegenerateAlternatingMatrix n) ∘ₗ (transposeLinearEquiv _ _ ℂ ℂ).1, fun _ => rfl⟩
  have mul (g h : grp n sp) : g.1.1 * h.1.1 = (g * h).1.1 := rfl
  have gP (g : grp n sp) : g.1.1 * P = g.1.1 - single 0 0 1 := by rw [hP, mul_sub, mul_one, fix_iff.1 ((mem_symplectic_iff hs).1 g.2).2]
  have Pg (g : grp n sp) : g.1.1 * P = P * g.1.1 := by
    have := congrArg star (gP g⁻¹)
    rw [StarMul.star_mul, Ps] at this
    simpa [gP, star_eq_conjTranspose] using this.symm
  have Jg (g : grp n sp) : DegenerateAlternatingMatrix n * g.1.1ᵀ * DegenerateAlternatingMatrix n = -(P * g⁻¹.1.1) := by
    simpa [mul_assoc, JJ] using congr(DegenerateAlternatingMatrix n * $(((mem_symplectic_iff hs).1 g.2).1) * g⁻¹.1.1)
  obtain ⟨f, hf⟩ : ∃ f : grp n sp → ℤ → ℂ, ∀ (h : grp n sp) (j : ℤ), (P * (h ^ j).1.1).trace = f h j := ⟨_, fun _ _ => rfl⟩
  have ev (h j) : f h (-j) = f h j := by
    rw [← hf, ← hf, _root_.zpow_neg, ← neg_inj, ← trace_neg, ← Jg, trace_mul_cycle, JJ, ← trace_transpose_mul]; simp [Pt]
  have z (h : grp n sp) (j : ℤ) : (tw 1 h ^ j).1 = (h ^ j).1.1 := by rw [tw_zpow]; simp
  have z' (h : grp n sp) (j : ℕ) : (tw 1 h).1 ^ j = (h ^ (j : ℤ)).1.1 := by rw [← z]; simp
  have q (h j) : tr 1 1 j h = f h j + par j := by rw [tr_apply, z, ← hf, ← Pg, gP]; simp [par]
  refine loop_matrix μ (tw 1) π (fun a h => ?_) (tr 1 1) (fun _ => ⟨_, fun _ => sub_eq_add_neg _ _⟩) k _ (fun j h => ?_) _ (fun h => ?_) M
  · refine ⟨⟨⟨_, exp_unitary (a := π a) ?_⟩, (mem_symplectic_iff hs).2 ⟨?_, fix_iff.2 ?_⟩⟩, by simp [tw_val]⟩
    · simp [hπ, Ps, J_star, h, show star aᵀ = -aᵀ from congrArg transpose h, mul_assoc, add_comm]
    · dsimp only
      rw [← exp_transpose, ← exp_semi (a := -π a), mul_assoc, exp_cancel, mul_one]
      simp only [hπ, mul_neg, mul_add, ← mul_assoc, JJ, JP]
      simp [Pt, J_t, add_mul, mul_assoc, PJ, JJ]
    · dsimp only
      rw [← exp_semi (a := 0)] <;> simp [hπ, add_mul, mul_assoc, Pe, Je]
  · rw [z, z', hπ, Jg, mul_assoc P, Pg, ← mul_assoc P, PP]
    simp only [add_mul, neg_mul, mul_assoc, mul, ← _root_.zpow_neg, ← _root_.zpow_add, trace_add, trace_neg, hf]
    rw [← ev h (-k + j), neg_add, neg_neg]
    simp [q, sub_eq_add_neg, @par_congr (k + -j) (k + j) (by omega), add_assoc]
  refine Eq.trans (by simp [split, q]) ((sum_split_symplectic (ev h) k).trans (sum_congr rfl fun l hl => ?_))
  have re (A B C D : Mat n) : A * (B * C * B) * D = A * B * C * (B * D) := by simp only [mul_assoc]
  simp only [hπ, mul_add, add_mul, re, transpose_single, Matrix.add_apply, sum_add_distrib, sum_entry, sum_entry', z', Pg, hf,
    Nat.cast_sub (mem_range.1 hl).le]
  rw [transpose_mul, J_t, mul_assoc, ← mul_assoc (DegenerateAlternatingMatrix n), mul_neg, Jg, neg_neg, ← mul_assoc, Pg, mul_assoc, mul, ← _root_.zpow_sub, hf]

end ArtinSoluble.X.Mom
