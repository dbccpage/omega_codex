import Gln.GaussianModel.ArthurParameters.Ramified.AffineWeylProductFactor
import Gln.GaussianModel.ArthurParameters.Satake.AmpleWeights

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Matrix Filter Satake
open Soergel (simple exists_isKazhdanLusztigElement IsTwisted)
variable {ι ι₁ R : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [CommRing R] {C : Cartan ι} {C₁ : Cartan ι₁} (w y : C.AffWeyl)

def flat (s : C.Node) : Module.End R (C.AffWeyl → R) := 1 + .funLeft R R (· * s.refl)

@[simp] theorem flat_apply (s) (φ : _ → R) : flat s φ y = φ y + φ (y * s.refl) := rfl

theorem isHecke_flat : IsHecke (LaurentPolynomial.eval₂ (Int.castRingHom R) 1) flat fun w : C.AffWeyl => LinearMap.funLeft R R (· * w) :=
  ⟨fun s => LinearMap.ext fun φ => by ext; simp [mul_assoc]; ring, LinearMap.ext fun φ => by ext; simp, fun _ => LinearMap.ext fun φ => by ext; simp [mul_assoc]⟩

def mass : C.AffWeyl →₀ ℤ := Finsupp.linearCombination ℤ (fun u : List C.Node => ∑ ε : Satake.Sub u, .single (walk u ε.1) 1) (exists_isKazhdanLusztigElement w).choose

theorem word_flat (u : List C.Node) (φ : _ → R) : (u.map flat).prod φ y = ∑ ε : Sub u, φ (y * walk u ε.1) := by
  induction u generalizing y <;> simp [Sub.sum_cons, mul_assoc, *]

theorem kl_flat (φ : _ → R) : kl (flat (R := R)) w φ y = (mass w).sum fun z m => m * φ (y * z) := by
  simp only [← zsmul_eq_mul, ← Finsupp.linearCombination_apply, kl, mass]
  induction (exists_isKazhdanLusztigElement w).choose using Finsupp.induction_linear <;> simp_all [word_flat]

def total : (C.AffWeyl → R) →ₗ[R] R := .proj 1 ∘ₗ kl (flat (R := R)) w

theorem total_eq (φ : _ → R) : total w φ = (mass w).sum fun z m => m * φ z := (kl_flat ..).trans (by simp)

theorem total_trace (φ : _ → Frac ι) : ∑ ε, φ (walk (simple w).D ε.1) * (simple w).x ε ε = total w φ ∧
    ∑ ε, φ (walk (simple w).D.reverse ε.1) * Satake.dual (simple w).x ε ε = total w⁻¹ φ := by
  have t : IsTwisted 1 fun u a => ∑ ε, φ (walk u ε.1) * a ε ε := ⟨by simp [mul_add, Finset.sum_add_distrib], fun {_ _ _ a b} p _ => by
    simp only [_root_.one_zpow, one_smul, mul_apply, Finset.mul_sum]
    exact Finset.sum_comm.trans (by congr! 2 with i _ j; simp only [← wordOf_endpoint]; linear_combination b i j * p.keeps.swap φ j i)⟩
  have k := (exists_isKazhdanLusztigElement w).choose_spec
  rw [k.trace one_ne_zero t, k.trace_dual one_ne_zero t, total, total, isHecke_flat.kl_eq (isKazhdanLusztigElement_rev k), kl, comb, rev, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, word_flat, -List.map_reverse, Algebra.smul_def]

theorem const_of_mem {u : List C.Node} {v} (m : v ∈ (H u).L 0) : ∃ c : ℂ, v = fun _ => c • 1 := by
  induction u with
  | nil => exact (forms_zero (word_forms m default)).imp fun _ e => funext (Unique.forall_iff.2 e)
  | cons s u ih =>
    refine (ih (mem_cons.1 m).1).imp fun c e => funext (Sub.cons.surjective.forall.2 fun | (false, x) => congrFun e x | (true, x) => ?_)
    simpa [congrFun e x, sub_eq_zero, ← inv_smul_eq_iff, eq_comm (a := v _)] using forms_neg (word_forms (mem_cons.1 m).2 x)

theorem mass_pos : 0 ≤ mass w y ∧ ((∃ ε : Sub (simple w).D, walk (simple w).D ε.1 = y) → 0 < mass w y) := by
  classical
  have X := (simple w).primitive
  let P : Mat (simple w).D (simple w).D := diagonal fun ε => (Pi.single y 1 : _ → Frac ι) (walk (simple w).D ε.1)
  have idem : IsIdempotentElem (P * (simple w).x) := .mul_of_commute (Matrix.ext fun i j => by simpa [P, wordOf_endpoint, mul_comm] using X.hom.keeps.swap (Pi.single y 1) i j)
    (by simp +contextual [IsIdempotentElem, P, Pi.single_apply]) X.idem
  have e : mass w y = Module.finrank (Frac ι) (toLinAlgEquiv' (P * (simple w).x)).range := Int.cast_injective (α := Frac ι) <| by
    rw [Int.cast_natCast, ← (trace_toLin'_eq _).symm.trans (LinearMap.IsIdempotentElem.isProj_range _ (idem.map toLinAlgEquiv')).trace]
    simp only [trace, diag, P, diagonal_mul, (total_trace w (Pi.single y 1)).1, total_eq]; simp +contextual [Pi.single_apply]
  refine ⟨by omega, fun ⟨ε, k⟩ => e ▸ Nat.cast_pos.2 (Nat.pos_of_ne_zero fun z => ?_)⟩
  obtain ⟨c, f⟩ := const_of_mem (X.hom.maps (const_mem_word one_mem_forms _))
  obtain rfl : c = 0 := by
    simpa [← mulVec_mulVec, f, P, mulVec_diagonal, k, -map_mul] using congr($(LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z)) (fun _ => 1) ε)
  suffices ∀ ε ≠ Soergel.top _, (simple w).x (Soergel.top _) ε = 0 by
    simpa [mulVec, dotProduct, Fintype.sum_eq_single _ this, (simple w).top] using congrFun f (Soergel.top _)
  refine fun ε ne => by_contra fun k => ?_
  have le (u : List C.Node) (ε : Sub u) : (walk (C := C) u ε.1).length ≤ ε.1.count true := Sub.induction (by simp) (fun s u b ε _ => by
    have := s.refl.length_mul_le (walk u ε.1); cases b <;> simp at this ⊢ <;> lia) u ε
  have top (u) : walk (C := C) u (Soergel.top u).1 = (u.map Node.refl).prod := by induction u <;> simp_all [Soergel.top, List.replicate_succ]
  have := le _ ε
  rw [walk, ← wordOf_endpoint, ← X.hom.ep _ _ k, wordOf_endpoint, ← walk, top, (simple w).prod, ← (simple w).length, ← ε.2] at this
  exact ne (Sub.ext (List.eq_replicate_iff.2 ⟨ε.2, fun b m => (List.count_eq_length.1 (this.antisymm' List.count_le_length) b m).symm⟩))

theorem mass_ends : 0 < mass w 1 ∧ 0 < mass w w := by
  have (u : List C.Node) : walk u (.replicate u.length false) = 1 ∧ walk u (.replicate u.length true) = (u.map Node.refl).prod := by induction u <;> simp_all [List.replicate_succ]
  exact ⟨(mass_pos w 1).2 ⟨⟨_, by simp⟩, (this _).1⟩, (mass_pos w w).2 ⟨Soergel.top _, (this _).2.trans (simple w).prod⟩⟩

def signed : (C.AffWeyl → ℝ) →ₗ[ℝ] ℝ := total w ∘ₗ .mulLeft ℝ ((-1) ^ ·.length)

theorem signed_eq (φ) : signed w φ = ∑ z ∈ (mass w).support, mass w z * ((-1) ^ z.length * φ z) := total_eq ..

theorem value_moment {φ : Pol ι →ₐ[ℂ] ℂ} {l} {e : _ → ℝ} (h : ∀ y, HasValue φ (l y) (e y)) (j) :
    HasValue φ (moment l (simple w).x j) (signed w (e ^ j)) ∧ HasValue φ (moment l (Satake.dual (simple w).x) j) (signed w⁻¹ (e ^ j)) := by
  have (w : _) : HasValue φ (total w fun y => (-1) ^ y.length * l y ^ j) (signed w (e ^ j)) := by
    rw [total_eq, signed_eq, Complex.ofReal_sum]
    exact .sum _ fun y _ => by simpa [Algebra.smul_def] using (((h y).pow j).smul ((-1) ^ y.length)).smul (mass w y)
  simp [moment, sign_eq, total_trace w fun y => (-1) ^ y.length * l y ^ j, this]

structure IsHeight (a : C.Node → ℝ) (ξ : C.AffRoot → ℝ) (e : C.AffWeyl → ℝ) : Prop where
  one : e 1 = 0
  step (y : C.AffWeyl) (s : C.Node) : e (y * s.refl) = e y + a s * ξ (y • s.aff)

variable {w} in
theorem eventually_signed {e : _ → ℝ} {j : ℕ} (ne : signed w (e ^ j) ≠ 0) (f) : ∀ᶠ t : ℕ in atTop, signed w ((e + (t : ℝ) • f) ^ j) ≠ 0 := by
  let P : Polynomial ℝ := ∑ z ∈ (mass w).support, .C (mass w z : ℝ) * ((-1) ^ z.length * (.C (e z) + .X * .C (f z)) ^ j)
  have val (t : ℝ) : signed w ((e + t • f) ^ j) = P.eval t := by simp [signed_eq, P, Polynomial.eval_finsetSum, mul_comm t]
  simpa only [val] using! (tendsto_natCast_atTop_atTop.mono_right atTop_le_cofinite).eventually
    (P.finite_setOfPred_isRoot fun z => ne (by simpa [z] using val 0)).eventually_cofinite_notMem

theorem eventually_order {a : C.Node → ℝ} {P ν : ι → ℤ} (pos : ∀ i, 0 < P i) (dom : ∀ i, 0 < C.A i ⬝ᵥ ν) {f g} (hf : IsHeight a (fun x => (x.root.wt ⬝ᵥ ν : ℤ)) f)
    (hg : IsHeight a (·.level) g) : ∀ᶠ N : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ e, IsHeight (fun s => r * a s + (P ⬝ᵥ s.aff.root.co : ℤ)) (fun x => N * x.level + (x.root.wt ⬝ᵥ ν : ℤ)) e →
      ∃ j ≤ Fintype.card C.Weyl, signed w (e ^ j) ≠ 0 := by
  classical
  let h (u : C.Weyl) : ℝ := P ⬝ᵥ ν - u.wt P ⬝ᵥ ν
  have low {u} (z : h u = 0) : u = 1 := by
    have le := IsDominant.co_le u⁻¹ fun i => (dom i).le
    have := (Finset.sum_eq_sum_iff_of_le fun i _ => mul_le_mul_of_nonneg_left (le i) (pos i).le).1 ((Weyl.wt_dot ..).symm.trans (Int.cast_injective (sub_eq_zero.1 z)).symm)
    replace this : u⁻¹.co ν = ν := funext fun i => mul_left_cancel₀ (pos i).ne' (this i (Finset.mem_univ _))
    exact u.eq_one_of_pos fun i => by_contra fun no => (dom i).not_ge (by simpa [Weyl.wt_dot, this] using IsDominant.nonneg (dom · |>.le) (Root.neg_pos.2 no).mem_cone)
  obtain ⟨j, m, ne⟩ : ∃ j ≤ Fintype.card C.Weyl, signed w ((h ·.lin) ^ j) ≠ 0 := by
    let Q : Polynomial ℝ := ∏ u ∈ {1}ᶜ, (.X - .C (h u))
    have deg : Q.natDegree < Fintype.card C.Weyl + 1 := Nat.lt_succ_of_le ((Polynomial.natDegree_finsetProd_X_sub_C_eq_card ..).trans_le (Finset.card_le_univ _))
    have val (z : C.AffWeyl) : (-1) ^ z.length * Q.eval (h z.lin) = Q.eval 0 * if z.lin = 1 then 1 else 0 := by
      split_ifs with e; swap; simp [Q, Polynomial.eval_prod, Finset.prod_eq_zero (i := z.lin), e]
      have (z : C.AffWeyl) : (-1 : ℝ) ^ z.length = sgn z.lin := AffWeyl.induction (by simp) (fun _ _ p h => by simp [AffWeyl.length_up p, pow_succ, h, sgn_mul]) z
      simp [this, e, h]
    by_contra! all
    have : signed w (∑ j ∈ .range (Fintype.card C.Weyl + 1), Q.coeff j • (h ·.lin) ^ j) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun j m => by rw [map_smul, all j (Finset.mem_range_succ_iff.1 m), smul_zero]
    simp only [signed_eq, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, ← Polynomial.eval_eq_sum_range' deg, val, mul_left_comm _ (Q.eval 0), ← Finset.mul_sum] at this
    refine mul_ne_zero ?_ (Finset.sum_pos' (fun z _ => mul_nonneg (mod_cast (mass_pos w z).1) (by positivity)) ⟨1, by simp [(mass_ends w).1, (mass_ends w).1.ne']⟩).ne' this
    simpa [Q, Polynomial.eval_prod, Finset.prod_eq_zero_iff] using fun _ => mt low
  filter_upwards [eventually_signed ne fun y => -(y.lin.wt P ⬝ᵥ y.shift : ℤ)] with N ne
  filter_upwards [eventually_signed ne (f + (N : ℝ) • g)] with r ne e k
  refine ⟨j, m, ?_⟩
  convert ne using 3
  refine funext (AffWeyl.induction (by simp [k.one, hf.one, hg.one, h]) fun y s _ ih => ?_)
  simp [k.step, hf.step, hg.step, ih, h, Root.refl_wt, -zsmul_eq_mul]; ring

theorem exists_positive (S : Parts C C₁ C₁) {w : C₁.AffWeyl} {e f : _ → ℝ} (add : ∀ y z, f (S.aff y * S.symm.aff z) = e y + e z) {n} (h : ∃ j ≤ n, signed w (e ^ j) ≠ 0) :
    ∃ N ≤ n, (∀ j < 2 * N, signed (S.aff w * S.symm.aff w) (f ^ j) = 0) ∧ 0 < signed (S.aff w * S.symm.aff w) (f ^ (2 * N)) := by
  classical
  have move (S : Parts C C₁ C₁) (φ : _ → ℝ) (g) : kl (flat (R := ℝ) ∘ S.node) w φ g = total w (φ <| g * S.aff ·) := by
    simpa using! congrFun (map_comb (B := flat ∘ S.node) (B' := flat) (.funLeft ℝ ℝ (g * S.aff ·)) (fun s φ => by ext; simp [Node.refl, mul_assoc]) (exists_isKazhdanLusztigElement w).choose φ) 1
  have sum (j) : signed (S.aff w * S.symm.aff w) (f ^ j) = ∑ i ∈ .range (j + 1), signed w (e ^ i) * signed w (e ^ (j - i)) * j.choose i := by
    refine congr($(S.kl_mul (isHecke_flat (R := ℝ))) _ 1).trans ?_
    simp only [Module.End.mul_apply, move, total_eq, Finsupp.sum, signed_eq, one_mul, LinearMap.mulLeft_apply, Pi.mul_apply, Pi.pow_apply, add, add_pow, S.length_eq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_comm (s := Finset.range _)]
    congr! 3; ring
  obtain ⟨le, ne⟩ := Nat.find_spec h
  have zero {i} (l : i < Nat.find h) : signed w (e ^ i) = 0 := by_contra fun ne => Nat.find_min h l ⟨by omega, ne⟩
  have term {i j} (l : i < Nat.find h ∨ j - i < Nat.find h) : signed w (e ^ i) * signed w (e ^ (j - i)) * j.choose i = 0 := by obtain l | l := l <;> simp [zero l]
  refine ⟨_, le, fun j l => (sum j).trans (Finset.sum_eq_zero fun i _ => term (by omega)), ?_⟩
  rw [sum, Finset.sum_eq_single_of_mem (Nat.find h) (Finset.mem_range.2 (by omega)) fun i m _ => term (by rw [Finset.mem_range] at m; omega), show 2 * Nat.find h - Nat.find h = Nat.find h by omega]
  exact mul_pos (mul_self_pos.2 ne) (mod_cast Nat.choose_pos (by omega))

end ArthurParameters.Ramified
