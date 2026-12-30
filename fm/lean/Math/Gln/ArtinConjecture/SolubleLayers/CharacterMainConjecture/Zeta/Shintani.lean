import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Cones

noncomputable section
namespace ArtinSoluble.C.Zeta
variable {n : ℕ}

def kuhn (m : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (i : Fin (n + 1)) (j : Fin n) : ℤ := m j + if (π.symm j).1 < i.1 then 1 else 0

def vertices (u : Fin n → Fin (n + 1) → ℝ) (c : (Fin n → ℤ) × Equiv.Perm (Fin n)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  .of fun i σ => Real.exp (∑ j, kuhn c.1 c.2 i j * u j σ)

namespace Cones
open Function Matrix Filter

abbrev ShintaniSimplexIndex (n : ℕ) := (Fin n → ℤ) × Equiv.Perm (Fin n)

theorem kuhn_apply (m : Fin n → ℤ) (π i k) : kuhn m π i (π k) = m (π k) + if k.1 < i.1 then 1 else 0 := by simp [kuhn]

theorem kuhn_injective (m : Fin n → ℤ) (π) : Injective (kuhn m π) := .of_lt_imp_ne fun i j h e => by
  simpa [kuhn_apply, h] using congrFun e (π ⟨i, by omega⟩)

theorem cycle (Θ : (Fin (n + 1) → Option (Fin n → ℤ)) → ℤ) (alt : ∀ v (π : Equiv.Perm _), Θ (v ∘ π) = π.sign * Θ v)
    (z : Θ (fun _ => none) = 0) : ∑ j, ∑ᶠ c : ShintaniSimplexIndex n, c.2.sign * Θ (update (some ∘ kuhn c.1 c.2) j none) = 0 := by
  rcases n with _ | n
  · have (v : Fin 1 → Option (Fin 0 → ℤ)) (j) : update v j none = fun _ => none := update_eq_const_of_subsingleton _ _ _
    simp [this, z]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ => ?_, zero_add, add_eq_zero_iff_neg_eq, ← finsum_neg_distrib]
  · let e : ShintaniSimplexIndex (n + 1) ≃ ShintaniSimplexIndex (n + 1) := ⟨fun c => (c.1 + Pi.single (c.2 0) 1, c.2 * finRotate _),
      fun c => (c.1 - Pi.single ((c.2 * (finRotate (n + 1))⁻¹ : Equiv.Perm _) 0) 1, c.2 * (finRotate _)⁻¹),
      fun c => by simp only [mul_inv_cancel_right, add_sub_cancel_right], fun c => by simp only [inv_mul_cancel_right, sub_add_cancel]⟩
    refine finsum_eq_of_bijective e e.bijective fun c => ?_
    have k (i : Fin (n + 1)) : kuhn (e c).1 (e c).2 i.castSucc = kuhn c.1 c.2 i.succ := funext <| (e c).2.surjective.forall.2 fun k => by
      rw [kuhn_apply]
      cases k using Fin.lastCases <;> simp [e, kuhn_apply, i.is_le]
    rw [show update (some ∘ kuhn (e c).1 (e c).2) (Fin.last n).succ none = update (some ∘ kuhn c.1 c.2) 0 none ∘ finRotate _ by
      ext1 i; cases i using Fin.lastCases <;> simp [k], alt]
    rcases neg_one_pow_eq_or ℤ n with s | s <;> simp [e, pow_succ, s]
  · rw [← CharZero.neg_eq_self_iff, ← finsum_neg_distrib]
    refine finsum_eq_of_bijective (fun c : ShintaniSimplexIndex (n + 1) => (c.1, c.2 * .swap j.castSucc j.succ)) (Involutive.bijective fun c => by simp) fun c => ?_
    rw [← neg_mul]
    refine congrArg₂ _ (by simp [j.castSucc_lt_succ.ne]) (congrArg Θ (update_eq_iff.2 ⟨by simp, fun i hi => ?_⟩))
    rw [update_of_ne hi]
    refine congrArg some (funext <| (c.2 * .swap j.castSucc j.succ).surjective.forall.2 fun k => ?_)
    rw [kuhn_apply, Equiv.Perm.mul_apply, kuhn_apply, Equiv.swap_apply_def]
    grind

variable {h : Fin (n + 1) → ℝ}

theorem move {F G : (Fin n → ℤ) → Fin (n + 1) → ℝ} {X} (g : Gen h X) (pos : ∀ x ∈ X, 0 < ∑ σ, x σ) (hF : ∀ m, F m ∈ X) (hG : ∀ m, G m ∈ X)
    (N : Finset (ShintaniSimplexIndex n)) (far : ∀ c ∉ N, ∀ v : _ → _, (∀ i, ∃ k, v i = F (kuhn c.1 c.2 k) ∨ v i = G (kuhn c.1 c.2 k)) → ¬ Cone h v) :
    ∑ c ∈ N, c.2.sign * ind h (F ∘ kuhn c.1 c.2) = ∑ c ∈ N, c.2.sign * ind h (G ∘ kuhn c.1 c.2) := by
  suffices ∀ A : Finset _, ∑ c ∈ N, c.2.sign * ind h (F ∘ kuhn c.1 c.2) = ∑ c ∈ N, c.2.sign * ind h (A.piecewise G F ∘ kuhn c.1 c.2) from
    (this (N.biUnion fun c => .image (kuhn c.1 c.2) .univ)).trans (Finset.sum_congr rfl fun c hc => congrArg (_ * ind h ·)
      (funext fun i => Finset.piecewise_eq_of_mem _ G F (Finset.mem_biUnion.2 ⟨c, hc, by simp⟩)))
  intro A
  induction A using Finset.induction with
  | empty => simp
  | insert x A _ ih =>
  have hH (m) : A.piecewise G F m = F m ∨ A.piecewise G F m = G m := (ite_eq_or_eq _ _ _).symm
  rw [ih, Finset.piecewise_insert, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  generalize A.piecewise G F = H at hH
  have := cycle (fun v => if ∃ i, v i = some x then ind h (Option.elim' (G x) H ∘ v) else 0)
    (fun v π => by rw [mul_ite, mul_zero]; exact if_congr (π.surjective.exists (p := fun i => v i = some x)).symm (ind_perm (v := Option.elim' (G x) H ∘ v) π) rfl) (by simp)
  have up (c : ShintaniSimplexIndex n) (j) : Option.elim' (G x) H ∘ update (some ∘ kuhn c.1 c.2) j none = update (H ∘ kuhn c.1 c.2) j (G x) := comp_update ..
  have ex (c : ShintaniSimplexIndex n) (j i) : update (some ∘ kuhn c.1 c.2) j none i = some x ↔ i ≠ j ∧ kuhn c.1 c.2 i = x := by simp [update_apply]
  simp only [up, ex] at this
  suffices sup : ∀ j, support (fun c : ShintaniSimplexIndex n => c.2.sign *
      if ∃ i, i ≠ j ∧ kuhn c.1 c.2 i = x then ind h (update (H ∘ kuhn c.1 c.2) j (G x)) else 0) ⊆ N by
    rw [Finset.sum_congr rfl fun j _ => finsum_eq_sum_of_support_subset _ (sup j), Finset.sum_comm] at this
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) this
    rw [← mul_sub, ← Finset.mul_sum]; congr 1
    by_cases! k : ∀ i, kuhn c.1 c.2 i ≠ x
    · simp [k, update_comp_eq_of_forall_ne _ _ k]
    obtain ⟨i, rfl⟩ := k
    rw [update_comp_eq_of_injective _ (kuhn_injective _ _), indicator_stellar_subdivision (v := H ∘ _) g pos
      (fun i => by rcases hH (kuhn c.1 c.2 i) with e | e <;> simp [e, hF, hG]) (hG (kuhn c.1 c.2 i))]
    simp [(kuhn_injective _ _).eq_iff, Finset.sum_ite, Finset.filter_ne]
  · refine fun j => support_subset_iff'.2 fun c hc => mul_eq_zero_of_right _ (ite_eq_right_iff.2 ?_)
    rintro ⟨k, -, rfl⟩
    refine if_neg (far c hc _ fun i => ?_)
    rw [update_apply]; split_ifs
    exacts [⟨k, .inr rfl⟩, ⟨i, hH _⟩]

theorem exists_kuhn (y : Fin n → ℝ) : ∃ (c : ShintaniSimplexIndex n) (t : Fin (n + 1) → ℝ), (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧ ∀ j, ∑ i, t i * kuhn c.1 c.2 i j = y j := by
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin n), ∀ a b, a ≤ b → Int.fract (y (π b)) ≤ Int.fract (y (π a)) :=
    ⟨_, fun a b k => neg_le_neg_iff.1 (Tuple.monotone_sort (fun j => -Int.fract (y j)) k)⟩
  let z : ℕ → ℝ | 0 => 1 | k + 1 => if h : k < n then Int.fract (y (π ⟨k, h⟩)) else 0
  have tel (k) (hk : k ≤ n + 1) : ∑ i : Fin (n + 1), (if k ≤ i then z i - z (i + 1) else 0) = z k := by
    have := Finset.sum_range_sub' (fun i => z (max k i)) (n + 1)
    rw [Finset.sum_range, max_eq_right hk, Nat.max_zero, show z (n + 1) = 0 by simp [z], sub_zero] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    split_ifs
    · rw [max_eq_right, max_eq_right] <;> omega
    · rw [max_eq_left, max_eq_left, sub_self] <;> omega
  have one : ∑ i : Fin (n + 1), (z i - z (i + 1)) = 1 := by simpa only [Nat.zero_le, if_true] using tel 0 (by simp)
  refine ⟨(fun j => ⌊y j⌋, π), _, ?_, one, π.surjective.forall.2 fun k => ?_⟩
  · rintro ⟨_ | i, _⟩ <;> simp only [z, sub_nonneg] <;> split_ifs <;>
      first | omega | exact hπ _ _ (by simp) | simp [(Int.fract_lt_one _).le]
  · simp only [kuhn_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, one, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_boole]
    rw [one_mul]
    exact (congrArg _ (tel (k + 1) (by omega))).trans (by simp [z])

theorem kuhn_unique {y : Fin n → ℝ} {c : ShintaniSimplexIndex n} {t : Fin (n + 1) → ℝ} (t0 : ∀ i, 0 < t i) (one : ∑ i, t i = 1)
    (e : ∀ j, ∑ i, t i * kuhn c.1 c.2 i j = y j) : c = (fun j => ⌊y j⌋, Tuple.sort fun j => -Int.fract (y j)) := by
  let z (k : ℕ) := ∑ i : Fin (n + 1), if k ≤ i then t i else 0
  have lt {a b} (h : a < b) (k : a < n + 1) : z b < z a :=
    Finset.sum_lt_sum (fun i _ => by have := t0 i; split_ifs <;> first | omega | linarith) ⟨⟨a, k⟩, by simp [h.not_ge, t0]⟩
  have hy (k) : y (c.2 k) = c.1 (c.2 k) + z (k + 1) := by
    simp [← e, kuhn_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, one, z]
  have fl (k) : ⌊y (c.2 k)⌋ = c.1 (c.2 k) := by
    rw [hy, Int.floor_intCast_add, add_eq_left, Int.floor_eq_zero_iff]
    exact ⟨Finset.sum_nonneg fun i _ => ite_nonneg (t0 i).le le_rfl, (lt k.1.succ_pos n.succ_pos).trans_eq (by simpa [z])⟩
  have s : StrictMono ((fun j => -Int.fract (y j)) ∘ c.2) := fun a b k => by
    simp only [Function.comp_apply, Int.fract, fl]
    linarith [hy a, hy b, lt (Nat.add_lt_add_right k 1) (by omega)]
  exact Prod.ext (funext (c.2.surjective.forall.2 fun k => (fl k).symm)) (Tuple.eq_sort_iff.2 ⟨s.monotone, fun a b k e => ((s k).ne e).elim⟩)

variable (w : Fin n → Fin (n + 1) → ℝ)

def lin (m : Fin n → ℤ) (σ : Fin (n + 1)) : ℝ := ∑ j, m j * w j σ
def aff (m : Fin n → ℤ) : Fin (n + 1) → ℝ := vecCons 1 (fun j => (m j : ℝ)) ᵥ* .of (vecCons 1 w)

theorem aff_apply (m σ) : aff w m σ = 1 + lin w m σ := by simp [aff, lin, vecMul, dotProduct, Fin.sum_univ_succ]

theorem det_aff (c : ShintaniSimplexIndex n) : (Matrix.of (aff w ∘ kuhn c.1 c.2)).det = (c.2.sign : ℤ) * (Matrix.of (vecCons 1 w)).det := by
  rw [det_eq_of_forall_row_eq_smul_add_pred (B := ((Matrix.of (vecCons 1 w)).updateRow 0 (aff w c.1)).submatrix
    (Equiv.Perm.decomposeFin.symm (0, c.2)) id) 1, det_permute, aff, vecMul_eq_sum, det_updateRow_sum]
  · simp
  · simp [aff_apply, lin, kuhn]
  · intro i σ
    have : ∀ j, kuhn c.1 c.2 i.succ j = kuhn c.1 c.2 i.castSucc j + if j = c.2 i then 1 else 0 :=
      c.2.surjective.forall.2 fun k => by simp only [kuhn_apply, c.2.injective.eq_iff]; grind
    simp [aff_apply, lin, this, add_mul, Finset.sum_add_distrib]; ring

theorem exists_near : ∃ C, ∀ m π i σ, |lin w (kuhn m π i) σ - lin w m σ| ≤ C :=
  (Finite.exists_le fun x : _ × _ × _ => |lin w (kuhn 0 x.1 x.2.1) x.2.2|).imp fun C k m π i σ => by
    simpa [lin, kuhn, add_mul, Finset.sum_add_distrib] using k (π, i, σ)

variable {w} (w0 : ∀ j, ∑ σ, w j σ = 0) (hw : IsUnit (Matrix.of (vecCons 1 w)))
include w0

theorem sum_lin (m) : ∑ σ, lin w m σ = 0 := Finset.sum_comm.trans (by simp [← Finset.mul_sum, w0])

include hw

theorem finite_le (R : ℝ) : {m | ∀ σ, lin w m σ ≤ R}.Finite := by
  obtain ⟨K, -, hK⟩ := (Matrix.of (vecCons 1 w)).vecMulLinear.injective_iff_antilipschitz.1 (vecMul_injective_iff_isUnit.2 hw)
  refine (isCompact_closedBall (0 : Fin n → ℤ) (K * (1 + (n + 1) * |R|))).finite_of_discrete.subset fun m hm => ?_
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
    (norm_le_pi_norm (vecCons 1 fun j => (m j : ℝ)) j.succ).trans ((hK.le_mul_norm (map_zero _) _).trans
      (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => ?_) K.2)))
  have le (σ) := sub_nonneg.2 ((hm σ).trans (le_abs_self R))
  have : |R| - lin w m σ ≤ (n + 1) * |R| := by simpa [sum_lin w0] using Finset.single_le_sum (fun σ _ => le σ) (Finset.mem_univ σ)
  change |aff w m σ| ≤ _
  rw [aff_apply, abs_le]
  constructor <;> linarith [le σ, abs_nonneg R, mul_nonneg (n.cast_nonneg (α := ℝ)) (abs_nonneg R)]

theorem tile {X} (g : Gen h X) (hX : ∀ m, aff w m ∈ X) (h0 : ∀ σ, 0 < h σ) : ∃! c : ShintaniSimplexIndex n, Cone h (aff w ∘ kuhn c.1 c.2) := by
  obtain ⟨y, hy : y ᵥ* _ = h⟩ := vecMul_surjective_iff_isUnit.2 hw h
  have y0 : 0 < y 0 := by
    have := Finset.sum_pos (fun σ _ => h0 σ) Finset.univ_nonempty
    simp only [← hy, vecMul, dotProduct] at this
    rw [Finset.sum_comm, Fin.sum_univ_succ] at this
    simpa [← Finset.mul_sum, w0, Nat.cast_add_one_pos] using this
  have key (c : ShintaniSimplexIndex n) (t : _ → ℝ) : ∑ i, (y 0 * t i) • aff w (kuhn c.1 c.2 i) = h ↔
      ∑ i, t i = 1 ∧ ∀ j, ∑ i, t i * kuhn c.1 c.2 i j = y j.succ / y 0 := by
    simp only [aff, ← smul_vecMul, ← sum_vecMul, ← hy]
    rw [(vecMul_injective_iff_isUnit.2 hw).eq_iff, funext_iff, Fin.forall_fin_succ]
    simp [mul_assoc, ← Finset.mul_sum, y0.ne', eq_div_iff, mul_comm _ (y 0)]
  obtain ⟨c, t, t0, e⟩ := exists_kuhn fun j : Fin n => y j.succ / y 0
  rw [← key] at e
  have un (c : ShintaniSimplexIndex n) (t : _ → ℝ) (k : (∀ i, 0 < t i) ∧ ∑ i, t i • aff w (kuhn c.1 c.2 i) = h) :=
    ((key c fun i => t i / y 0).1 (by simpa only [mul_div_cancel₀ _ y0.ne'] using k.2)).elim (kuhn_unique fun i => div_pos (k.1 i) y0)
  exact existsUnique_of_exists_of_unique ⟨c, _, fun i => (mul_nonneg y0.le (t0 i)).lt_of_ne' (g _ _ (fun _ => hX _) e i), e⟩
    fun c d ⟨s, a⟩ ⟨t, b⟩ => (un c s a).trans (un d t b).symm

end Cones

open Cones Matrix in
theorem shintani {u : Fin n → Fin (n + 1) → ℝ} (hu : LinearIndependent ℝ (Matrix.vecCons 1 u)) :
    ∃ (s : ℤˣ) (B : ℕ), ∀ᵐ h : Fin (n + 1) → ℝ, (∀ σ, 0 < h σ) → ∃ S : Finset ((Fin n → ℤ) × Equiv.Perm (Fin n)), S.card ≤ B ∧
      (∀ c, c ∈ S ↔ ∃ t : Fin (n + 1) → ℝ, (∀ i, 0 < t i) ∧ Matrix.vecMul t (vertices u c) = h) ∧
      ∑ c ∈ S, (c.2.sign : ℤ) * SignType.sign (vertices u c).det = s := by
  classical
  obtain ⟨w, μ, w0, e⟩ : ∃ (w : Fin n → Fin (n + 1) → ℝ) (μ : Fin n → ℝ), (∀ j, ∑ σ, w j σ = 0) ∧ ∀ j σ, u j σ = w j σ + μ j :=
    ⟨fun j σ => u j σ - (∑ τ, u j τ) / (n + 1), _, fun j => by simp [mul_div_cancel₀, Nat.cast_add_one_ne_zero], fun _ _ => (sub_add_cancel _ _).symm⟩
  have hw : IsUnit (Matrix.of (vecCons 1 w)) := by
    rw [isUnit_iff_isUnit_det, ← det_eq_of_forall_row_eq_smul_add_const (A := .of (vecCons 1 u)) (vecCons 0 μ) 0 rfl
      fun i σ => by cases i using Fin.cases <;> simp [e], ← isUnit_iff_isUnit_det]
    exact linearIndependent_rows_iff_isUnit.1 hu
  obtain ⟨s, hs⟩ : IsUnit (SignType.sign (Matrix.of (vecCons 1 w)).det : ℤ) := ((hw.map detMonoidHom).map signHom).map SignType.castHom
  obtain ⟨C, hC⟩ := exists_near w
  simp only [abs_le] at hC
  let F (m : Fin n → ℤ) (σ) := Real.exp (∑ j, m j * u j σ)
  refine ⟨s, ((finite_le w0 hw (4 * C)).toFinset ×ˢ .univ : Finset (ShintaniSimplexIndex n)).card, ?_⟩
  filter_upwards [ae_gen ((Set.countable_range F).union (Set.countable_range (aff w)))] with h g h0
  have sep {m σ τ} (k : lin w m σ - (h σ).log + 2 * C < lin w m τ - (h τ).log) (π i) : F (kuhn m π i) σ / h σ < F (kuhn m π i) τ / h τ := by
    have f (m σ) : F m σ / h σ = Real.exp (lin w m σ + ∑ j, m j * μ j - (h σ).log) := by
      rw [Real.exp_sub, Real.exp_log (h0 σ)]; simp only [F, e, mul_add, Finset.sum_add_distrib, lin]
    rw [f, f, Real.exp_lt_exp]; linarith [hC m π i σ, hC m π i τ]
  have sub (m m' σ) : lin w (m - m') σ = lin w m σ - lin w m' σ := by simp [lin, sub_mul]
  obtain ⟨N, far⟩ : ∃ N : Finset (ShintaniSimplexIndex n), ∀ c ∉ N, ∀ v : _ → _,
      (∀ i, ∃ k, v i = F (kuhn c.1 c.2 k) ∨ v i = aff w (kuhn c.1 c.2 k)) → ¬ Cone h v := by
    obtain ⟨R, hR⟩ := Finite.exists_le fun σ => |(h σ).log|
    simp only [abs_le] at hR
    have f := finite_le w0 hw (R + C + 1)
    refine ⟨(f.union f.neg).toFinset ×ˢ .univ, fun c hc v hv => ?_⟩
    obtain ⟨⟨τ, a⟩, σ, b⟩ : (∃ τ, R + C + 1 < lin w c.1 τ) ∧ ∃ σ, R + C + 1 < -lin w c.1 σ := by simpa [lin] using hc
    refine not_cone h0 (σ := σ) (τ := τ) fun i => ?_
    obtain ⟨k, e | e⟩ := hv i <;> rw [e]
    · exact sep (by linarith [hR σ, hR τ]) _ _
    · rw [aff_apply, aff_apply]
      exact (div_neg_of_neg_of_pos (by linarith [hR σ, hC c.1 c.2 k σ]) (h0 σ)).trans (div_pos (by linarith [hR σ, hC c.1 c.2 k τ]) (h0 τ))
  refine ⟨N.filter fun c => Cone h (F ∘ kuhn c.1 c.2), ?_, fun c => ?_, ?_⟩
  · rcases (N.filter fun c => Cone h (F ∘ kuhn c.1 c.2)).eq_empty_or_nonempty with k | ⟨d, hd⟩
    · rw [k]; exact Nat.zero_le _
    refine Finset.card_le_card_of_injOn (fun c => (c.1 - d.1, c.2)) (fun c hc => Finset.mem_product.2
      ⟨(Set.Finite.mem_toFinset _).2 fun τ => ?_, Finset.mem_univ _⟩) fun a _ b _ => by simp +contextual [Prod.ext_iff]
    obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty ((sum_lin w0 c.1).trans (sum_lin w0 d.1).symm).le
    have le {c : ShintaniSimplexIndex n} (hc : Cone h (F ∘ kuhn c.1 c.2)) (σ τ) : lin w c.1 τ - (h τ).log ≤ lin w c.1 σ - (h σ).log + 2 * C :=
      not_lt.1 fun k => not_cone h0 (sep k c.2) hc
    rw [sub]; linarith [le (Finset.mem_filter.1 hc).2 σ τ, le (Finset.mem_filter.1 hd).2 τ σ]
  · rw [Finset.mem_filter, and_iff_right_of_imp fun k => by_contra fun hc => far c hc (F ∘ kuhn c.1 c.2) (fun i => ⟨i, .inl rfl⟩) k]
    simp only [vecMul_eq_sum]; rfl
  obtain ⟨c, hc, un⟩ := tile w0 hw g (fun m => .inr ⟨m, rfl⟩) h0
  refine Eq.trans ?_ ((move g ?_ (fun m => .inl ⟨m, rfl⟩) (fun m => .inr ⟨m, rfl⟩) N far).trans ?_)
  · simp only [Finset.sum_filter, ind, mul_ite, mul_zero]; rfl
  · rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    · simp [aff_apply, Finset.sum_add_distrib, sum_lin w0, Nat.cast_add_one_pos]
  · rw [Finset.sum_eq_single c (fun d _ k => by rw [ind, if_neg (mt (un d) k), mul_zero]) fun k => (far c k _ (fun i => ⟨i, .inr rfl⟩) hc).elim,
      ind, if_pos hc, det_aff, sign_units, ← mul_assoc, Int.units_coe_mul_self, one_mul, hs]

end ArtinSoluble.C.Zeta
