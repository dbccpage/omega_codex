import Gln.GaussianModel.ArthurParameters.DualGroup.PolarForm
import Gln.GaussianModel.ArthurParameters.DualGroup.ExteriorPower

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.DualLieAlgebra
open Matrix Filter Topology Finset
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι m n L : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {C : Cartan ι}
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} (A : b.A = C.Aᵀ)
  (V : DualRep C m) (P : Matrix m m ℂ) (q : ℕ) (g : ι → ℂˣ)

def Bounded (r : ℕ) : Prop :=
  ∀ P k, V.IsProjector P → V.LengthLe P q g k → ∃ c : ℝ, ∃ᶠ d : ℕ in atTop, ‖(V.torus (g ^ d) * P).trace‖ ≤ c * (√q ^ (k + r)) ^ d

def Grows (μ : ι → ℤ) : Prop := ∃ c ≠ 0, Tendsto (fun d : ℕ => (V.torus (g ^ d) * P).trace / value g μ ^ d) atTop (𝓝 c)

variable {V P q g} {μ : ι → ℤ} {k r : ℕ}

include A in
theorem Bounded.reindex {W : DualRep C n} (h : Bounded W q g r) (ε : n ≃ m) (wt : ∀ a, W.wt a = V.wt (ε a))
    (e : ∀ i, W.e i = (V.e i).submatrix ε ε) (f : ∀ i, W.f i = (V.f i).submatrix ε ε) : Bounded V q g r := by
  intro P k p l
  let φ := reindexAlgEquiv ℂ ℂ ε.symm
  have tr (X) : (φ X).trace = X.trace := ε.sum_comp fun a => X a a
  have t (g) : W.torus g = φ (V.torus g) := by simp [φ, DualRep.torus, wt, Function.comp_def]
  change ∀ i, _ = φ _ at e f
  clear_value φ
  have same (x) : act A W x = φ (act A V x) := by induction x using gen_induction b <;> simp [Ring.lie_def, *]
  simpa only [t, ← map_mul, tr] using h (φ P) k ⟨by rw [← map_mul, p.idem], fun i => e i ▸ (p.e i).map φ, fun i => f i ▸ (p.f i).map φ⟩
    ((lengthLe_iff A).2 fun x s => by rw [same, ← map_pow, ← map_mul, (lengthLe_iff A).1 l x s, map_zero])

include A in
theorem bounded_pow (h : ∀ N, Bounded (V.pow (Fin N)) q g r) (J K : Type) [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] :
    Bounded ((V.pow J).pow K) q g r := by
  obtain ⟨N, ⟨θ⟩⟩ := Finite.exists_equiv_fin (K × J)
  let ε : (Fin N → m) ≃ (K → J → m) := (θ.symm.arrowCongr (.refl m)).trans (.curry ..)
  have key (X : Matrix m m ℂ) : spread (Fin N) X = (spread K (spread J X)).submatrix ε ε := by
    ext a a'
    rw [spread_def (spread J X), spread_def, spread_def]
    simp only [map_sum, submatrix_apply, Matrix.sum_apply, ← θ.sum_comp, Fintype.sum_prod_type]
    congr! 2 with k _ j _
    simp only [slot_def, tens_apply (Pi.mulSingle _ _), ← θ.prod_comp, Fintype.prod_prod_type]
    congr! 1 with l _
    rw [← Pi.apply_mulSingle (fun _ => tens) fun _ => map_one _, tens_apply]
    by_cases e : l = k <;> simp [ε, e, Pi.mulSingle_apply]
  exact (h N).reindex A ε (fun a => by simp only [DualRep.pow, ← θ.sum_comp, Fintype.sum_prod_type]; rfl) (fun _ => key _) fun _ => key _

theorem exists_generic {I : Type} [Fintype I] (S : Submodule ℂ L) (F : I → L → ℂ) (ne : ∀ i, ∃ x ∈ S, F i x ≠ 0)
    (poly : ∀ i x y, ∃ p : Polynomial ℂ, ∀ t, F i (x + t • y) = p.eval t) : ∃ x ∈ S, ∀ i, F i x ≠ 0 := by
  classical
  suffices ∀ s : Finset I, ∃ x ∈ S, ∀ i ∈ s, F i x ≠ 0 by simpa using this univ
  refine Finset.induction ⟨0, zero_mem _, by simp⟩ fun j s _ ⟨x, mx, hx⟩ => ?_
  obtain ⟨y, my, hy⟩ := ne j
  choose p hp using fun i => poly i x (y - x)
  have : ∏ i ∈ insert j s, p i ≠ 0 := prod_ne_zero_iff.2 ((forall_mem_insert ..).2
    ⟨fun z => hy (by simpa [z] using hp j 1), fun i m z => hx i m (by simpa [z] using hp i 0)⟩)
  obtain ⟨t, h⟩ := not_forall.1 (mt (Polynomial.zero_of_eval_zero _) this)
  rw [Polynomial.eval_prod] at h
  exact ⟨_, add_mem mx (S.smul_mem t (sub_mem my mx)), fun i m => hp i t ▸ prod_ne_zero_iff.1 h i m⟩

variable (big : 1 < q)
include big

theorem Grows.le_add (h : Grows V P g μ) (B : Bounded V q g r) (p : V.IsProjector P) (l : V.LengthLe P q g k) : height q g μ ≤ k + r := by
  obtain ⟨c, ne, h⟩ := h
  obtain ⟨K, B⟩ := B P k p l
  by_contra! lt
  have lt : √q ^ (k + r) / ‖value g μ‖ < 1 := by
    rw [div_lt_one (by simp), norm_value big, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (one_lt_sqrt big) (by simpa)
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) lt).const_mul K).eventually_lt h.norm (by simpa)
  obtain ⟨d, le, lt⟩ := (B.and_eventually this).exists
  rw [norm_div, norm_pow, div_pow, ← mul_div_assoc] at lt
  exact lt.not_ge (by gcongr)

include A in
theorem Grows.le (h : Grows V P g μ) (B : ∀ N, Bounded (V.pow (Fin N)) q g r) (p : V.IsProjector P) (l : V.LengthLe P q g k) : height q g μ ≤ k := by
  obtain ⟨c, ne, h⟩ := h
  by_contra! lt
  obtain ⟨N, large⟩ := exists_lt_nsmul (sub_pos.2 lt) (r : ℝ)
  have := Grows.le_add (μ := ∑ _ : Fin N, μ) big ⟨c ^ N, pow_ne_zero _ ne, (h.pow N).congr fun d => by
    rw [DualRep.trace_pow, value_sum]; simp [div_pow, pow_right_comm]⟩ (B N) (p.pow _)
    ((lengthLe_iff A).2 fun x s => by rw [act_pow]; exact spread_pow ((lengthLe_iff A).1 l x s))
  rw [map_sum] at this
  simp at this large
  linarith

theorem grows_alt (c : ℝ) : letI T := top (fun a => height q g (V.wt a)) c; Grows (V.pow T) (alt m T) g (∑ t ∈ T, V.wt t) := by
  set T := top (fun a => height q g (V.wt a)) c
  refine ⟨∑ a : T → m, if a.Injective ∧ univ.image a = T then (Fintype.card (Equiv.Perm T) : ℂ)⁻¹ else 0, ?_, ?_⟩
  · rw [← sum_filter, sum_const]
    exact smul_ne_zero (card_ne_zero.2 ⟨Subtype.val, mem_filter.2 ⟨mem_univ _, Subtype.val_injective, by simp⟩⟩) (by simp)
  simp only [trace, diag_apply, DualRep.torus, diagonal_mul, sum_div, alt_self, value_pow]
  refine tendsto_finsetSum _ fun a _ => ?_
  by_cases i : a.Injective
  swap; simp [i]
  by_cases e : univ.image a = T
  · have : (V.pow T).wt a = ∑ t ∈ T, V.wt t := (sum_image i.injOn).symm.trans (by rw [e])
    simp only [i, e, this, and_self, ite_true, mul_div_cancel_left₀ _ (pow_ne_zero _ (value_ne_zero _ _)), tendsto_const_nhds]
  have : ‖value g ((V.pow T).wt a) / value g (∑ t ∈ T, V.wt t)‖ < 1 := by
    rw [norm_div, div_lt_one (by simp), norm_value big, norm_value big]
    refine Real.rpow_lt_rpow_of_exponent_lt (one_lt_sqrt big) (not_le.1 fun le => e (image_eq_top (Fintype.card_coe T) i ?_))
    simpa only [DualRep.pow, map_sum] using le
  simpa only [i, e, and_false, ite_false, ite_true, zero_mul, div_pow, div_mul_eq_mul_div] using
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one this).mul_const (Fintype.card (Equiv.Perm T) : ℂ)⁻¹

include A in
theorem hasArthurForm_of_bounded (faithful : ∀ i, V.e i ≠ 0) {σ : Equiv.Perm m} (dual : ∀ a, V.wt (σ a) = -V.wt a)
    (B : ∀ N, Bounded (V.pow (Fin N)) q g r) : HasArthurForm b q g := by
  let w (a) := height q g (V.wt a)
  let T (s) := top w (w s)
  let k (s) := ⌈∑ t ∈ T s, w t⌉₊
  have key (s) : ∃ a a', ∃ x ∈ Module.End.eigenspace (turn A g).toLinearMap q, (act A (V.pow (T s)) x ^ k s * alt m (T s)) a a' ≠ 0 := by
    by_contra! z
    replace z (x) (h : turn A g x = (q : ℂ) • x) : act A (V.pow (T s)) x ^ k s * alt m (T s) = 0 :=
      Matrix.ext fun a a' => z a a' x (Module.End.mem_eigenspace_iff.2 h)
    have G : Grows (V.pow (T s)) (alt m (T s)) g (∑ t ∈ T s, V.wt t) := grows_alt big _
    obtain e | ⟨j, e⟩ := Nat.eq_zero_or_eq_succ_pred (k s) |>.imp_right (Exists.intro (p := (k s = · + 1)) _) <;> rw [e] at z
    · obtain ⟨c, ne, h⟩ := G
      simp [show alt m (T s) = 0 by simpa using z 0, ne.symm] at h
    have := G.le A big (fun _ => bounded_pow A B _ _) ⟨alt_idem, fun _ => commute_alt _, fun _ => commute_alt _⟩ ((lengthLe_iff A).2 z)
    have : k s ≤ j := Nat.ceil_le.2 (by rwa [map_sum] at this)
    omega
  choose a a' key using key
  obtain ⟨e, sol, ne⟩ := exists_generic _ _ key fun s x y => by
    open Polynomial in
    refine ⟨(((act A (V.pow (T s)) x).map Polynomial.C + (Polynomial.X : ℂ[X]) • (act A (V.pow (T s)) y).map Polynomial.C) ^ k s *
      (alt m (T s)).map Polynomial.C : Matrix _ _ ℂ[X]) (a s) (a' s), fun t => ?_⟩
    change _ = (Polynomial.evalRingHom t).mapMatrix (_ * _) (a s) (a' s)
    rw [map_mul, map_pow]
    refine congrFun₂ (congrArg₂ (fun X Y : Matrix (T s → m) (T s → m) ℂ => X ^ k s * Y) ?_ ?_) _ _ <;> ext <;> simp; ring
  replace sol : turn A g e = (q : ℂ) • e := Module.End.mem_eigenspace_iff.1 sol
  refine hasArthurForm_of_trace A big faithful sol fun X comm => ?_
  have dual (t) : w (σ t) = -w t := by simp [w, dual]
  have := sum_mul_eq_zero (w := w) (D := fun t => X t t - X (σ t) (σ t)) fun s => by
    rw [sum_sub_distrib, sub_eq_zero]
    refine trace_top (J := T s) (k := k s) X (Fintype.card_coe _) dual (fun s t h => ?_) (Nat.le_ceil _) (fun z => ne s (by rw [act_pow, z]; rfl)) comm
    simp [w, height_apply, value_eq A sol s t h, Real.logb_mul, show q ≠ 0 by omega, logb_sqrt big, add_comm]
  have flip := Equiv.sum_comp σ fun t => w t * X t t
  simp only [mul_sub, sum_sub_distrib, dual, Complex.ofReal_neg, neg_mul, sum_neg_distrib] at this flip
  linear_combination (this - flip) / 2

end ArthurParameters.DualLieAlgebra
