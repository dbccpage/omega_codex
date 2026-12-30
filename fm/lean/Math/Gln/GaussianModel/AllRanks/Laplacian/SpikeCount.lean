import Gln.GaussianModel.AllRanks.Laplacian.Basic
import Gln.GaussianModel.AllRanks.Laplacian.SpikeDegreeBound

noncomputable section
namespace Grand.Laplace
open Set Filter Topology Pointwise Space CappedLatticeSystems

theorem Space.Mean.exists_sample {Ω : Space} {O ν} (m : Ω.Mean O ν) {ι : Type} [Fintype ι] {μ : ι → ℝ} {a : ι → Ω.A} {κ : C(Ω.X, ℝ)} {r : ℝ}
    (μ0 : ∀ i, 0 ≤ μ i) (κ0 : ∀ x, 0 ≤ κ x) (r0 : 0 < r) (l : ∀ x : Ω.X, ∑ i, μ i * (ν • κ) (a i +ᵥ x) ≤ r) :
    ∃ (y : ι → Ω.A) (q : ι → ι → ℝ), (∀ i, y i ∈ O) ∧ (∀ i j, 0 ≤ q i j) ∧ ∑ i, μ i * ∑ j, μ j * q i j ≤ 4 * r * ∑ i, μ i ∧
      ∀ i j, i ≠ j → κ (Ω.pt (y i + a i - (y j + a j))) ≤ q i j ∨ κ (Ω.pt (y j + a j - (y i + a i))) ≤ q i j := by
  let : LinearOrder ι := .lift' _ (Fintype.equivFin ι).injective
  have (s : Finset ι) : ∃ y : ι → Ω.A, ∀ i ∈ s, y i ∈ O ∧
      ∑ j with j < i, μ j * κ (Ω.pt (y i + a i - (y j + a j))) < ∑ j with j < i, μ j * (ν • κ) (Ω.pt (a i - (y j + a j))) + r := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert i s lt ih => ?_
    obtain ⟨y, h⟩ := ih
    let g := ∑ j with j < i, μ j • Ω.T (a i - (y j + a j)) • κ
    obtain ⟨b, o, e⟩ : ∃ b ∈ O, g (Ω.pt b) < (ν • g) Ω.zero + r := by by_contra! n; linarith [m.ge (x := Ω.zero) n]
    have k (l) (n : l ≤ i) (f : ι → Ω.A → ℝ) : ∑ j with j < l, f j (Function.update y i b j) = ∑ j with j < l, f j (y j) :=
      Finset.sum_congr rfl fun j p => by rw [Function.update_of_ne ((Finset.mem_filter.1 p).2.trans_le n).ne]
    have u (l n c) := k l n fun j y => μ j * κ (Ω.pt (c - (y + a j)))
    have v (l n) := k l n fun j y => μ j * (ν • κ) (Ω.pt (a l - (y + a j)))
    refine ⟨Function.update y i b, Finset.forall_mem_insert .. |>.2 ⟨?_, fun l n => ?_⟩⟩
    · rw [u i le_rfl, v i le_rfl, Function.update_self]
      exact ⟨o, by simpa [g, Finset.smul_sum, smul_comm ν, add_comm _ b, add_sub_assoc] using e⟩
    rw [u l (lt l n).le, v l (lt l n).le, Function.update_of_ne (lt l n).ne]; exact h l n
  obtain ⟨y, h⟩ := this .univ
  let q (i j) := if j < i then κ (Ω.pt (y i + a i - (y j + a j))) else 0
  have q0 (i j) : 0 ≤ q i j := ite_nonneg (κ0 _) le_rfl
  have : ∑ i, μ i * ∑ j, μ j * q i j ≤ ∑ i, μ i * r + ∑ i, μ i * r := by
    refine le_trans (b := ∑ i, μ i * (∑ j, μ j * (ν • κ) (Ω.pt (a i - (y j + a j))) + r)) ?_ ?_
    · refine Finset.sum_le_sum fun i n => mul_le_mul_of_nonneg_left (le_trans (by simp [q, Finset.sum_filter]) ((h i n).2.le.trans ?_)) (μ0 i)
      exact add_le_add (Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (μ0 j) (m.ge fun _ _ => κ0 _)) le_rfl
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine add_le_add (Finset.sum_comm.trans_le (Finset.sum_le_sum fun j _ => ?_)) le_rfl
    simpa only [Finset.mul_sum, vadd_pt, ← sub_eq_add_neg, mul_left_comm] using mul_le_mul_of_nonneg_left (l (Ω.pt (-(y j + a j)))) (μ0 j)
  refine ⟨y, fun i j => q i j + q j i, fun i => (h i (by simp)).1, fun i j => add_nonneg (q0 ..) (q0 ..), ?_,
    fun i j n => n.gt_or_lt.imp (fun l => le_add_of_le_of_nonneg (by simp [q, l]) (q0 ..)) fun l => le_add_of_nonneg_of_le (q0 ..) (by simp [q, l])⟩
  have e : ∑ i, μ i * ∑ j, μ j * q j i = ∑ i, μ i * ∑ j, μ j * q i j := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]; simp only [mul_left_comm]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at this ⊢
  linarith

namespace Stage
variable (Ω : Stage) {δ η : ℝ}

theorem exists_sum {ι : Type} [Fintype ι] {m : ι → ℝ} (p : ∀ i, 0 ≤ m i) (z : ι → Ω.A) (σ) : ∃ τ, Ω.W.degree τ = (∑ i, m i) * Ω.W.degree σ ∧
    ∀ w : ι → Ω.W.Weight, (∀ i, (w i).sys = σ) → ∃ u : Ω.W.Weight, u.sys = τ ∧ ∀ x, u x = ∑ i, m i * w i (z i +ᵥ x) := by
  lift m to ι → NNReal using p
  choose τ d H using fun i => Ω.respects_shift (z i) σ
  refine ⟨∑ i, m i • τ i, by simp [d, NNReal.smul_def, Finset.sum_mul], fun w e => ?_⟩
  choose v s f _ using fun i => H i _ (e i)
  exact ⟨∑ i, m i • v i, by simp [s], by simp [f]⟩

theorem finite_count (δ0 : 0 < δ) (η0 : 0 < η) : ∃ ε > 0, ∀ (ι : Type) [Fintype ι] (m : ι → ℝ) (z : ι × Bool → Ω.A) (lo hi : ι × Bool → Ω.W.Weight)
    (top : Ω.W.Weight) (G : Finset (ι × Bool)) (Z : Set Ω.X) (q : ι × Bool → ι × Bool → ℝ), (∀ i, 0 < m i) → ∑ i, m i = 2 → top.deg ≤ 1 + ε →
    (∀ j, (lo j).sys = top.sys) → (∀ j, (hi j).sys = top.sys) → (∀ j x, lo j x ≤ hi j x) →
    (∀ j ∈ G, ∀ e x, lo j (z (j.1, e) +ᵥ x) < hi j (z (j.1, e) +ᵥ x) →
      x ∈ Z ∧ ∑ i, m i * lo (i, j.2) (z (i, true) +ᵥ x) + δ ≤ ∑ i, m i * lo (i, !j.2) (z (i, true) +ᵥ x)) →
    (∀ j, 1 ≤ (hi j).trap {x | δ / m j.1 ≤ hi j x - lo j x}) → (∀ i, 1 ≤ top.trap {x | -z i +ᵥ x ∉ Z}) →
    (∀ j x, |((lo j).fn - top.fn) (z (j.1, true) +ᵥ x) - ((lo j).fn - top.fn) (z (j.1, false) +ᵥ x)| ≤ ε) →
    (∀ i j, 0 ≤ q i j) → (∀ j ∈ G, ∀ e, ∑ i, m i.1 * q (j.1, e) i ≤ ε) →
    (∀ i i', i ≠ i' → ∀ j j' (x : Ω.X), min (((hi j).fn - (lo j).fn) (z i +ᵥ x)) (((hi j').fn - (lo j').fn) (z i' +ᵥ x)) ≤ q i i') →
    ∑ j ∈ G, m j.1 ≤ 2 + η := by
  obtain ⟨ε, H, ε0, small⟩ := ((Ω.W.spikes_le_deg δ0 (half_pos η0)).and (Ioc_mem_nhdsGT (lt_min one_pos (half_pos η0)))).exists
  rw [le_min_iff] at small
  refine ⟨ε / 2, half_pos ε0, fun ι _ m z lo hi top G Z q m0 m2 D slo shi le good tr tt near q0 qle ultra => ?_⟩
  classical
  let t (p : (ι × Bool) × Bool) := Ω.T (z (p.1.1, p.2)) • ((hi p.1).fn - (lo p.1).fn)
  have t0 (p x) : 0 ≤ t p x := sub_nonneg.2 (le ..)
  obtain ⟨τ, deg, S⟩ := Ω.exists_sum (fun i => (m0 i).le) (z ⟨·, true⟩) top.sys
  choose u su eu using fun e => S (lo ⟨·, e⟩) fun _ => slo _
  choose v sv ev using fun e => S (fun i => if (i, e) ∈ G then hi (i, e) else lo (i, e)) fun _ => by split <;> simp [slo, shi]
  have g (j) (i : j ∈ G) (e x) (n : t (j, e) x ≠ 0) : x ∈ Z ∧ u j.2 x + δ ≤ u (!j.2) x := by
    rw [eu, eu]; exact good j i e x (sub_pos.1 ((t0 (j, e) x).lt_of_ne' n))
  refine (H _ G (m ·.1) (fun p => Ω.T (z (p.1.1, p.2)) • ((lo p.1).fn - top.fn)) t (2 + ε) (fun _ => m0 _)
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => (m0 _).le).trans (by norm_num [Fintype.sum_prod_type_right, m2])) (by linarith [small.1]) ?_ t0
    (fun j i e θ l => ?_) (fun j x => (near j x).trans (half_le_self ε0.le)) fun x p i => ?_).trans (by linarith [small.2])
  · have := (deg_sub (u := min (v true) (v false)) (w := min (u true) (u false)) (d := 2 + ε) (by simp [su, sv])
      (by simp only [Weight.deg, Weight.min_sys, sv, sup_idem, deg, m2] at D ⊢; linarith)).inf δ
    refine (congrArg (Ω.W.Deg · _) (ContinuousMap.ext fun x => ?_)).mp this
    have d (e) : v e x - u e x = ∑ i, if (i, e) ∈ G then m i * t ((i, e), true) x else 0 := by
      rw [eu, ev, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by split <;> simp [t, mul_sub]
    have s : ∑ j ∈ G, m j.1 * t (j, true) x = v true x - u true x + (v false x - u false x) := by
      rw [d, d, ← Fintype.sum_ite_mem G, Fintype.sum_prod_type_right, Fintype.sum_bool]
    have n (e) : 0 ≤ v e x - u e x := d e ▸ Finset.sum_nonneg fun i _ => ite_nonneg (mul_nonneg (m0 i).le (t0 ..)) le_rfl
    have k (e) : v e x - u e x = 0 ∨ u e x + δ ≤ u (!e) x := or_iff_not_imp_right.2 fun n =>
      (d e).trans (Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => mul_eq_zero_of_right _ (by_contra fun p => n (g _ h _ x p).2))
    simp only [ContinuousMap.inf_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Weight.min_fn, s]
    have key (a b c d : ℝ) : 0 ≤ c - a → 0 ≤ d - b → c - a = 0 ∨ a + δ ≤ b → d - b = 0 ∨ b + δ ≤ a → min (min c d - min a b) δ = min (c - a + (d - b)) δ := by
      clear * - δ0; grind
    exact key _ _ _ _ (n _) (n _) (k true) (k false)
  · have := (between_sub (u := min (hi j) (lo j + Ω.W.plain 0 θ)) (Z := {x | θ ≤ hi j x - lo j x}) (by simp [slo, shi]) D
      (((tr j).trans (Weight.capturedWeight_mono _ fun _ => l.trans)).trans (Weight.trap_le_trap_min_left _ _ fun x h => le_sub_iff_add_le'.2 h.out))
      (tt (j.1, e))).comp (γ' := Ω.shift (-z (j.1, e))) (Ω.respects_shift (z (j.1, e))) (by simp) (by simp)
    replace this := this.mono (Z' := {x | ∀ j ∈ G, t (j, true) x = 0}) (half_le_self ε0.le) le_rfl
      fun x h k i => by_contra fun n => h (by simpa using (g k i true x n).1)
    refine (congrArg (Ω.W.Between _ _ _) (ContinuousMap.ext fun x => ?_)).mp this
    simp [t, ← min_add_add_left, ← min_sub_sub_right, add_sub_right_comm]
  have k (j) : 0 ≤ m j.1 * q (p.1.1, p.2) j := mul_nonneg (m0 _).le (q0 ..)
  refine (Finset.sum_le_sum fun r h => mul_le_mul_of_nonneg_left ?_ (m0 _).le).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun r : (ι × Bool) × Bool => k (r.1.1, r.2)).trans ?_)
  · by_cases e : (p.1.1, p.2) = (r.1.1, r.2)
    swap; exact ultra _ _ e _ _ x
    simp only [Finset.mem_erase, Finset.mem_product] at h
    refine le_trans (not_lt.1 fun l => ?_) (q0 ..)
    have a := (g _ i p.2 x (lt_min_iff.1 l).1.ne').2
    have b := (g _ h.2.1 r.2 x (lt_min_iff.1 l).2.ne').2
    rw [Bool.eq_not_of_ne fun c : r.1.2 = p.1.2 => h.1 (by simp only [Prod.ext_iff] at e ⊢; tauto), Bool.not_not] at b
    linarith
  have := qle _ i p.2
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib] at this ⊢
  linarith

end Grand.Laplace.Stage
