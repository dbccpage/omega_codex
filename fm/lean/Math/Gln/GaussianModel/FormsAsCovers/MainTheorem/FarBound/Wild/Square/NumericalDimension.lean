import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankGrowth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.RiemannSums
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.Volumes

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open Grand Grand.Limit Set Filter Topology Model

variable {P P' ι : Type} [Divisors P] [Divisors P'] {d d' : ℕ} (X : Model P d) {X' : Model P' d'} {A D : P → ℝ} {n : ℕ}

def Order (k : ℕ) (D : P → ℝ) : Prop := ∀ ⦃A⦄, IsConvex A → ∃ C, ∀ T ≥ (1 : ℝ), X.vol (A + T • D) ≤ C * T ^ k

abbrev side (φ : X.E n) : P → ℝ := fun p => max (X.val n p φ) 0

theorem isConvex_side (φ : X.E n) : IsConvex (side X φ) := X.isConvex (n := n) (Q := Toric.lin φ ⊔ 0) (by fun_prop)

theorem vol_side (c : IsConvex A) (φ : X.E n) (k : ℕ) : X.vol (A + (k : ℝ) • side X φ) = X.vol A + k * (X.vol (A + side X φ) - X.vol A) := by
  have unit : (X.val n · φ) ∈ units P := X.unit n φ
  have cut {A} (c : IsConvex A) : X.vol (A + side X φ + side X φ) + X.vol A = 2 * X.vol (A + side X φ) := by
    obtain ⟨⟨Q, q⟩, U, u⟩ := And.intro (X.exists_near c) (X.exists_near (Divisors.unit_mem unit))
    have a := q.add (u.sup .zero)
    have := tendsto_nhds_unique ((a.add (u.sup .zero)).tendsto.add (q.add u).tendsto) ((a.tendsto.add (a.add u).tendsto).congr fun k => by
      have low : (Q k + U k ⊔ 0) ⊓ (Q k + U k ⊔ 0 + U k) = Q k + U k := funext fun _ => by dsimp; grind
      have top : (Q k + U k ⊔ 0) ⊔ (Q k + U k ⊔ 0 + U k) = Q k + U k ⊔ 0 + U k ⊔ 0 := funext fun _ => by dsimp; grind
      have := FormsAsCovers.Summit.Line.vol_cut (X.chart k).variety (A := Q k + U k ⊔ 0) (B := Q k + U k ⊔ 0 + U k) (a.2 k) ((a.add u).2 k) (low.symm ▸ (q.add u).2 k)
      rw [low, top] at this; exact this.symm)
    rwa [X.vol_add_unit c unit, X.vol_add_unit a.1 unit, ← two_mul] at this
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_smul, one_smul, add_comm _ (side X φ), ← add_assoc, ih (Divisors.add_mem c (isConvex_side X φ))]
    linear_combination k * cut c

theorem isConvex_sides (s : Finset ι) (φ : ι → X.E n) : IsConvex (∑ i ∈ s, side X (φ i)) := sum_mem (S := (convex P).Convex) fun _ _ => isConvex_side X _

theorem vol_box [DecidableEq ι] (c : IsConvex A) (s : Finset ι) (φ : ι → X.E n) {k : ℕ} (pos : 0 < k) :
    X.vol (A + (k : ℝ) • ∑ i ∈ s, side X (φ i)) ≤ k ^ s.card * X.vol (A + ∑ i ∈ s, side X (φ i)) ∧
    ((∀ j ∈ s, X.vol (A + (k : ℝ) • ∑ i ∈ s.erase j, side X (φ i)) ≤ 0) →
      k ^ s.card * X.vol (A + ∑ i ∈ s, side X (φ i)) ≤ X.vol (A + (k : ℝ) • ∑ i ∈ s, side X (φ i))) := by
  have one : (1 : ℝ) ≤ k := mod_cast pos
  have cv {A} (c : IsConvex A) (s) := Divisors.add_mem c (Divisors.smul_mem k.cast_nonneg (isConvex_sides X s φ))
  induction s using Finset.induction generalizing A with
  | empty => simp
  | insert j s no ih =>
    have a := Divisors.add_mem c (isConvex_side X (φ j))
    have key := vol_side X (cv c s) (φ j) k
    rw [add_right_comm, add_assoc A, ← smul_add, add_right_comm A] at key
    rw [Finset.sum_insert no, Finset.card_insert_of_notMem no, pow_succ', mul_assoc, ← add_assoc, key]
    have z := Free.vol_nonneg X (cv c s)
    refine ⟨by nlinarith [(ih a).1], fun faces => ?_⟩
    have := (ih a).2 fun i m => le_trans (Free.vol_mono X (cv a _) (cv c _) (by
      rw [Finset.erase_insert_of_ne (by grind), Finset.sum_insert (by grind), smul_add, ← add_assoc]
      exact add_le_add (add_le_add le_rfl (le_smul_of_one_le_left (fun _ => le_max_right ..) one)) le_rfl)) (faces i (Finset.mem_insert_of_mem m))
    nlinarith [Finset.erase_insert no ▸ faces j (Finset.mem_insert_self ..)]

theorem exists_box : ∃ s : Finset (X.E 0), s.card ≤ d ∧ X.IsBig (∑ φ ∈ s, side X φ) := by
  classical
  obtain ⟨s, pos, least⟩ := exists_minimal_of_wellFoundedLT (fun s : Finset (X.E 0) => 0 < X.vol (∑ φ ∈ s, side X φ)) <| by
    obtain ⟨s, ne, e⟩ := (X.chart 0).polytope
    refine ⟨s, X.vol_first.trans_le (Free.vol_mono X X.isConvex_first (isConvex_sides X s id) fun p => (congrFun e _).trans_le (Finset.sup'_le _ _ fun φ m => ?_))⟩
    rw [Finset.sum_apply]
    exact (le_max_left _ 0).trans (Finset.single_le_sum (f := (side X · p)) (fun _ _ => le_max_right ..) m)
  have := (vol_box X (A := 0) (Divisors.unit_mem (zero_mem _)) s id two_pos).2
  simp only [zero_add, fun s => X.vol_smul (isConvex_sides X (n := 0) s id) (Nat.cast_nonneg 2)] at this
  replace this := le_of_mul_le_mul_right (this fun j m => mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (not_lt.1 fun l => Finset.notMem_erase j s (least l (Finset.erase_subset ..) m))) pos
  exact ⟨s, (pow_le_pow_iff_right₀ (by norm_num)).1 this, isConvex_sides X s id, Finset.sum_nonneg fun _ _ _ => le_max_right .., pos⟩

variable {X}

theorem order_pull {π : P' → P} (f : X.Hom X' (· ∘ π)) (c : IsConvex D) : Order X' d (D ∘ π) := fun A a => by
  classical
  obtain ⟨s, few, big⟩ := exists_box X
  obtain ⟨C, C0, le⟩ := exists_effective c big
  have same : (∑ φ ∈ s, side X φ) ∘ π = ∑ φ ∈ s, side X' (f.exp 0 φ) := funext fun p => by simp [side, fun φ => congrFun (f.val 0 φ) p]
  have box := isConvex_sides X' s (f.exp 0)
  refine ⟨(C + 1) ^ d * X'.vol (A + ∑ φ ∈ s, side X' (f.exp 0 φ)), fun T one => ?_⟩
  have z : 0 < C * T := by positivity
  have k := Nat.ceil_pos.2 z
  have := Free.vol_nonneg X' (Divisors.add_mem a box)
  refine (Effective.vol_le (((le T (by positivity)).pull f).mono fun p => ?_) (Divisors.add_mem a (Divisors.smul_mem (by positivity) (f.isPull.convex c)))
    (Divisors.add_mem a (Divisors.smul_mem ⌈C * T⌉₊.cast_nonneg box))).trans ((vol_box X' a s _ k).1.trans ?_)
  · rw [← same]
    dsimp only [Function.comp, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil (C * T)) (big.2 (π p))]
  rw [mul_right_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (mod_cast k) few).trans (by gcongr; linarith [Nat.ceil_lt_add_one z.le])) this

end FormsAsCovers.Summit.Far.Halves
