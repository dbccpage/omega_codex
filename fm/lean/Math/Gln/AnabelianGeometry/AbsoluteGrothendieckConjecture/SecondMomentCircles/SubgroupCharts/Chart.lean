import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.GroupEigenforms

namespace AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
open AbsoluteGrothendieck.SecondMomentDistributions
open Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem zero_lt_invPrimePow (n : ℕ) : 0 < InvPrimePow₂ p n :=
  zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem invPrimePow_succ_le (n : ℕ) : InvPrimePow₂ p (n + 1) ≤ InvPrimePow₂ p n := by
  apply zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  push_cast; omega

theorem padicInt_norm_add_le_of_le {a b : ℤ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (PadicInt.nonarchimedean a b).trans (max_le ha hb)

theorem padicInt_norm_sub_le_of_le {a b : ℤ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]; exact padicInt_norm_add_le_of_le ha (by rwa [norm_neg])

theorem padicInt_norm_sub_le_iff_of_norm_sub_le {y a z : ℤ_[p]} {r : ℝ} (h : ‖a - z‖ ≤ r) : ‖y - a‖ ≤ r ↔ ‖y - z‖ ≤ r := by
  constructor
  · intro hy
    have e : y - z = (y - a) + (a - z) := by ring
    rw [e]; exact padicInt_norm_add_le_of_le hy h
  · intro hy
    have e : y - a = (y - z) - (a - z) := by ring
    rw [e]; exact padicInt_norm_sub_le_of_le hy h

section Lattice
variable {ι : Type} [Fintype ι]

theorem gc_cell_eq (n : ℕ) (a : Lat p ι) :
    cell p n a = Set.univ.pi fun i => Metric.closedBall (a i) (InvPrimePow₂ p n) := by
  ext x
  simp [cell, Set.mem_pi, Metric.mem_closedBall, dist_eq_norm]

theorem gc_cell_open (n : ℕ) (a : Lat p ι) : IsOpen (cell p n a) := by
  rw [gc_cell_eq]
  exact isOpen_set_pi Set.finite_univ fun i _ =>
    IsUltrametricDist.isOpen_closedBall _ (zero_lt_invPrimePow n).ne'

theorem gc_cell_lc (n : ℕ) (a : Lat p ι) :
    IsLocallyConstant fun x : Lat p ι => if x ∈ cell p n a then (1 : ℂ_[p]) else 0 := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨cell p n x, gc_cell_open n x, fun i => by simpa using (zero_lt_invPrimePow (p := p) n).le, ?_⟩
  intro x' hx'
  have key : x' ∈ cell p n a ↔ x ∈ cell p n a := by
    simp only [cell]
    refine forall_congr' fun i => ?_
    rw [norm_sub_rev (x' i), norm_sub_rev (x i)]
    exact padicInt_norm_sub_le_iff_of_norm_sub_le (hx' i)
  by_cases hx : x ∈ cell p n a
  · rw [if_pos hx, if_pos (key.2 hx)]
  · rw [if_neg hx, if_neg fun h => hx (key.1 h)]

def cellIndicator (n : ℕ) (a : Lat p ι) : LocallyConstant (Lat p ι) ℂ_[p] :=
  ⟨fun x => if x ∈ cell p n a then 1 else 0, gc_cell_lc n a⟩

theorem cellIndicator_apply (n : ℕ) (a x : Lat p ι) :
    cellIndicator n a x = if x ∈ cell p n a then 1 else 0 := rfl

theorem cellIndicator_ind (n : ℕ) (a : Lat p ι) : IsInd p (cellIndicator n a) (cell p n a) := by
  intro x
  rw [cellIndicator_apply]
  exact ⟨fun h => if_pos h, fun h => if_neg h⟩

theorem gc_level (f : LocallyConstant (Lat p ι) ℂ_[p]) :
    ∃ n : ℕ, ∀ x y : Lat p ι, (∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n) → f x = f y := by
  obtain ⟨δ, hδ, hc⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set (Lat p ι)))
    (c := fun v : ℂ_[p] => f ⁻¹' {v}) isCompact_univ
    (fun v => f.isLocallyConstant {v})
    (fun x _ => Set.mem_iUnion.2 ⟨f x, rfl⟩)
  have hp1 : ((p : ℝ)⁻¹) < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hp1
  refine ⟨n, fun x y hxy => ?_⟩
  have hPn : InvPrimePow₂ p n = ((p : ℝ)⁻¹) ^ n := by
    simp [InvPrimePow₂, zpow_neg, zpow_natCast, inv_pow]
  obtain ⟨v, hv⟩ := hc x (Set.mem_univ x)
  have hy : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt (hxy i) (hPn ▸ hn)
  have h1 : f x = v := hv (Metric.mem_ball_self hδ)
  have h2 : f y = v := hv hy
  rw [h1, h2]

variable [DecidableEq ι]

def gc_reps (n : ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (p ^ n)

def gc_emb (a : ι → ℕ) : Lat p ι := fun i => ((a i : ℕ) : ℤ_[p])

def gc_rep (n : ℕ) (x : Lat p ι) : ι → ℕ := fun i => (x i).appr n

theorem gc_rep_mem (n : ℕ) (x : Lat p ι) : gc_rep n x ∈ gc_reps (p := p) n := by
  simp only [gc_reps, Fintype.mem_piFinset, Finset.mem_range]
  intro i; exact PadicInt.appr_lt _ _

theorem gc_rep_cell (n : ℕ) (x : Lat p ι) : x ∈ cell p n (gc_emb (gc_rep n x)) := by
  intro i
  have := PadicInt.appr_spec n (x i)
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at this
  exact this

theorem gc_rep_unique (n : ℕ) (x : Lat p ι) (b : ι → ℕ) (hb : b ∈ gc_reps (p := p) n)
    (hx : x ∈ cell p n (gc_emb b)) : b = gc_rep n x := by
  funext i
  simp only [gc_reps, Fintype.mem_piFinset, Finset.mem_range] at hb
  have h1 : ‖x i - ((b i : ℕ) : ℤ_[p])‖ ≤ InvPrimePow₂ p n := hx i
  have h2 : ‖x i - (((x i).appr n : ℕ) : ℤ_[p])‖ ≤ InvPrimePow₂ p n := gc_rep_cell n x i
  have h3 : ‖(((b i : ℤ) - ((x i).appr n : ℤ) : ℤ) : ℤ_[p])‖ ≤ InvPrimePow₂ p n := by
    have e : ((((b i : ℤ) - ((x i).appr n : ℤ) : ℤ)) : ℤ_[p]) =
        (x i - (((x i).appr n : ℕ) : ℤ_[p])) - (x i - ((b i : ℕ) : ℤ_[p])) := by
      push_cast; ring
    rw [e]; exact padicInt_norm_sub_le_of_le h2 h1
  rw [PadicInt.norm_int_le_pow_iff_dvd] at h3
  have h4 : (x i).appr n ≡ b i [MOD p ^ n] := by
    rw [Nat.modEq_iff_dvd]; push_cast; exact h3
  exact (h4.eq_of_lt_of_lt (PadicInt.appr_lt _ _) (hb i)).symm

theorem gc_sum_apply {α X : Type} [TopologicalSpace X] (s : Finset α) (c : α → ℂ_[p])
    (e : α → LocallyConstant X ℂ_[p]) (x : X) :
    (∑ a ∈ s, c a • e a) x = ∑ a ∈ s, c a * e a x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]
    simp

theorem gc_decomp (n : ℕ) (f : LocallyConstant (Lat p ι) ℂ_[p])
    (hf : ∀ x y : Lat p ι, (∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n) → f x = f y) (x : Lat p ι) :
    f x = ∑ a ∈ gc_reps (p := p) n, f (gc_emb a) * cellIndicator n (gc_emb a) x := by
  rw [Finset.sum_eq_single (gc_rep n x)]
  · rw [cellIndicator_apply, if_pos (gc_rep_cell n x), mul_one]
    exact hf _ _ (gc_rep_cell n x)
  · intro b hb hne
    rw [cellIndicator_apply, if_neg, mul_zero]
    intro hx; exact hne (gc_rep_unique n x b hb hx)
  · intro h; exact absurd (gc_rep_mem n x) h

end Lattice

section Group
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem gc_ext_lc {h : ℕ} (W : Subgroup F) (hW : IsOpen (W : Set F)) (π : F → Lat p (Fin h))
    (hπ : ContinuousOn π W) (f : LocallyConstant (Lat p (Fin h)) ℂ_[p]) :
    IsLocallyConstant fun x => if x ∈ W then f (π x) else 0 := by
  intro s
  have hWc : IsOpen ((W : Set F)ᶜ) := (Subgroup.isClosed_of_isOpen W hW).isOpen_compl
  have h1 : IsOpen ((W : Set F) ∩ π ⁻¹' (f ⁻¹' s)) :=
    hπ.isOpen_inter_preimage hW (f.isLocallyConstant s)
  by_cases h0 : (0 : ℂ_[p]) ∈ s
  · have e : (fun x => if x ∈ W then f (π x) else 0) ⁻¹' s =
        ((W : Set F) ∩ π ⁻¹' (f ⁻¹' s)) ∪ (W : Set F)ᶜ := by
      ext x; by_cases hx : x ∈ W <;> simp [hx, h0]
    rw [e]; exact h1.union hWc
  · have e : (fun x => if x ∈ W then f (π x) else 0) ⁻¹' s =
        ((W : Set F) ∩ π ⁻¹' (f ⁻¹' s)) := by
      ext x; by_cases hx : x ∈ W <;> simp [hx, h0]
    rw [e]; exact h1

def gc_ext {h : ℕ} (W : Subgroup F) (hW : IsOpen (W : Set F)) (π : F → Lat p (Fin h))
    (hπ : ContinuousOn π W) :
    LocallyConstant (Lat p (Fin h)) ℂ_[p] →ₗ[ℂ_[p]] LocallyConstant F ℂ_[p] where
  toFun f := ⟨fun x => if x ∈ W then f (π x) else 0, gc_ext_lc W hW π hπ f⟩
  map_add' f g := by
    ext x; by_cases hx : x ∈ W <;> simp [hx]
  map_smul' c f := by
    ext x; by_cases hx : x ∈ W <;> simp [hx]

theorem gc_ext_apply {h : ℕ} (W : Subgroup F) (hW : IsOpen (W : Set F)) (π : F → Lat p (Fin h))
    (hπ : ContinuousOn π W) (f : LocallyConstant (Lat p (Fin h)) ℂ_[p]) (x : F) :
    gc_ext W hW π hπ f x = if x ∈ W then f (π x) else 0 := rfl

theorem gc_ind {h : ℕ} {W : Subgroup F} {π : F → Lat p (Fin h)}
    {f : LocallyConstant (Lat p (Fin h)) ℂ_[p]} {g : LocallyConstant F ℂ_[p]}
    {S : Set (Lat p (Fin h))} (hg : ∀ x, g x = if x ∈ W then f (π x) else 0)
    (hf : IsInd p f S) : IsInd p g {x | x ∈ W ∧ π x ∈ S} := by
  intro x
  rw [hg x]
  by_cases hx : x ∈ W
  · simp only [hx, if_true, Set.mem_ofPred_eq, true_and]
    exact hf (π x)
  · simp [hx]

theorem gc_ind_congr {X : Type} [TopologicalSpace X] {g : LocallyConstant X ℂ_[p]}
    {S S' : Set X} (h : ∀ x, x ∈ S ↔ x ∈ S') (hg : IsInd p g S) : IsInd p g S' := by
  intro x; rw [← h x]; exact hg x

variable {h : ℕ} {W : Subgroup F} {π : F → Lat p (Fin h)}

theorem gc_pi_one (hadd : ∀ x ∈ W, ∀ y ∈ W, π (x * y) = π x + π y) : π 1 = 0 := by
  have e := hadd 1 W.one_mem 1 W.one_mem
  simp only [mul_one] at e
  exact (left_eq_add.1 e)

theorem gc_pi_inv (hadd : ∀ x ∈ W, ∀ y ∈ W, π (x * y) = π x + π y) {x : F} (hx : x ∈ W) :
    π x⁻¹ = -π x := by
  have e := hadd x⁻¹ (W.inv_mem hx) x hx
  rw [inv_mul_cancel, gc_pi_one hadd] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem gc_pi_div (hadd : ∀ x ∈ W, ∀ y ∈ W, π (x * y) = π x + π y) {d x : F} (hd : d ∈ W)
    (hx : x ∈ W) : π (d⁻¹ * x) = π x - π d := by
  rw [hadd _ (W.inv_mem hd) _ hx, gc_pi_inv hadd hd]; abel

theorem gc_pi_pow (hadd : ∀ x ∈ W, ∀ y ∈ W, π (x * y) = π x + π y) {d : F} (hd : d ∈ W)
    (k : ℕ) : π (d ^ k) = (k : ℤ_[p]) • π d := by
  induction k with
  | zero => simp [gc_pi_one hadd]
  | succ k ih =>
    rw [pow_succ, hadd _ (W.pow_mem hd k) _ hd, ih]
    push_cast; rw [add_smul, one_smul]

def gc_lev (hadd : ∀ x ∈ W, ∀ y ∈ W, π (x * y) = π x + π y) (n : ℕ) : Subgroup F where
  carrier := {x | x ∈ W ∧ ∀ i, ‖π x i‖ ≤ InvPrimePow₂ p n}
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨W.mul_mem hx hy, fun i => ?_⟩
    rw [hadd x hx y hy, Pi.add_apply]
    exact padicInt_norm_add_le_of_le (hx' i) (hy' i)
  one_mem' := ⟨W.one_mem, fun i => by rw [gc_pi_one hadd]; simpa using (zero_lt_invPrimePow (p := p) n).le⟩
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨W.inv_mem hx, fun i => ?_⟩
    rw [gc_pi_inv hadd hx, Pi.neg_apply, norm_neg]
    exact hx' i

variable (hadd : ∀ x ∈ W, ∀ y ∈ W, π (x * y) = π x + π y)
include hadd

theorem gc_mem_lev (n : ℕ) (x : F) :
    x ∈ gc_lev hadd n ↔ x ∈ W ∧ ∀ i, ‖π x i‖ ≤ InvPrimePow₂ p n := Iff.rfl

theorem gc_coset (n : ℕ) {d : F} (hd : d ∈ W) (x : F) :
    d⁻¹ * x ∈ gc_lev hadd n ↔ x ∈ W ∧ ∀ i, ‖π x i - π d i‖ ≤ InvPrimePow₂ p n := by
  rw [gc_mem_lev]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x ∈ W := (Subgroup.mul_mem_cancel_left W (W.inv_mem hd)).1 h1
    refine ⟨hx, fun i => ?_⟩
    have := h2 i
    rwa [gc_pi_div hadd hd hx, Pi.sub_apply] at this
  · rintro ⟨hx, h2⟩
    refine ⟨W.mul_mem (W.inv_mem hd) hx, fun i => ?_⟩
    rw [gc_pi_div hadd hd hx, Pi.sub_apply]
    exact h2 i

theorem gc_lev_open (hW : IsOpen (W : Set F)) (hπ : ContinuousOn π W) (n : ℕ) :
    IsOpen (gc_lev hadd n : Set F) := by
  have e : (gc_lev hadd n : Set F) =
      (W : Set F) ∩ π ⁻¹' (Set.univ.pi fun _ => Metric.closedBall (0 : ℤ_[p]) (InvPrimePow₂ p n)) := by
    ext x
    simp only [SetLike.mem_coe, gc_mem_lev, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_const, Metric.mem_closedBall, dist_zero_right]
  rw [e]
  exact hπ.isOpen_inter_preimage hW (isOpen_set_pi Set.finite_univ fun i _ =>
    IsUltrametricDist.isOpen_closedBall _ (zero_lt_invPrimePow n).ne')

theorem gc_lev_norm (n : ℕ) {d : F} (hd : d ∈ W) :
    d ∈ Subgroup.normalizer ((gc_lev hadd n : Subgroup F) : Set F) := by
  rw [Subgroup.mem_normalizer_iff]
  intro k
  simp only [gc_mem_lev]
  have e1 : d * k * d⁻¹ ∈ W ↔ k ∈ W := by
    rw [Subgroup.mul_mem_cancel_right W (W.inv_mem hd), Subgroup.mul_mem_cancel_left W hd]
  have e2 : ∀ hk : k ∈ W, π (d * k * d⁻¹) = π k := by
    intro hk
    rw [hadd _ (W.mul_mem hd hk) _ (W.inv_mem hd), hadd _ hd _ hk, gc_pi_inv hadd hd]
    abel
  constructor
  · rintro ⟨hk, h2⟩
    exact ⟨e1.2 hk, fun i => by rw [e2 hk]; exact h2 i⟩
  · rintro ⟨hk, h2⟩
    have hk' := e1.1 hk
    exact ⟨hk', fun i => by have := h2 i; rwa [e2 hk'] at this⟩

end Group
end
end AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
