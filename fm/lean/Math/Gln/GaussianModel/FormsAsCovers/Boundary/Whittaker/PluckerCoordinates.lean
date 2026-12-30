import Gln.GaussianModel.AllRanks.CuspForms.Whittaker.BlockSubgroups
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.UnipotentGroup

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix Grand.Cusp.Bessel
variable {n m m' : ℕ} {R S : Type} [CommRing R] [CommRing S] {γ : GL (Fin n) R} {k l : Fin n}

theorem row_mul (h : ∀ j ≤ k, γ k j = if k = j then 1 else 0) {δ : GL (Fin n) R} {j} (z : ∀ i > k, δ i j = 0) : (γ * δ) k j = δ k j := by
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single k _ (by simp), h k le_rfl, ite_eq_left rfl, one_mul]
  intro i _ ne
  obtain l | l := ne.lt_or_gt
  · rw [h i l.le, ite_eq_right ne.symm, zero_mul]
  · rw [z i l, mul_zero]

variable (n R) in
def pinned (m : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {γ | ∀ i : Fin n, m ≤ i → ∀ j ≤ i, γ i j = if i = j then 1 else 0}
  one_mem' _ _ _ _ := one_apply
  mul_mem' a b i l j p := (row_mul (a i l) fun x q => (b x (by omega) j (by omega)).trans (ite_eq_right (by omega))).trans (b i l j p)
  inv_mem' {γ} a i := by
    induction i using WellFoundedGT.induction with | ind i h
    intro l j p
    rw [← row_mul (a i l) fun x q => (h x q (by omega) j (by omega)).trans (ite_eq_right (by omega)), mul_inv_cancel]; exact one_apply

theorem pinned_mono (l : m ≤ m') : pinned n R m ≤ pinned n R m' := fun _ h i p => h i (l.trans p)

theorem map_mem_pinned (f : R →+* S) (h : γ ∈ pinned n R m) : GeneralLinearGroup.map f γ ∈ pinned n S m := fun i l j p => by
  simp [h i l j p]

theorem block_le_pinned : block n R m ≤ pinned n R m := fun _ h i l j _ => mem_block.1 h i j (.inl l)

theorem upper_mem_pinned (y) : upper y ∈ pinned n R m := fun i _ j p => by
  obtain rfl | p := p.eq_or_lt
  · simp
  · rw [upper_of_lt _ p, ite_eq_right p.ne']

theorem column_mem_pinned (x) : column k x ∈ pinned n R m := fun i _ j p => by rw [column_apply, ite_eq_right (c := _ ∧ _) (by omega), add_zero]

theorem exists_upper (h : γ ∈ pinned n R 0) : ∃ y, upper y = γ :=
  ⟨_, upper_entries (fun i j l => (h i zero_le j l.le).trans (ite_eq_right l.ne')) fun i => (h i zero_le i le_rfl).trans (ite_eq_left rfl)⟩

theorem vecMul_pinned (h : γ ∈ pinned n R m) {v : Fin n → R} {j} (z : ∀ i : Fin n, i < m ∨ i < j → v i = 0) : (v ᵥ* γ.1) j = v j := by
  rw [← congrFun (vecMul_one v) j]
  simp only [vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases c : i < m ∨ i < j
  · simp [z i c]
  · exact congrArg _ (h i (by omega) j (by omega))

theorem vecMul_congr (h : γ ∈ pinned n R m) {v w : Fin n → R} (e : ∀ i : Fin n, i < m → v i = w i) {j : Fin n} (l : j < m) : (v ᵥ* γ.1) j = (w ᵥ* γ.1) j := by
  have := vecMul_pinned h (v := v - w) (j := j) fun i p => sub_eq_zero.2 (e i (by omega))
  simpa [sub_vecMul, e j l, sub_eq_zero] using this

theorem cut_eq_iff {v w : Fin n → R} : cut k v = cut k w ↔ ∀ i < k, v i = w i := by simp only [funext_iff, cut]; grind

@[simp] theorem cut_cut (v : Fin n → R) : cut k (cut k v) = cut k v := cut_eq_iff.2 fun _ l => ite_eq_left l

theorem cut_vecMul (h : γ ∈ pinned n R k) (v) : cut k (cut k v ᵥ* γ.1) = cut k (v ᵥ* γ.1) :=
  cut_eq_iff.2 fun _ => vecMul_congr h (cut_eq_iff.1 (cut_cut v))

theorem cut_single (h : l < k) (a : R) : cut k (Pi.single l a) = Pi.single l a := by ext; simp only [cut, Pi.single_apply]; grind

theorem mem_pinned_step (e : l.1 + 1 = k) : γ ∈ pinned n R l ↔ γ ∈ pinned n R k ∧ cut k (γ.1 l) = Pi.single l 1 := by
  rw [← cut_single (k := k) (by omega), cut_eq_iff]
  refine ⟨fun h => ⟨pinned_mono (by omega) h, fun i p => by simp [h l le_rfl i (by omega), Pi.single_apply, eq_comm]⟩, fun h i p j q => ?_⟩
  obtain rfl | ne := eq_or_ne l i
  · simp [h.2 j (by omega), Pi.single_apply, eq_comm]
  · exact h.1 i (by omega) j q

theorem pinned_le {H : Subgroup (GL (Fin n) R)} (b : block n R m ≤ H) (c : ∀ j : Fin n, m ≤ j → ∀ x, column j x ∈ H) : pinned n R m ≤ H := by
  suffices ∀ j ≤ n, ∀ γ ∈ pinned n R m, γ ∈ block n R j → γ ∈ H from fun γ h => this n le_rfl γ h fun i l => by omega
  intro j
  induction j with
  | zero => exact fun _ _ _ h => b (block_mono zero_le h)
  | succ j ih =>
    intro l γ p h
    obtain s | s := lt_or_ge j m
    · exact b (block_mono s h)
    obtain ⟨v, -, q⟩ := exists_column_mul (l := ⟨j, l⟩) h <| funext fun i => by
      have : γ ⟨j, l⟩ i = if ⟨j, l⟩ = i then 1 else 0 := (le_or_gt i ⟨j, l⟩).elim (p _ s i) fun x => mem_block.1 h _ _ (.inr x)
      simp [this, Pi.single_apply, eq_comm]
    exact (H.mul_mem_cancel_left (c ⟨j, l⟩ s v)).1 (ih (by omega) _ (mul_mem (column_mem_pinned v) p) q)

section
variable {E : Type} [Field E]

variable (E) in
abbrev Frequency₂ (k : Fin n) : Type := {ξ : Fin n → E // ξ ≠ 0 ∧ cut k ξ = ξ}

theorem exists_row (h : l < k) (ξ : Frequency₂ E k) : ∃ γ ∈ block n E k, γ.1 l = ξ := by
  have move (i) (η : Fin n → E) (ne : cut k η i ≠ 0) : ∃ γ ∈ block n E k, Pi.single i 1 ᵥ* γ.1 = cut k η := by
    refine ⟨.mkOfDetNeZero (updateRow 1 i (cut k η)) (by simpa [← cramer_transpose_apply]), mem_block.2 fun a b p => ?_, by simp; exact updateRow_self⟩
    show updateRow 1 i (cut k η) a b = _
    simp only [updateRow_apply, one_apply, cut] at ne ⊢; grind
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ξ.2.1
  rw [← ξ.2.2] at ne
  obtain ⟨a, ma, ea⟩ := move l 1 (by simpa [cut])
  obtain ⟨b, mb, eb⟩ := move i 1 (by simp [cut] at ne ⊢; exact ne.1)
  obtain ⟨c, mc, ec⟩ := move i ξ ne
  refine ⟨a * b⁻¹ * c, mul_mem (mul_mem ma (inv_mem mb)) mc, (single_one_vecMul ..).symm.trans ?_⟩
  rw [mul_assoc, Units.val_mul, ← vecMul_vecMul, ea, ← eb, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_left, ec, ξ.2.2]

variable (e : l.1 + 1 = k)

def rep (ξ : Frequency₂ E k) : GL (Fin n) E := (exists_row (l := l) (by omega) ξ).choose

theorem rep_mem (ξ : Frequency₂ E k) : rep e ξ ∈ block n E k := (exists_row (l := l) (by omega) ξ).choose_spec.1

theorem rep_row (ξ : Frequency₂ E k) : (rep e ξ).1 l = ξ := (exists_row (l := l) (by omega) ξ).choose_spec.2

variable (E) in
def cosets : Frequency₂ E k × pinned n E l ≃ pinned n E k :=
  .ofBijective (fun x => ⟨x.2 * rep e x.1, mul_mem ((mem_pinned_step e).1 x.2.2).1 (block_le_pinned (rep_mem e _))⟩) <| by
    have row (γ δ : GL (Fin n) E) (m : δ ∈ pinned n E k) : cut k ((γ * δ).1 l) = cut k (cut k (γ.1 l) ᵥ* δ.1) := (cut_vecMul m _).symm
    have one : cut k ((1 : GL (Fin n) E).1 l) = Pi.single l 1 := ((mem_pinned_step e).1 (one_mem _)).2
    have m (ξ : Frequency₂ E k) := block_le_pinned (rep_mem e ξ)
    have back (x : Frequency₂ E k × pinned n E l) : cut k ((x.2.1 * rep e x.1).1 l) = x.1 := by
      rw [row _ _ (m _), ((mem_pinned_step e).1 x.2.2).2, single_one_vecMul]; exact (congrArg _ (rep_row e _)).trans x.1.2.2
    refine ⟨fun x y h => ?_, fun δ => ?_⟩
    · replace h := Subtype.mk.inj h
      have : x.1 = y.1 := Subtype.ext (by rw [← back, h, back])
      exact Prod.ext this (by simpa [this] using h)
    · let ξ : Frequency₂ E k := ⟨cut k (δ.1.1 l), fun z => by
        have := row δ _ (inv_mem δ.2)
        rw [mul_inv_cancel, one, z] at this
        simpa [cut] using congrFun this l, cut_cut _⟩
      refine ⟨(ξ, ⟨δ * (rep e ξ)⁻¹, (mem_pinned_step e).2 ⟨mul_mem δ.2 (inv_mem (m ξ)), ?_⟩⟩), by simp⟩
      rw [← one, ← mul_inv_cancel (rep e ξ), row _ _ (inv_mem (m ξ)), row _ _ (inv_mem (m ξ)), rep_row, ξ.2.2]

end

def mixed (k : Fin n) (g : GL (Fin n) R) (σ : Fin n → Fin n) : Matrix (Fin n) (Fin n) R := of fun j => if j < k then Pi.single (σ j) 1 else g.1 j

def wedge (k : Fin n) (g : GL (Fin n) R) : Matrix (Fin n) (Fin n × (Fin n → Fin n)) R :=
  of fun j p => if p.1 < k then (g.1 * (mixed k g p.2).adjugate) j p.1 else 0

theorem wedge_of_le (g : GL (Fin n) R) {j} (h : k ≤ j) (p) : wedge k g j p = 0 := by
  refine ite_eq_right_iff.2 fun l => .trans ?_ ((congrFun₂ (mul_adjugate (mixed k g p.2)) j p.1).trans (by simp [(l.trans_le h).ne']))
  simp [mul_apply, mixed, h.not_gt]

theorem cut_wedge (g : GL (Fin n) R) (v) : cut k v ᵥ* wedge k g = v ᵥ* wedge k g :=
  funext fun p => by
    simp only [vecMul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by obtain h | h := lt_or_ge j k <;> simp [cut, h, wedge_of_le]

theorem wedge_mul (h : γ ∈ pinned n R k) (g) : wedge k (γ * g) = γ.1 * wedge k g := by
  let u := upper fun p : Above n => if p.1.1 < k then 0 else γ p.1.1 p.1.2
  have r (i j) : u i j = if i < k then (1 : Matrix _ _ R) i j else γ i j := by
    have := h i
    simp only [u, upper_apply, one_apply]; grind
  have m (σ) : mixed k (γ * g) σ = u.1 * mixed k g σ := by
    ext i j
    by_cases l : i < k
    · simp [mul_apply, r, l, one_apply, mixed]
    simp only [mul_apply, r, mixed, of_apply, l, ite_false, Units.val_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with c
    · rw [h i (by omega) x (by omega), ite_eq_right (by omega), zero_mul, zero_mul]
    · rfl
  ext j ⟨i, σ⟩
  by_cases l : i < k
  swap; · simp [wedge, mul_apply, l]
  have c (X : Matrix (Fin n) (Fin n) R) : (X * u.1) j i = X j i := by
    rw [← congrFun₂ (mul_one X) j i, mul_apply, mul_apply]
    refine Finset.sum_congr rfl fun x _ => congrArg _ ((r ..).trans (ite_eq_left_iff.2 fun _ => h x (by omega) i (by omega)))
  rw [wedge, of_apply, ite_eq_left l, ← c (_ * _), m, adjugate_mul_distrib, mul_assoc, mul_assoc, adjugate_mul, det_coe_upper, one_smul, mul_one, Units.val_mul,
    mul_assoc, mul_apply, mul_apply]
  simp only [wedge, of_apply, l, ite_true]

theorem wedge_row (h : γ ∈ pinned n R k) (g j) : wedge k (γ * g) j = cut k (γ.1 j) ᵥ* wedge k g := by rw [wedge_mul h, cut_wedge]; rfl

theorem wedge_eq (h : γ ∈ pinned n R k) (c : ∀ i, ∀ j < k, γ i j = (1 : GL (Fin n) R) i j) (g) : wedge k (γ * g) = wedge k g :=
  funext fun i => by rw [wedge_row h, cut_eq_iff.2 (c i), ← wedge_row (one_mem _), one_mul]

def unwedge (k : Fin n) (g : GL (Fin n) R) (x : Fin n × (Fin n → Fin n) → R) (i : Fin n) : R :=
  g⁻¹.1.det * ∑ σ, (∏ j, if j < k ∧ j ≠ i then g j (σ j) else (1 : Matrix _ _ R) j (σ j)) * x (i, σ)

theorem unwedge_wedge (g : GL (Fin n) R) (v) : unwedge k g (v ᵥ* wedge k g) = cut k v := funext fun i => by
  by_cases l : i < k
  swap; · simp [unwedge, wedge, vecMul, dotProduct, cut, l]
  have d (A : Matrix (Fin n) (Fin n) R) (w) : (w ᵥ* A.adjugate) i = (A.updateRow i w).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
  have w (σ) : (v ᵥ* wedge k g) (i, σ) = ((mixed k g σ).updateRow i (v ᵥ* g.1)).det := by
    rw [← d, vecMul_vecMul]; simp [wedge, vecMul, l]
  let a (j s) := if j < k ∧ j ≠ i then g j s else (1 : Matrix _ _ R) j s
  let b (j s) := (mixed k g fun _ => s).updateRow i (v ᵥ* g.1) j
  have s : (fun j => ∑ s, a j s • b j s) = g.1.updateRow i (v ᵥ* g.1) := by
    ext j x
    by_cases p : j = i <;> by_cases q : j < k <;> simp [a, b, p, q, one_apply, mixed, Pi.single_apply, ite_apply]
  have := (detRowAlternating (n := Fin n) (R := R)).toMultilinearMap.map_sum fun j s => a j s • b j s
  simp only [s, MultilinearMap.map_smul_univ] at this
  have e (σ : Fin n → Fin n) : (fun j => b j (σ j)) = (mixed k g σ).updateRow i (v ᵥ* g.1) := by ext j x; simp [b, updateRow_apply, mixed]
  simp only [e] at this
  simp only [unwedge, w]
  refine (congrArg _ (this.symm.trans (d ..).symm)).trans ?_
  rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← det_mul, Units.inv_mul]
  simp [cut, l]

variable [TopologicalSpace R] [IsTopologicalRing R]

@[fun_prop] theorem continuous_wedge : Continuous (wedge (R := R) k) := continuous_matrix fun j p => .if_const _
  ((Units.continuous_val.mul (Continuous.matrix_adjugate (continuous_pi fun i =>
    .if_const _ continuous_const (continuous_pi fun x => Units.continuous_val.matrix_elem i x)))).matrix_elem j p.1) continuous_const

theorem continuous_unwedge : Continuous (unwedge (R := R) k).uncurry := continuous_pi fun _ =>
  (Units.continuous_coe_inv.comp continuous_fst).matrix_det.mul <| continuous_finsetSum _ fun _ _ =>
    (continuous_finsetProd _ fun _ _ => .if_const _ ((Units.continuous_val.comp continuous_fst).matrix_elem ..) continuous_const).mul (by fun_prop)

end FormsAsCovers.Boundary.Whittaker
