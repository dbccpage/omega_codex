import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.Hurwitz

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers.Hurwitz
open Function

open MulAction SurfaceGroup

variable {B ι : Type} [Group B] {U : Subgroup B} {z : ι → U} {m : System ι U} {x : B}

theorem exists_reorder {z : ι → B} {l l' : List ι} (h : l.Perm l') {w : List B}
    (hw : l.Forall₂ (fun i => IsConj (z i)) w) : ∃ w', l'.Forall₂ (fun i => IsConj (z i)) w' ∧
      w'.prod = w.prod ∧ ∀ H : Subgroup B, (∀ v ∈ w', v ∈ H) → ∀ v ∈ w, v ∈ H := by
  induction h generalizing w with
  | nil => exact ⟨w, hw, rfl, fun _ => id⟩
  | cons i _ ih =>
    obtain ⟨v, w, hv, h, rfl⟩ := List.forall₂_cons_left_iff.1 hw
    obtain ⟨w', h', e, hH⟩ := ih h
    exact ⟨v :: w', .cons hv h', by simp [e], fun H => by simpa only [List.forall_mem_cons] using And.imp_right (hH H)⟩
  | swap i j l =>
    obtain ⟨u, _, hu, h, rfl⟩ := List.forall₂_cons_left_iff.1 hw
    obtain ⟨v, w, hv, h', rfl⟩ := List.forall₂_cons_left_iff.1 h
    refine ⟨(u * v * u⁻¹) :: u :: w, .cons (hv.trans (isConj_iff.2 ⟨u, rfl⟩)) (.cons hu h'),
      by simp [mul_assoc], fun H => ?_⟩
    simp only [List.forall_mem_cons]
    exact fun ⟨hv, hu, hw⟩ => ⟨hu, (mul_mem_cancel_left hu).1 ((mul_mem_cancel_right (inv_mem hu)).1 hv), hw⟩
  | trans _ _ ih ih' =>
    obtain ⟨w₁, h₁, e₁, H₁⟩ := ih hw
    obtain ⟨w₂, h₂, e₂, H₂⟩ := ih' h₁
    exact ⟨w₂, h₂, e₂.trans e₁, fun H h => H₁ H (H₂ H h)⟩

theorem mem_periods_mul {f : B → Prop} {u v : U} (h : u * v * u⁻¹ ∈ periods U f x) : v ∈ periods U f (x * u) := by
  simpa [mem_periods, mul_assoc] using values_mul h u

theorem exists_word (hm : m ∈ products z {↑x}) : ∃ (g : ℕ) (a b : Fin g → U) (l : List ι) (w : List U),
    l.Forall₂ (fun i => IsConj (z i)) w ∧ m.cusps = l ∧ m.weight = 2 * g + l.length ∧
    m.perm x = x * ↑((List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod * w.prod) ∧
    ∀ f, (∀ i, a i ∈ periods U f x ∧ b i ∈ periods U f x) → (∀ v ∈ w, v ∈ periods U f x) → f ∈ m.flat := by
  have key (u v r : U) : move U (x * u) (x * u * v) (x * r) = x * ↑(u * v * u⁻¹ * r) := by
    rw [move, ite_eq_left (by simp)]; simp [mul_assoc]
  induction hm using Submonoid.closure_induction_left with
  | one => exact ⟨0, ![], ![], [], [], by simp⟩
  | mul_left t ht m _ ih =>
    obtain ⟨g, a, b, l, w, hl, hc, hw, hp, hf⟩ := ih
    obtain ⟨hx, hy, h⟩ | ⟨hx, h⟩ := ht
    · exact (h (Eq.trans hy (Eq.symm hx))).elim
    obtain ⟨u, rfl⟩ := sheet_eq_iff.1 hx
    simp only [mul_perm, Equiv.Perm.mul_apply, hp, factor_perm, key, mul_right_inj, Subtype.coe_inj]
    cases h with
    | handle p q =>
      refine ⟨g + 1, Fin.cons (u * p * u⁻¹) a, Fin.cons (u * q * u⁻¹) b, l, w, hl, by simpa,
        by simp [hw]; ring, by simp [mul_assoc], fun f h h' => ⟨?_, hf f (h ·.succ) h'⟩⟩
      have hp := mem_periods_mul (h 0).1
      have hq := mem_periods_mul (h 0).2
      exact ⟨mem_periods.1 (mul_mem (mul_mem (mul_mem hp hq) (inv_mem hp)) (inv_mem hq)), by simp [hp, hq]⟩
    | cusp i =>
      set r := (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod with hr
      refine ⟨g, a, b, i :: l, (r⁻¹ * (u * z i * u⁻¹) * r) :: w, .cons (isConj_iff.2 ⟨r⁻¹ * u, by group⟩) hl,
        by simp [hc], by simp [hw]; ring, by rw [← hr]; simp [mul_assoc],
        fun f h h' => ⟨⟨mem_periods.1 (mem_periods_mul ?_), by simp⟩, hf f h (List.forall_mem_cons.1 h').2⟩⟩
      have : r ∈ periods U f x := list_prod_mem (List.forall_mem_ofFn_iff.2 fun i =>
        mul_mem (mul_mem (mul_mem (h i).1 (h i).2) (inv_mem (h i).1)) (inv_mem (h i).2))
      exact (mul_mem_cancel_left (inv_mem this)).1 ((mul_mem_cancel_right this).1 (h' _ List.mem_cons_self))

theorem IsSurface.exists_surjective (h : IsSurface z {↑x} m) {n : ℕ} {e : Fin n → ι} (he : m.cusps = List.ofFn e) :
    ∃ (g : ℕ) (E : SurfaceGroup g n →* U), Surjective E ∧ (∀ j, IsConj (z (e j)) (E (c j))) ∧
      m.weight = 2 * g + n := by
  obtain ⟨g, a', b', l, w₀, hl, hc, hw, hp, hf⟩ := exists_word h.mem
  have hle : l.Perm (List.ofFn e) := Multiset.coe_eq_coe.1 (hc.symm.trans he)
  obtain ⟨w, hl', hprod, hH⟩ := exists_reorder hle hl
  obtain rfl : n = w.length := by simpa using hl'.length_eq
  rw [h.closed, Equiv.Perm.one_apply, left_eq_mul, OneMemClass.coe_eq_one, ← hprod] at hp
  let E := lift a' b' w.get (by rwa [AnabelianReciprocityLaw.surfaceWord, List.ofFn_get])
  refine ⟨g, E, fun u => ?_, fun j => by simpa [E] using hl'.get (i := j) (by simp) j.2, by simp [hw, hle.length_eq]⟩
  let f (y : B) := ∃ v ∈ E.range, y = x * v
  have hx (u : U) : f (x * u) ↔ u ∈ E.range := by simp only [f, mul_right_inj, Subtype.coe_inj, exists_eq_right']
  have hE : E.range ≤ periods U f x := fun v hv => funext fun u => by
    simp only [values, mul_assoc, ← Subgroup.coe_mul, hx, mul_mem_cancel_left hv]
  have := hf f (fun i => ⟨hE ⟨a i, lift_a ..⟩, hE ⟨b i, lift_b ..⟩⟩)
    (hH _ (List.forall_mem_iff_get.2 fun i => hE ⟨c i, lift_c ..⟩))
  exact (hx u).1 ((h.connected f this _ _ (sheet_mul x 1) (sheet_mul x u)).mp ((hx 1).2 (one_mem _)))

variable (U) in
abbrev Cycles (v : B) := Quotient (orbitRel (Subgroup.zpowers v) (B ⧸ U))

variable (U) in
def cycle (v x : B) : Cycles U v := ⟦x⟧

@[simp] theorem cycle_out {v : B} (κ : Cycles U v) : cycle U v κ.out.out = κ := by simp [cycle]

theorem cycle_eq_iff {v x y : B} : cycle U v y = cycle U v x ↔ ∃ k : ℤ, (y : B ⧸ U) = ↑(v ^ k * x) :=
  Quotient.eq.trans (Subgroup.exists_zpowers.trans (exists_congr fun _ => eq_comm))

theorem conj_zpow_mem_iff {v t : B} {k : ℤ} :
    t * v ^ k * t⁻¹ ∈ U ↔ (minimalPeriod (v • ·) (↑t⁻¹ : B ⧸ U) : ℤ) ∣ k := by
  rw [← zpow_smul_eq_iff_minimalPeriod_dvd, eq_comm]; simp [QuotientGroup.eq, mul_assoc]

variable (U) in
def loop (v t : B) : U :=
  ⟨t * v ^ (minimalPeriod (v • ·) (↑t⁻¹ : B ⧸ U) : ℤ) * t⁻¹, conj_zpow_mem_iff.2 dvd_rfl⟩

theorem exists_rotation (z : ι → U) (p : ℕ → B) (e : ℕ) (hp : ∀ i ≤ e, ∀ j ≤ e, (p i : B ⧸ U) = p j → i = j) :
    ∃ m ∈ products z .univ, m.weight = e ∧ m.cusps = 0 ∧ (∀ i < e, m.perm (p i) = p (i + 1)) ∧
      m.perm (p e) = p 0 ∧ ∀ y : B, (∀ i ≤ e, (y : B ⧸ U) ≠ p i) → m.perm y = y := by
  induction e with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ e ih =>
    obtain ⟨m, hm, hw, hc, h₁, h₂, h₃⟩ := ih fun i _ j _ => hp i (by omega) j (by omega)
    have ne {i j} (h : i ≤ e + 1 ∧ j ≤ e + 1 ∧ i ≠ j) : (p i : B ⧸ U) ≠ p j := mt (hp i h.1 j h.2.1) h.2.2
    refine ⟨exchange (p 0) (p (e + 1)) * m, mul_mem (IsFactor.mem (.exchange trivial trivial (ne (by omega)))) hm,
      by simp [hw, add_comm], by simpa, fun i hi => ?_, ?_, fun y hy => ?_⟩ <;>
      simp only [mul_perm, Equiv.Perm.mul_apply, factor_perm]
    · obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      · rw [h₁ i hi, move_of_ne (ne (by omega)) (ne (by omega))]
      · rw [h₂, move_left]
    · rw [h₃ _ fun i _ => ne (by omega), move_right (ne (by omega))]
    · rw [h₃ _ fun i _ => hy i (by omega), move_of_ne (hy _ (by omega)) (hy _ le_rfl)]

variable [U.FiniteIndex]

theorem exists_cycle {v : B} {j : ι} (hj : z j = loop U v x⁻¹) : ∃ m ∈ products z .univ,
    m.weight = minimalPeriod (v • ·) (x : B ⧸ U) ∧ m.cusps = {j} ∧
    (∀ y, cycle U v y = cycle U v x → m.perm y = v * y) ∧ ∀ y, cycle U v y ≠ cycle U v x → m.perm y = y := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_one_of_ne_zero
    (minimalPeriod_pos_of_mem_periodicPts ((MulAction.injective v).mem_periodicPts (x : B ⧸ U))).ne'
  have inj (i) (hi : i ≤ e) (j) (hj : j ≤ e) (h : ((v ^ i * x : B) : B ⧸ U) = ↑(v ^ j * x)) : i = j :=
    (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := (v • ·)) (x := (x : B ⧸ U)) (by omega) (by omega)).1 (by simpa)
  obtain ⟨m, hm, hw, hc, h₁, h₂, h₃⟩ := exists_rotation z (v ^ · * x) e inj
  have fix {y : B} (h : (y : B ⧸ U) ≠ ↑(v ^ 0 * x)) : move U x (x * z j) y = y :=
    move_of_ne (by simpa using h) (by simpa using h)
  refine ⟨_ * m, mul_mem (IsFactor.mem (.block (x := x) trivial (.cusp j))) hm, by simp [hw, he, add_comm],
    by simp [hc], fun y hy => ?_, fun y hy => ?_⟩ <;> simp only [mul_perm, Equiv.Perm.mul_apply, factor_perm]
  · obtain ⟨k, hk⟩ := cycle_eq_iff.1 hy
    obtain ⟨i, hi, hik⟩ : ∃ i ≤ e, k % (e + 1 : ℕ) = i := by
      have := Int.emod_nonneg k (b := (e + 1 : ℕ)) (by omega)
      have := Int.emod_lt_of_pos k (b := (e + 1 : ℕ)) (by omega)
      exact ⟨(k % (e + 1 : ℕ)).toNat, by omega, by omega⟩
    have := hk.trans (zpow_smul_mod_minimalPeriod v (x : B ⧸ U) k).symm
    rw [he, hik, zpow_natCast] at this
    obtain ⟨u, rfl⟩ := (sheet_eq_iff (x := v ^ i * x)).1 this
    rw [m.perm_mul, move_mul]
    obtain hi | rfl := hi.lt_or_eq
    · rw [h₁ i hi, fix (mt (inj _ hi 0 (by omega)) (by omega))]; simp only [pow_succ', mul_assoc]
    · rw [h₂, pow_zero, one_mul, move_left, hj]; simp only [loop, inv_inv, he]; group
  · have (i : ℕ) : (y : B ⧸ U) ≠ ↑(v ^ i * x) := fun h => hy (cycle_eq_iff.2 ⟨i, by simpa⟩)
    rw [h₃ y fun i _ => this i, fix (this 0)]

theorem exists_product {v : B} [Fintype (Cycles U v)] (j : Cycles U v → ι) (hj : ∀ κ, z (j κ) = loop U v κ.out.out⁻¹) :
    ∃ m ∈ products z .univ, m.weight = U.index ∧ m.cusps = Finset.univ.val.map j ∧ ∀ y, m.perm y = v * y := by
  classical
  suffices ∀ T : Finset (Cycles U v), ∃ m ∈ products z .univ, m.weight = ∑ κ ∈ T, minimalPeriod (v • ·) κ.out ∧
      m.cusps = T.val.map j ∧ ∀ y, m.perm y = if cycle U v y ∈ T then v * y else y by
    simpa [U.index_eq_sum_minimalPeriod v] using this .univ
  intro T
  induction T using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | cons κ T hκ ih =>
    obtain ⟨m, hm, hw, hc, h⟩ := ih
    obtain ⟨n, hn, hw', hc', h₁, h₂⟩ := exists_cycle (hj κ)
    refine ⟨n * m, mul_mem hn hm, by simp [hw, hw', hκ], by simp [hc, hc', hκ], fun y => ?_⟩
    have : cycle U v (v * y) = cycle U v y := cycle_eq_iff.2 ⟨1, by simp⟩
    simp only [cycle_out] at h₁ h₂
    simp only [mul_perm, Equiv.Perm.mul_apply, h]
    grind

abbrev Cusp {r : ℕ} (U : Subgroup (SurfaceGroup 0 r)) := Σ i : Fin r, Cycles U (c i)

theorem exists_surjective {r n : ℕ} (U : Subgroup (SurfaceGroup 0 r)) [U.FiniteIndex] (e : Cusp U ≃ Fin n) :
    ∃ (g : ℕ) (E : SurfaceGroup g n →* U), Surjective E ∧
      (∀ i (κ : Cycles U (c i)), IsConj (loop U (c i) κ.out.out⁻¹) (E (c (e ⟨i, κ⟩)))) ∧
      2 * g + n + 2 * U.index = r * U.index + 2 := by
  have := Fintype.ofFinite (_ ⧸ U)
  have (i : Fin r) := Fintype.ofFinite (Cycles U (c i))
  obtain ⟨z, hz⟩ : ∃ z : Cusp U → U, ∀ i κ, z ⟨i, κ⟩ = loop U (c i) κ.out.out⁻¹ :=
    ⟨fun κ => loop U (c κ.1) κ.2.out.out⁻¹, fun _ _ => by dsimp only⟩
  have key (l : List (Fin r)) : ∃ m ∈ products z .univ, m.weight = l.length * U.index ∧
      m.cusps = Multiset.sigma l (fun _ => Finset.univ.val) ∧ (∀ y, m.perm y = (l.map c).prod * y) ∧
      ∀ f ∈ m.flat, ∀ i ∈ l, ∀ y, f (c i * y) = f y := by
    induction l with
    | nil => exact ⟨1, one_mem _, by simp⟩
    | cons i l ih =>
      obtain ⟨m, hm, hw, hc, hp, hf⟩ := ih
      obtain ⟨m', hm', hw', hc', hp'⟩ := exists_product (z := z) (v := c i) (fun κ => ⟨i, κ⟩) fun _ => hz ..
      exact ⟨m' * m, mul_mem hm' hm, by simp [hw, hw']; ring,
        by rw [mul_cusps, hc, hc', ← Multiset.cons_coe, Multiset.cons_sigma], by simp [hp, hp', mul_assoc],
        fun f h => List.forall_mem_cons.2 ⟨fun y => hp' y ▸ m'.flat_perm f h.1 y, hf f h.2⟩⟩
  obtain ⟨m, hm, hw, hc, hp, hf⟩ := key (.finRange r)
  have : IsSurface z (Finset.univ : Finset (_ ⧸ U)) m := by
    refine ⟨by simpa, Equiv.ext fun y => ?_, fun f h x y _ _ => ?_⟩
    · simpa [hp, AnabelianReciprocityLaw.surfaceWord, List.ofFn_eq_map] using relation (g := 0) (n := r)
    let S : Subgroup (SurfaceGroup 0 r) :=
      { carrier := {v | ∀ y, f (v * y) = f y}
        one_mem' := by simp
        mul_mem' := fun hv hw y => by rw [mul_assoc, hv, hw]
        inv_mem' := fun hv y => by rw [← hv, mul_inv_cancel_left] }
    simpa using mem_of_generators S (by simp) (by simp) (fun i => hf f h i (by simp)) (x * y⁻¹) y
  obtain ⟨x, m', h, hc', hw'⟩ := this.exists_one_sheet Finset.univ_nonempty
  obtain ⟨g, E, hE, hconj, hg⟩ := h.exists_surjective (e := e.symm) (by
    rw [← hc', hc, ← Fin.univ_val_map, Multiset.map_univ_val_equiv]; rfl)
  refine ⟨g, E, hE, fun i κ => by simpa only [e.symm_apply_apply, hz] using hconj (e ⟨i, κ⟩), ?_⟩
  simpa [hw, hg, Subgroup.index] using hw'.symm

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers.Hurwitz
