import Mathlib
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BoundaryPreservingTrace.lin
variable {L : Type} [Field L] {r : ℕ} {τ : Type}

def op (T : τ → Matrix (Fin r) (Fin r) L) (e : List (τ × L)) : Matrix (Fin r) (Fin r) L :=
  (e.map fun p => p.2 • T p.1).sum

def val (y : τ → L) (e : List (τ × L)) : L := (e.map fun p => p.2 * y p.1).sum

structure Sys (T : τ → Matrix (Fin r) (Fin r) L) (y : τ → L) (Z B G : Submodule L (Fin r → L)) : Prop where
  bz : B ≤ Z
  tz : ∀ t, ∀ x ∈ Z, T t *ᵥ x ∈ Z
  tb : ∀ t, ∀ x ∈ B, T t *ᵥ x ∈ B
  comm : ∀ s t, ∀ x ∈ Z, T s *ᵥ (T t *ᵥ x) - T t *ᵥ (T s *ᵥ x) ∈ B
  mem : ∀ x, x ∈ G ↔ x ∈ Z ∧ ∀ t, ∃ j : ℕ, (T t - y t • 1) ^ j *ᵥ x ∈ B

def Kill (T : τ → Matrix (Fin r) (Fin r) L) (y : τ → L) (Z B : Submodule L (Fin r → L)) (v : Fin r → L) : Prop :=
  v ∈ Z ∧ ∃ e, val y e ≠ 0 ∧ op T e *ᵥ v ∈ B

variable {T : τ → Matrix (Fin r) (Fin r) L} {y : τ → L} {Z B G : Submodule L (Fin r → L)} (S : Sys T y Z B G)
include S

theorem op_z (e : List (τ × L)) {x : Fin r → L} (hx : x ∈ Z) : op T e *ᵥ x ∈ Z := by
  induction e with
  | nil => simp [op]
  | cons p l ih =>
    simp only [op, List.map_cons, List.sum_cons, add_mulVec, Matrix.smul_mulVec]
    exact Z.add_mem (Z.smul_mem _ (S.tz _ _ hx)) ih

theorem op_b (e : List (τ × L)) {x : Fin r → L} (hx : x ∈ B) : op T e *ᵥ x ∈ B := by
  induction e with
  | nil => simp [op]
  | cons p l ih =>
    simp only [op, List.map_cons, List.sum_cons, add_mulVec, Matrix.smul_mulVec]
    exact B.add_mem (B.smul_mem _ (S.tb _ _ hx)) ih

theorem op_T (e : List (τ × L)) (t : τ) {x : Fin r → L} (hx : x ∈ Z) :
    op T e *ᵥ (T t *ᵥ x) - T t *ᵥ (op T e *ᵥ x) ∈ B := by
  induction e with
  | nil => simp [op]
  | cons p l ih =>
    simp only [op, List.map_cons, List.sum_cons, add_mulVec, Matrix.smul_mulVec, mulVec_add, mulVec_smul] at ih ⊢
    rw [add_sub_add_comm, ← smul_sub]
    exact B.add_mem (B.smul_mem _ (S.comm _ _ _ hx)) ih

theorem op_op (e e' : List (τ × L)) {x : Fin r → L} (hx : x ∈ Z) :
    op T e *ᵥ (op T e' *ᵥ x) - op T e' *ᵥ (op T e *ᵥ x) ∈ B := by
  induction e' with
  | nil => simp [op]
  | cons p l ih =>
    have hp : ∀ u, op T (p :: l) *ᵥ u = p.2 • (T p.1 *ᵥ u) + op T l *ᵥ u := fun u => by
      simp only [op, List.map_cons, List.sum_cons, add_mulVec, Matrix.smul_mulVec]
    rw [hp, hp, mulVec_add, mulVec_smul, add_sub_add_comm, ← smul_sub]
    exact B.add_mem (B.smul_mem _ (op_T S e p.1 hx)) ih

theorem N_z (t : τ) (j : ℕ) {x : Fin r → L} (hx : x ∈ Z) : (T t - y t • 1) ^ j *ᵥ x ∈ Z := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, sub_mulVec, Matrix.smul_mulVec, one_mulVec]
    exact Z.sub_mem (S.tz _ _ ih) (Z.smul_mem _ ih)

theorem N_b (t : τ) (j : ℕ) {x : Fin r → L} (hx : x ∈ B) : (T t - y t • 1) ^ j *ᵥ x ∈ B := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, sub_mulVec, Matrix.smul_mulVec, one_mulVec]
    exact B.sub_mem (S.tb _ _ ih) (B.smul_mem _ ih)

theorem N_op (e : List (τ × L)) (t : τ) (j : ℕ) {x : Fin r → L} (hx : x ∈ Z) :
    (T t - y t • 1) ^ j *ᵥ (op T e *ᵥ x) - op T e *ᵥ ((T t - y t • 1) ^ j *ᵥ x) ∈ B := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
    have h1 := B.neg_mem (op_T S e t (N_z S t j hx))
    have h2 := N_b S t 1 ih
    rw [pow_one, mulVec_sub] at h2
    have h3 := B.add_mem h2 h1
    convert h3 using 1
    simp only [sub_mulVec, Matrix.smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul]
    abel

theorem op_g (e : List (τ × L)) {x : Fin r → L} (hx : x ∈ G) : op T e *ᵥ x ∈ G := by
  obtain ⟨hz, ht⟩ := (S.mem x).1 hx
  refine (S.mem _).2 ⟨op_z S e hz, fun t => (ht t).imp fun j hj => ?_⟩
  have := B.add_mem (N_op S e t j hz) (op_b S e hj)
  rwa [sub_add_cancel] at this

theorem b_g {x : Fin r → L} (hx : x ∈ B) : x ∈ G :=
  (S.mem x).2 ⟨S.bz hx, fun t => ⟨0, by simpa using hx⟩⟩

theorem N_g (t : τ) (j : ℕ) {x : Fin r → L} (hx : x ∈ G) : (T t - y t • 1) ^ j *ᵥ x ∈ G := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, sub_mulVec, Matrix.smul_mulVec, one_mulVec]
    refine G.sub_mem ?_ (G.smul_mem _ ih)
    have := op_g S [(t, 1)] ih
    simpa [op] using this

theorem op_inj {e : List (τ × L)} (he : val y e ≠ 0) {x : Fin r → L} (hx : x ∈ G) (h : op T e *ᵥ x ∈ B) : x ∈ B := by
  by_contra hn
  have key : ∀ l : List (τ × L), ∃ v, v ∈ G ∧ v ∉ B ∧ op T e *ᵥ v ∈ B ∧ ∀ p ∈ l, (T p.1 - y p.1 • 1) *ᵥ v ∈ B := by
    intro l
    induction l with
    | nil => exact ⟨x, hx, hn, h, by simp⟩
    | cons p l ih =>
      obtain ⟨v, hv, hvB, hve, hl⟩ := ih
      obtain ⟨hz, ht⟩ := (S.mem v).1 hv
      have hj := Nat.find_spec (ht p.1)
      have hmin : ∀ m < Nat.find (ht p.1), (T p.1 - y p.1 • 1) ^ m *ᵥ v ∉ B := fun m hm => Nat.find_min (ht p.1) hm
      generalize Nat.find (ht p.1) = j at hj hmin
      obtain _ | m := j
      · exact absurd (by simpa using hj) hvB
      refine ⟨_, N_g S p.1 m hv, hmin m (Nat.lt_succ_self m), ?_, fun q hq => ?_⟩
      · simpa using B.sub_mem (N_b S p.1 m hve) (N_op S e p.1 m hz)
      · rcases List.mem_cons.1 hq with rfl | hq
        · rwa [mulVec_mulVec, ← pow_succ']
        · have h1 := N_b S p.1 m (hl q hq)
          have h2 := N_op S [(q.1, (1 : L))] p.1 m hz
          rw [show op T [(q.1, (1 : L))] = T q.1 by simp [op]] at h2
          rw [sub_mulVec, Matrix.smul_mulVec, one_mulVec] at h1 ⊢
          rw [mulVec_sub, mulVec_smul] at h1
          convert B.sub_mem h1 h2 using 1
          abel
  obtain ⟨v, hv, hvB, hve, hl⟩ := key e
  have : ∀ l : List (τ × L), (∀ p ∈ l, (T p.1 - y p.1 • 1) *ᵥ v ∈ B) → op T l *ᵥ v - val y l • v ∈ B := by
    intro l
    induction l with
    | nil => simp [op, val]
    | cons p l ih =>
      intro hp
      have h1 := B.smul_mem p.2 (hp p (List.mem_cons_self ..))
      have h2 := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
      convert B.add_mem h1 h2 using 1
      simp only [op, val, List.map_cons, List.sum_cons, add_mulVec, sub_mulVec, Matrix.smul_mulVec, one_mulVec,
        smul_sub, add_smul, mul_smul]
      abel
  have h3 := B.sub_mem hve (this e hl)
  rw [sub_sub_cancel] at h3
  exact hvB ((B.smul_mem_iff he).1 h3)

omit S in
theorem kill_smul (a : L) {v : Fin r → L} (hv : Kill T y Z B v) : Kill T y Z B (a • v) := by
  obtain ⟨hz, e, he, h⟩ := hv
  exact ⟨Z.smul_mem a hz, e, he, by rw [mulVec_smul]; exact B.smul_mem a h⟩

theorem kill_b {v : Fin r → L} (hv : Kill T y Z B v) (hG : v ∈ G) : v ∈ B := by
  obtain ⟨_, e, he, h⟩ := hv
  exact op_inj S he hG h

theorem kill_sum {ι : Type} (s : Finset ι) : ∀ v : ι → Fin r → L, (∀ j ∈ s, Kill T y Z B (v j)) →
    ∑ j ∈ s, v j ∈ G → ∑ j ∈ s, v j ∈ B := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    intro v hv hG
    rw [Finset.sum_insert ha] at hG ⊢
    obtain ⟨hz, e, he, h⟩ := hv a (Finset.mem_insert_self a s)
    have h1 := G.sub_mem (op_g S e hG) (b_g S h)
    rw [mulVec_add, add_sub_cancel_left, Matrix.mulVec_sum] at h1
    have h2 := ih (fun j => op T e *ᵥ v j) (fun j hj => by
      obtain ⟨hz', e', he', h'⟩ := hv j (Finset.mem_insert_of_mem hj)
      refine ⟨op_z S e hz', e', he', ?_⟩
      have := B.add_mem (op_op S e' e hz') (op_b S e h')
      rwa [sub_add_cancel] at this) h1
    refine op_inj S he hG ?_
    rw [mulVec_add, Matrix.mulVec_sum]
    exact B.add_mem h h2

theorem scalar {M : Matrix (Fin r) (Fin r) L} {n : ℕ} {x : Fin n → Fin r → L} {a : Matrix (Fin n) (Fin n) L}
    (hG : ∀ j, x j ∈ G) (hind : ∀ w : Fin n → L, ∑ j, w j • x j ∈ B → w = 0) {w : L}
    (ha : ∀ j, Kill T y Z B (M *ᵥ x j - ∑ l, a l j • x l)) (hw : ∀ j, Kill T y Z B (M *ᵥ x j - w • x j)) :
    a = w • 1 := by
  ext l j
  let v : Bool → Fin r → L := fun b => cond b (M *ᵥ x j - w • x j) ((-1 : L) • (M *ᵥ x j - ∑ l, a l j • x l))
  have e : ∑ b, v b = ∑ l, (a l j - (w • (1 : Matrix (Fin n) (Fin n) L)) l j) • x l := by
    rw [Fintype.sum_bool]
    simp only [v, cond_true, cond_false, sub_smul, Finset.sum_sub_distrib, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      neg_smul, one_smul]
    abel
  have h1 : ∑ b, v b ∈ B := by
    refine kill_sum S Finset.univ v (fun b _ => ?_) ?_
    · cases b
      · exact kill_smul _ (ha j)
      · exact hw j
    · rw [e]
      exact Submodule.sum_mem _ fun l _ => G.smul_mem _ (hG l)
  rw [e] at h1
  exact sub_eq_zero.1 (congrFun (hind _ h1) l)

theorem trace_eq {M : Matrix (Fin r) (Fin r) L} (hMB : ∀ v ∈ B, M *ᵥ v ∈ B) {n : ℕ}
    {x x' : Fin n → Fin r → L} {a a' : Matrix (Fin n) (Fin n) L}
    (hG : ∀ j, x j ∈ G) (hind : ∀ w : Fin n → L, ∑ j, w j • x j ∈ B → w = 0)
    (hspan : ∀ v ∈ G, ∃ w : Fin n → L, v - ∑ j, w j • x j ∈ B)
    (hG' : ∀ j, x' j ∈ G) (hind' : ∀ w : Fin n → L, ∑ j, w j • x' j ∈ B → w = 0)
    (ha : ∀ j, Kill T y Z B (M *ᵥ x j - ∑ l, a l j • x l))
    (ha' : ∀ j, Kill T y Z B (M *ᵥ x' j - ∑ l, a' l j • x' l)) : a.trace = a'.trace := by
  choose w hw using fun j => hspan (x' j) (hG' j)
  let P : Matrix (Fin n) (Fin n) L := Matrix.of fun l j => w j l
  have hw' : ∀ j, x' j - ∑ l, P l j • x l ∈ B := hw
  have hmul : ∀ (b : Fin n → L), ∑ j, b j • x' j - ∑ l, (P *ᵥ b) l • x l ∈ B := by
    intro b
    have : ∑ j, b j • x' j - ∑ l, (P *ᵥ b) l • x l = ∑ j, b j • (x' j - ∑ l, P l j • x l) := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, mul_comm (b _)]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => B.smul_mem _ (hw' j)
  have hPinj : Function.Injective P.mulVec := by
    intro b b' hbb
    rw [← sub_eq_zero]
    refine hind' _ ?_
    have h1 := hmul (b - b')
    rw [mulVec_sub, hbb, sub_self] at h1
    simpa using h1
  have hdet := (Matrix.isUnit_iff_isUnit_det P).1 (Matrix.mulVec_injective_iff_isUnit.1 hPinj)
  have hPa : P * a' = a * P := by
    ext m j
    let u : Option (Fin n) → Fin r → L := fun o => o.elim ((-1 : L) • (M *ᵥ x' j - ∑ l, a' l j • x' l))
      fun l => P l j • (M *ᵥ x l - ∑ m, a m l • x m)
    have hk : ∀ o, Kill T y Z B (u o) := by
      intro o
      cases o with
      | none => exact kill_smul _ (ha' j)
      | some l => exact kill_smul _ (ha l)
    have hb1 : M *ᵥ (x' j - ∑ l, P l j • x l) ∈ B := hMB _ (hw' j)
    have hsum : ∑ o, u o = ∑ l, a' l j • x' l - ∑ l, P l j • ∑ m, a m l • x m - M *ᵥ (x' j - ∑ l, P l j • x l) := by
      rw [Fintype.sum_option]
      simp only [u, Option.elim_none, Option.elim_some, smul_sub, Finset.sum_sub_distrib, mulVec_sub,
        Matrix.mulVec_sum, mulVec_smul, neg_smul, one_smul]
      abel
    have h1 : ∑ o, u o ∈ B := by
      refine kill_sum S Finset.univ u (fun o _ => hk o) ?_
      rw [hsum]
      refine G.sub_mem (G.sub_mem (Submodule.sum_mem _ fun l _ => G.smul_mem _ (hG' l)) ?_) (b_g S hb1)
      exact Submodule.sum_mem _ fun l _ => G.smul_mem _ (Submodule.sum_mem _ fun m _ => G.smul_mem _ (hG m))
    rw [hsum] at h1
    have h2 := B.sub_mem (B.add_mem h1 hb1) (hmul fun l => a' l j)
    have e2 : ∑ l, P l j • ∑ m, a m l • x m = ∑ m, (a * P) m j • x m := by
      simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    rw [sub_add_cancel, e2, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib] at h2
    simp only [← sub_smul] at h2
    exact sub_eq_zero.1 (congrFun (hind _ h2) m)
  calc a.trace = (a * P * P⁻¹).trace := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (P * a' * P⁻¹).trace := by rw [hPa]
    _ = a'.trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

omit S in
theorem spans (hBG : B ≤ G) {n : ℕ} (hn : n = Module.finrank L G - Module.finrank L B) {x : Fin n → Fin r → L}
    (hG : ∀ j, x j ∈ G) (hind : ∀ w : Fin n → L, ∑ j, w j • x j ∈ B → w = 0) :
    ∀ v ∈ G, ∃ w : Fin n → L, v - ∑ j, w j • x j ∈ B := by
  let φ : (Fin n → L) →ₗ[L] (Fin r → L) := Fintype.linearCombination L x
  have hφ : ∀ w, φ w = ∑ j, w j • x j := fun w => Fintype.linearCombination_apply L x w
  have hle : LinearMap.range φ ⊔ B ≤ G := by
    refine sup_le ?_ hBG
    rintro _ ⟨w, rfl⟩
    rw [hφ]
    exact Submodule.sum_mem _ fun j _ => G.smul_mem _ (hG j)
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact hind w (by rw [← hφ, hw]; exact B.zero_mem)
  have hinf : LinearMap.range φ ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    rw [hind w (hφ w ▸ hw), map_zero]
    exact Submodule.zero_mem _
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range φ) B
  rw [hinf, finrank_bot, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
  have h3 := Submodule.finrank_mono hBG
  have he := Submodule.eq_of_le_of_finrank_le hle (by omega)
  intro v hv
  rw [← he] at hv
  obtain ⟨_, ⟨w, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  refine ⟨w, ?_⟩
  rwa [hφ, add_sub_cancel_left]

end ArtinGaloisProofs.BoundaryPreservingTrace.lin
