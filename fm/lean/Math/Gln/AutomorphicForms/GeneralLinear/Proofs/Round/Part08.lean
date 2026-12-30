import Gln.AutomorphicForms.GeneralLinear.SmoothVectors.Statement

open NumberField RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.Round
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

namespace RoundPart08
section pure
variable {R : Type} [CommRing R] {n p : ℕ}

theorem dg_inv (t : Fin n → Rˣ) : dg t⁻¹ = (dg t)⁻¹ := Units.ext rfl

def ex (n : ℕ) (s : Fin p → Rˣ) : Fin n → Rˣ := fun j => if e : j.val < p then s ⟨j, e⟩ else 1
def rest (p : ℕ) (t : Fin n → Rˣ) : Fin n → Rˣ := fun j => if j.val < p then 1 else t j

theorem up_dg (M : MatApi R n) (h : p ≤ n) (s : Fin p → Rˣ) : up h (dg s) = dg (ex n s) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [(M.up p h _).2.2.2.2]
  by_cases e : i = j
  · subst e; by_cases e' : i.val < p <;> simp [dg, ex, e']
  · have e' : i.val ≠ j.val := fun x => e (Fin.ext x)
    simp [dg, e, e']

theorem up_rest (M : MatApi R n) (h : p ≤ n) (a : GL (Fin p) R) (t : Fin n → Rˣ) :
    up h a * dg (rest p t) = dg (rest p t) * up h a := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp only [Units.val_mul, dg, mul_diagonal, diagonal_mul, (M.up p h _).2.2.2.2]
  split_ifs with e e'
  · simp [rest, e.1, e.2]
  · simp [e']
  · simp

theorem uni_mul (M : MatApi R n) {y y' : GL (Fin n) R} (h : Uni y) (h' : Uni y') : Uni (y * y') :=
  (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 h) ((M.z0 _).1.1 h'))
end pure

variable {k : Type} [Field k] [NumberField k] {n p : ℕ} {C C' : ℝ}

theorem box_mono (h : C ≤ C') {x : Ad k} (hx : x ∈ box C) : x ∈ box C' := ⟨hx.1.trans h, hx.2⟩
theorem round_lemma4 (h : C ≤ C') {o : G k n} (ho : o ∈ BoundedEntriesSet₂ C) : o ∈ BoundedEntriesSet₂ C' := fun a b => ⟨box_mono h (ho a b).1, box_mono h (ho a b).2⟩

theorem up_om (M : MatApi (Ad k) n) (h : p ≤ n) (hC : 1 ≤ C) {o : G k p} (ho : o ∈ BoundedEntriesSet₂ C) : up h o ∈ BoundedEntriesSet₂ C := by
  have key : ∀ a : G k p, (∀ i j, a.val i j ∈ box C) → ∀ i j, (up h a).val i j ∈ box C := fun a ha i j => by
    rw [(M.up p h _).2.2.2.2]
    split_ifs
    · exact ha _ _
    · exact ⟨by simpa using hC, fun v => by simp⟩
    · exact ⟨by simpa using zero_le_one.trans hC, fun v => by simp⟩
  exact fun a b => ⟨key o (fun i j => (ho i j).1) a b, key o⁻¹ (fun i j => (ho i j).2) a b⟩

def W (C : ℝ) (p : ℕ) (t : Fin n → (Ad k)ˣ) : Prop :=
  ∀ j : Fin n, j.val < p → ∃ (x : ℝ) (b : (Ad k)ˣ), t j = b * zr k x ∧ b.val ∈ box C ∧ ∀ i ≤ j, x - C ≤ ln (t i)

theorem W.rd (L : IdeleLogNormProperties k) {t : Fin n → (Ad k)ˣ} (h : W C p t) : Rd k n (C * Real.exp (C / Module.finrank ℚ k)) p t := by
  intro j hj
  obtain ⟨x, b, e, hb, hx⟩ := h j hj
  have hs : x - C ≤ (∑ i with i ≤ j, ln (t i)) / (j.val + 1) := by
    have := Finset.card_nsmul_le_sum (Finset.univ.filter (· ≤ j)) (fun i => ln (t i)) (x - C) fun i hi => hx i (by simpa using hi)
    rw [show Finset.univ.filter (· ≤ j) = Finset.Iic j by ext; simp] at this ⊢
    rw [le_div_iff₀ (by positivity)]
    simpa [Fin.card_Iic, mul_comm, mul_sub, sub_mul] using this
  generalize (∑ i with i ≤ j, ln (t i)) / ((j.val : ℝ) + 1) = m at hs
  rw [e, mul_assoc, ← L.zr'.2, Units.val_mul]
  refine ⟨?_, fun v => by rw [map_mul, (L.zr _).2.2, mul_one]; exact hb.2 v⟩
  rw [map_mul, (L.zr _).2.1, mul_comm, ← Algebra.smul_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul hb.1 (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) (by positivity))) (Real.exp_pos _).le
    ((norm_nonneg _).trans hb.1)

def P (C : ℝ) (κ : G k n) : Prop := ∃ (u : kˣ) (y o : G k n) (s : Fin n → (Ad k)ˣ), Uni y ∧ o ∈ BoundedEntriesSet₂ C ∧ κ = y * dg s * o ∧
  ∀ j, (Units.map (algebraMap k (Ad k)).toMonoidHom u * s j).val ∈ box C ∧ -C ≤ ln (s j)

theorem P.mono (h : C ≤ C') {κ : G k n} : P C κ → P C' κ := fun ⟨u, y, o, s, a, b, c, d⟩ =>
  ⟨u, y, o, s, a, round_lemma4 h b, c, fun j => ⟨box_mono h (d j).1, (neg_le_neg h).trans (d j).2⟩⟩

theorem den (B : AdeleComponentProperties k) (s : Fin n → Ad k) : ∃ N : ℕ, N ≠ 0 ∧ ∀ j, IsIntegralAdele₂ ((N : Ad k) * s j) := by
  choose N h0 hN using fun j => B.den (s j)
  refine ⟨∏ j, N j, Finset.prod_ne_zero_iff.2 fun j _ => h0 j, fun j v => ?_⟩
  obtain ⟨m, e⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ j)
  rw [e, mul_comm (N j), Nat.cast_mul, mul_assoc, map_mul, norm_mul, map_natCast]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((B.nrm v _).1.2 (natCast_mem _ m))).trans (hN j v)

theorem cover (B : AdeleComponentProperties k) (O : OmApi k n) (hi : St_iw) {K : Set (G k n)} (hK : IsCompact K) : ∃ C, ∀ κ ∈ K, P C κ := by
  refine hK.induction_on (p := fun S => ∃ C, ∀ κ ∈ S, P C κ) ⟨0, by simp⟩ (fun _ _ h ⟨C, hC⟩ => ⟨C, fun κ e => hC κ (h e)⟩)
    (fun _ _ ⟨C, h⟩ ⟨C', h'⟩ => ⟨max C C', fun κ e => e.elim (fun e => (h κ e).mono (le_max_left _ _))
      fun e => (h' κ e).mono (le_max_right _ _)⟩) fun κ _ => ?_
  obtain ⟨C, hC⟩ := (hi k n).1
  obtain ⟨y, o, s, hy, ho, e⟩ := hC κ
  obtain ⟨N, h0, hN⟩ := den B fun j => (s j).val
  obtain ⟨D, hD⟩ := Finite.bddAbove_range fun j => max ‖pinf ((N : Ad k) * (s j).val)‖ (-ln (s j))
  have hD' := fun j => max_le_iff.1 (hD ⟨j, rfl⟩)
  refine ⟨(κ⁻¹ * ·) ⁻¹' BoundedEntriesSet₂ 2, mem_nhdsWithin_of_mem_nhds ((continuous_const_mul _).continuousAt.preimage_mem_nhds (by simpa using O.nhd)),
    max (n * C * 2) D, fun g hg => ⟨Units.mk0 N (Nat.cast_ne_zero.2 h0), y, o * (κ⁻¹ * g), s, hy,
      round_lemma4 (le_max_left _ _) ((O.mul C 2 o ho).2 _ hg), by rw [← mul_assoc, ← e, mul_inv_cancel_left], fun j => ⟨?_, ?_⟩⟩⟩
  · simpa using box_mono (le_max_right _ _) ⟨(hD' j).1, hN j⟩
  · exact neg_le.1 ((hD' j).2.trans (le_max_right _ _))

theorem top (k : Type) [Field k] [NumberField k] (n : ℕ) (ha : AdelesLocallyCompact) (hb : St_bas) (hl : AllIdeleLogNormProperties) (hm : St_mat) (ho : ReductionTheoryDef3) (hi : St_iw)
    (hs : SmoothVectors₃.SiegelSetReduction) : ∃ C, 1 ≤ C ∧ ∀ g : G k n, ∃ γ y t o, Uni y ∧ o ∈ BoundedEntriesSet₂ C ∧ rat γ * g = y * dg t * o ∧ W C n t := by
  have := ha k
  obtain ⟨K, c, hK, h⟩ := hs k n
  obtain ⟨C, hC⟩ := cover (hb k) (ho k n) hi hK
  have M := hm (Ad k) n
  have L := hl k
  have h1 : C ≤ max 1 (C + |c|) := le_max_of_le_right (le_add_of_nonneg_right (abs_nonneg _))
  refine ⟨max 1 (C + |c|), le_max_left _ _, fun g => ?_⟩
  obtain ⟨γ, x, hx, hκ⟩ := h g
  obtain ⟨u, y, o, s, hy, hO, e, hs⟩ := hC _ hκ
  set T : Fin n → (Ad k)ˣ := (fun _ => Units.map (algebraMap k (Ad k)).toMonoidHom u) * fun i => zr k (x i) with hT
  refine ⟨dg (fun _ => u) * γ, (dg T⁻¹)⁻¹ * y * dg T⁻¹, T * s, o, (M.dg.2.2.2 0 _ y ((M.z0 y).2.1.1 hy)).1, round_lemma4 h1 hO, ?_,
    fun j _ => ⟨x j, _, mul_right_comm _ _ _, box_mono h1 (hs j).1, fun i hi => ?_⟩⟩
  · have : rat (dg fun _ => u) = (dg fun _ => Units.map (algebraMap k (Ad k)).toMonoidHom u : G k n) := ((hm k n).map _ _).2.2.1 _
    rw [map_mul, mul_assoc, inv_mul_eq_iff_eq_mul.1 e, this, ← mul_assoc, ← M.dg.1, ← hT, dg_inv, M.dg.1 T s]
    group
  · have : ln ((T * s) i) = x i + ln (s i) := by simp only [hT, Pi.mul_apply, L.mul, L.rat, (L.zr _).1, zero_add]
    linarith [hx i j hi, (hs i).2, le_abs_self c, le_max_right 1 (C + |c|)]

theorem one (k : Type) [Field k] [NumberField k] (h : p ≤ n) (ha : AdelesLocallyCompact) (hb : St_bas) (hl : AllIdeleLogNormProperties) (hm : St_mat) (ho : ReductionTheoryDef3) (hi : St_iw)
    (hs : SmoothVectors₃.SiegelSetReduction) : ∃ C, ∀ g : G k n, ∃ γ y t o, IsUnipotentFromRow p γ ∧ Uni y ∧ o ∈ BoundedEntriesSet₂ C ∧ rat γ * g = y * dg t * o ∧ Rd k n C p t := by
  obtain ⟨C, h1, hC⟩ := top k p ha hb hl hm ho hi hs
  obtain ⟨D, hD⟩ := (hi k n).1
  have M := hm (Ad k) n
  have hq : ∀ (R : Type) [CommRing R] (a : GL (Fin p) R), IsUnipotentFromRow p (up h a) := fun R _ a =>
    (((hm R n).up p h a).2.1 p le_rfl).2 ((hm R p).z0 a).2.2.2.2.1
  refine ⟨max (n * C * D) (C * Real.exp (C / Module.finrank ℚ k)), fun g => ?_⟩
  obtain ⟨y₀, o₀, t₀, hy₀, ho₀, rfl⟩ := hD g
  obtain ⟨z, a, hz, e₀⟩ := (M.qz p h _).1 ((M.qs p).2.1 y₀ (up h (dg fun j => t₀ (Fin.castLE h j))) (fun a b _ => hy₀ a b) (hq _ _))
  obtain ⟨γ, y, t, o, hy, hO, e, hW⟩ := hC a
  have ht : ∀ (j : Fin n) (hj : j.val < p), (ex n t * rest p t₀) j = t ⟨j, hj⟩ := fun j hj => by simp [ex, rest, hj]
  refine ⟨up h γ, (up h (rat γ))⁻¹⁻¹ * z * (up h (rat γ))⁻¹ * up h y, ex n t * rest p t₀, up h o * o₀, hq _ _,
    uni_mul M (M.nor p p _ z le_rfl ((M.qs p).2.2 _ (hq _ _)) hz).1.1 ((M.up p h y).2.2.1 0 (((hm _ p).z0 y).2.1.1 hy)).1,
    round_lemma4 (le_max_left _ _) (((ho k n).mul C D _ (up_om M h h1 hO)).2 _ ho₀), ?_,
    fun j hj => box_mono (le_max_right _ _) (W.rd (hl k) (fun j hj => ?_) j hj)⟩
  · have e₁ : rat (up h γ) = up h (rat γ : G k p) := ((hm k n).map _ _).2.1 p h γ
    have e₂ : dg t₀ = up h (dg fun j => t₀ (Fin.castLE h j)) * dg (rest p t₀) := by
      rw [up_dg M, ← M.dg.1]; congr 1; funext j; by_cases hj : j.val < p <;> simp [ex, rest, hj]
    rw [e₁, e₂, ← mul_assoc y₀, e₀, eq_inv_mul_iff_mul_eq.2 e, M.dg.1, ← up_dg M h]
    simp only [map_mul, map_inv, inv_inv, mul_assoc]
    rw [← mul_assoc (up h o), up_rest M, mul_assoc]
  · obtain ⟨x, b, e, hb, hx⟩ := hW ⟨j, hj⟩ hj
    exact ⟨x, b, (ht j hj).trans e, hb, fun i hi => by rw [ht i (lt_of_le_of_lt hi hj)]; exact hx _ hi⟩
end RoundPart08

open RoundPart08 in
theorem red (ha : AdelicAnalysis.AdelesLocallyCompact) (hb : AdelicAnalysis.St_bas) (hl : AdelicAnalysis.AllIdeleLogNormProperties) (hm : ReductionTheory.St_mat) (ho : ReductionTheory.ReductionTheoryDef3) (hi : ReductionTheory.St_iw) (hs : SmoothVectors₃.SiegelSetReduction) :
    ReductionTheory.St_red := by
  intro k _ _ n
  have h : ∃ C, Red k n C := by
    choose C hC using fun p : Fin (n + 1) => one k (Nat.lt_succ_iff.1 p.2) ha hb hl hm ho hi hs
    obtain ⟨D, hD⟩ := Finite.bddAbove_range C
    refine ⟨max 1 D, le_max_left _ _, fun p g => ?_⟩
    obtain ⟨γ, y, t, o, h1, h2, h3, h4, h5⟩ := hC ⟨min p n, Nat.lt_succ_of_le (min_le_right _ _)⟩ g
    have hle := le_max_of_le_right (b := 1) (hD ⟨⟨min p n, Nat.lt_succ_of_le (min_le_right _ _)⟩, rfl⟩)
    exact ⟨γ, y, t, o, fun a b e => h1 a b ((min_le_left _ _).trans e), h2, round_lemma4 hle h3, h4,
      fun j hj => box_mono hle (h5 j (lt_min hj j.2))⟩
  rw [cR, dite_eq_left h]
  exact h.choose_spec

end GeneralLinearForms.Proofs₂.Round
