import MUBFullBridge.MatrixEvidence
import MUBFullBridge.PhysicalCubicWitness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The cubic comparison uses unweighted sorted triples. The trace contributes
multiplicities 1, 3 or 6. Each distinct choice of the singled-out index contributes
one multiplier–quadric product. Raw trace cubes have denominator S³ and the raw
multiplier–quadric products have denominator S².
-/
namespace MUBFullBridge.CubicResidualSound

open CompactCover MatrixEvidence PhysicalCubicWitness

private theorem list_acc {α β : Type*} [AddCommMonoid β] (xs : List α) (f : α → β) (s : β) :
    xs.foldl (fun a x => a + f x) s = s + (xs.map f).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih,add_assoc]

private theorem range_acc {β : Type*} [AddCommMonoid β] (n : Nat) (f : Nat → β) (s : β) :
    (List.range n).foldl (fun a i => a + f i) s = s + ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.foldl_append, ih, Fin.sum_univ_castSucc, add_assoc]

/-- The Frobenius accumulator on a shaped dense matrix includes exactly its entries. -/
theorem shaped_energy {a : Dense} {m n : Nat} (ha : a.shaped m n = true) :
    a.frobSq = ∑ i : Fin m, ∑ j : Fin n, Gauss.sq (a.get i.val j.val) := by
  simp only [Dense.shaped,Bool.and_eq_true,beq_iff_eq] at ha
  simp only [Dense.frobSq,ha.1.1,ha.1.2,range_acc,zero_add]

private noncomputable def embed : Gauss →+ ℂ where
  toFun z := ⟨z.1,z.2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' a b := by apply Complex.ext <;> simp

private theorem embed_add (a b : Gauss) : embed (Gauss.add a b) = embed a + embed b :=
  map_add embed a b
private theorem embed_sub (a b : Gauss) : embed (Gauss.sub a b) = embed a - embed b :=
  map_sub embed a b
private theorem embed_mul (a b : Gauss) : embed (Gauss.mul a b) = embed a * embed b := by
  apply Complex.ext <;> simp [embed,Gauss.mul,Complex.mul_re,Complex.mul_im]
private theorem embed_times (n : Nat) (a : Gauss) : embed (Gauss.times n a) = (n:ℂ) * embed a := by
  apply Complex.ext <;> simp [embed,Gauss.times,Complex.mul_re,Complex.mul_im]

private theorem gaussAt_embed (d : Nat) (a : Gauss) : gaussAt d a = embed a / d := by
  apply Complex.ext <;> simp [gaussAt,embed]

private theorem embed_sum (n : Nat) (f : Nat → Gauss) :
    embed (Gauss.sum n f) = ∑ i : Fin n, embed (f i.val) := by
  change embed ((List.range n).foldl (fun a i => a + f i) 0) = _
  rw [range_acc,zero_add,map_sum]

private theorem product_get {a b : Dense} {m n k : Nat}
    (hm : a.rows = m) (hn : b.cols = n) (hk : a.cols = k)
    (i : Fin m) (j : Nat) (hj : j < n) :
    embed ((a.product b).get i j) = ∑ r : Fin k, embed (a.get i r) * embed (b.get r j) := by
  unfold Dense.product
  rw [Dense.get_table _ (hm ▸ i.isLt) (hn ▸ hj),hk,embed_sum]
  simp only [embed_mul]

/-- The stored trace covector at scale S, with its twelve coordinate labels. -/
noncomputable def storedT (p : Payload) (i : Fin 12) : ℂ := gaussAt scale (p.t.get 0 i)
/-- The stored twelve-by-seventy multiplier at scale S. -/
noncomputable def storedL (p : Payload) (i : Fin 12) (r : Fin 70) : ℂ := gaussAt scale (p.l.get i r)
/-- The stored quadratic coefficient at the lexicographic index of a weak pair. -/
noncomputable def storedQ (p : Payload) (r : Fin 70) (q : Mon2 12) : ℂ :=
  gaussAt scale (p.q.get r (symPairIndex q.val.1 q.val.2))

private theorem pair_lt : ∀ p : Mon2 12, symPairIndex p.val.1 p.val.2 < 78 := by decide +kernel

private theorem dot_scaled (p : Payload) (hl : p.l.rows = 12) (hlc : p.l.cols = 70)
    (hq : p.q.cols = 78) (i : Fin 12) (q : Mon2 12) :
    (∑ r, storedL p i r * storedQ p r q) =
      embed ((p.l.product p.q).get i (symPairIndex q.val.1 q.val.2)) / (scale:ℂ)^2 := by
  rw [product_get hl hq hlc i _ (pair_lt q)]
  simp only [storedL,storedQ,gaussAt_embed,div_mul_div_comm,← sq,Finset.sum_div]

/-- Lexicographic natural coordinates of the physical sorted monomial. -/
def tripleKey (q : Mon3 12) : Nat × Nat × Nat := (q.val.1.val,q.val.2.1.val,q.val.2.2.val)

/-- Unrounded integer residual, with common denominator S³. -/
def rawResidual (p : Payload) (x : Nat × Nat × Nat) : Gauss :=
  residualCoeff p.t (p.l.product p.q) x.1 x.2.1 x.2.2

/-- Each collected physical coefficient is exactly the signed residual numerator
tested by the checker, divided by S³. -/
theorem coefficient (p : Payload) (hl : p.l.rows = 12) (hlc : p.l.cols = 70)
    (hq : p.q.cols = 78) (c : Mon3 12) :
    residual (storedT p) (storedL p) (storedQ p) c =
      gaussAt (scale^3) (rawResidual p (tripleKey c)) := by
  obtain ⟨⟨i,j,k⟩,hij,hjk⟩ := c
  change i ≤ j at hij
  change j ≤ k at hjk
  rw [residual_sorted (storedT p) (storedL p) (storedQ p) i j k hij hjk]
  simp_rw [dot_scaled p hl hlc hq]
  simp only [storedT,gaussAt_embed,Nat.cast_pow,rawResidual,tripleKey,residualCoeff,
    embed_sub,embed_mul,embed_times]
  have hs : (scale:ℂ) ≠ 0 := by norm_num [scale]
  have caseSplit (x y : Fin 12) : (x.val == y.val) = decide (x=y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,Fin.val_inj]
  rcases lt_or_eq_of_le hij with h | rfl <;> rcases lt_or_eq_of_le hjk with h' | rfl
  · simp [caseSplit,h.ne,h.ne',h'.ne,h'.ne',(h.trans h').ne,embed_add]
    field_simp
  · simp [caseSplit,h.ne,h.ne',embed_add]
    field_simp
  · simp [caseSplit,h'.ne,h'.ne',embed_add]
    field_simp
  · simp
    field_simp

private def tripleList : List (Nat × Nat × Nat) := symPairs.flatMap fun (i,j) =>
  ((List.range 12).filter (j ≤ ·)).map (fun k => (i,j,k))

private theorem triple_nodup : tripleList.Nodup := by
  simp only [tripleList,List.nodup_flatMap]
  constructor
  · rintro ⟨i,j⟩ _
    exact (((List.nodup_range).filter _).map (by intro x y h; simpa using h))
  · apply List.Pairwise.imp _ (show symPairs.Nodup from by decide +kernel)
    rintro ⟨i,j⟩ ⟨l,m⟩ h
    apply List.disjoint_left.mpr
    intro v hv hw
    simp only [List.mem_map] at hv hw
    obtain ⟨x,_,rfl⟩ := hv
    obtain ⟨y,_,he⟩ := hw
    have e : (l,m) = (i,j) := congrArg (fun q : Nat × Nat × Nat => (q.1,q.2.1)) he
    exact h e.symm

private theorem triple_image :
    tripleList.toFinset = (Finset.univ : Finset (Mon3 12)).image tripleKey := by
  ext ⟨i,j,k⟩
  simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
  have mem : (i,j,k) ∈ tripleList ↔ i < 12 ∧ j < 12 ∧ k < 12 ∧ i ≤ j ∧ j ≤ k := by
    simp only [tripleList, symPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a,b,⟨x,hx,y,hy,hxy,ex,ey⟩,z,hz,hbz,ei,ej,ek⟩
      grind
    · rintro ⟨hi,hj,hk,hij,hjk⟩
      exact ⟨i,j,⟨i,hi,j,⟨hj,hij⟩,rfl,rfl⟩,k,⟨hk,hjk⟩,rfl,rfl,rfl⟩
  rw [mem]
  constructor
  · rintro ⟨hi,hj,hk,hij,hjk⟩
    exact ⟨⟨(⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩),hij,hjk⟩,rfl⟩
  · rintro ⟨⟨⟨x,y,z⟩,hx,hy⟩,hh⟩
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hh |>.imp_right Prod.mk.inj
    exact ⟨x.isLt,y.isLt,z.isLt,hx,hy⟩

private theorem tripleKey_inj : Function.Injective tripleKey := by
  rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨a',b',c'⟩,h'⟩ hh
  simpa [tripleKey,Prod.ext_iff,Fin.ext_iff] using hh

private theorem triple_fold (E : Nat × Nat × Nat → Nat) :
    (symPairs.foldl (fun acc (i,j) => ((List.range 12).filter (j ≤ ·)).foldl
      (fun s k => s + E (i,j,k)) acc) 0) = ∑ c : Mon3 12, E (tripleKey c) := by
  have h : tripleList.foldl (fun a x => a + E x) 0 =
      symPairs.foldl (fun acc (i,j) => ((List.range 12).filter (j ≤ ·)).foldl
      (fun s k => s + E (i,j,k)) acc) 0 := by
    simp [tripleList,List.foldl_flatMap,List.foldl_map]
  rw [← h,list_acc,zero_add,← List.sum_toFinset E triple_nodup,triple_image,Finset.sum_image
    tripleKey_inj.injOn]

private theorem residual_energy (p : Payload) (r : Row) (h : p.residualCheck r = true) :
    (∑ q : Mon3 12, Gauss.sq (rawResidual p (tripleKey q))) ≤ (scale^2*r.remE)^2 := by
  let E := fun x => Gauss.sq (rawResidual p x)
  have hb := (of_decide_eq_true h).2.1
  change (symPairs.foldl (fun acc (i,j) => ((List.range 12).filter (j ≤ ·)).foldl
    (fun s k => s + E (i,j,k)) acc) 0) ≤ (scale^2*r.remE)^2 at hb
  simpa only [triple_fold] using hb

/-- Each sorted coefficient contributes its full squared Gaussian cost. -/
theorem one_coeff_bound (p : Payload) (r : Row) (h : p.residualCheck r = true) (c : Mon3 12) :
    Gauss.sq (rawResidual p (tripleKey c)) ≤ (scale^2*r.remE)^2 :=
  (Finset.single_le_sum (f := fun q : Mon3 12 => Gauss.sq (rawResidual p (tripleKey q)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans (residual_energy p r h)

/-- The integer residual ceiling at divisor S² bounds the physical coefficient
norm at S³ by the recorded residual measured in units of 1/S. -/
theorem residualCheck_sound (p : Payload) (r : Row) (hl : p.l.rows = 12) (hlc : p.l.cols = 70)
    (hq : p.q.cols = 78) (h : p.residualCheck r = true) :
    coeffNorm (residual (storedT p) (storedL p) (storedQ p)) ≤ (r.remE:ℝ)/scale := by
  let E := fun x => Gauss.sq (rawResidual p x)
  have hb := residual_energy p r h
  have he := Nat.mul_le_mul_right (scale^2) hb
  have hnum : (∑ q : Mon3 12, E (tripleKey q))*scale^2 ≤ (r.remE * scale^3)^2 := by
    convert he using 1
    ring
  have hc := gauss_coeffNorm_le (fun q : Mon3 12 => rawResidual p (tripleKey q))
    (d := scale^3) (s := scale) (cap := r.remE) (by decide) (by decide) hnum
  simpa only [← coefficient p hl hlc hq] using hc

/-- The Frobenius ceiling computed directly from the multiplier gives the
unweighted multiplier cost in the physical cubic estimate. -/
theorem normChecks_sound (p : Payload) (r : Row) (hs : p.l.shaped 12 70 = true)
    (h : p.normChecks r = true) :
    coeffNorm (fun x : Fin 12 × Fin 70 => storedL p x.1 x.2) ≤ (r.normL:ℝ)/scale := by
  have hv : sqrtCeilAt p.l.frobSq 1 r.normL = true := (Bool.and_eq_true_iff.mp h).2
  have hb := (of_decide_eq_true hv).2.1
  rw [one_mul,shaped_energy hs] at hb
  apply gauss_coeffNorm_le _ (by decide) (by decide)
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin 12, ∑ j : Fin 70, Gauss.sq (p.l.get i j))*scale^2 ≤ _
  exact (Nat.mul_le_mul_right (scale^2) hb).trans_eq (mul_pow ..).symm

/-- The two checked Gaussian bounds supply both coefficient terms of the
unweighted cubic comparison for every complex coordinate vector. -/
theorem polynomial_trace_bound_of_checks (p : Payload) (r : Row)
    (hl : p.l.shaped 12 70 = true) (hq : p.q.shaped 70 78 = true)
    (hn : p.normChecks r = true) (hr : p.residualCheck r = true)
    (z : Fin 12 → ℂ) {dq : ℝ}
    (hquad : coeffNorm (quadEval (storedQ p) z) ≤ dq * coeffNorm z ^ 2) :
    ‖traceEval (storedT p) z‖ ^ 3 ≤
      ((r.remE:ℝ)/scale + ((r.normL:ℝ)/scale)*dq) * coeffNorm z^3 := by
  have lshape := hl
  simp only [Dense.shaped,Bool.and_eq_true,beq_iff_eq] at lshape hq
  exact polynomial_trace_upper _ _ (storedL p) (storedQ p)
    (residualCheck_sound p r lshape.1.1 lshape.1.2 hq.1.2 hr)
    (normChecks_sound p r hl hn) hquad

#print axioms polynomial_trace_bound_of_checks
#print axioms shaped_energy
#print axioms one_coeff_bound
#print axioms coefficient
#print axioms residualCheck_sound
#print axioms normChecks_sound

end MUBFullBridge.CubicResidualSound
