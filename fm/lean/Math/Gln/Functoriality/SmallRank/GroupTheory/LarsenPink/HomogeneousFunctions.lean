import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.DimensionInequality
section

open scoped MatrixGroups
open Matrix LarsenPink MvPolynomial

namespace LarsenPinkRootElements.Form
variable {m : ℕ} {k : Type} [Field k]

def IsHomogeneousMatrixForm (n : ℕ) (f : Mat m k → k) : Prop :=
  ∃ R : MvPolynomial (Fin m × Fin m) k, R.IsHomogeneous n ∧ ∀ y, ev y R = f y

theorem IsHomogeneousMatrixForm.const (a : k) : IsHomogeneousMatrixForm 0 (fun _ : Mat m k => a) :=
  ⟨C a, isHomogeneous_C _ a, fun y => by simp [ev]⟩
theorem IsHomogeneousMatrixForm.entry (i j : Fin m) : IsHomogeneousMatrixForm 1 (fun y : Mat m k => y i j) :=
  ⟨X (i, j), isHomogeneous_X _ _, fun y => by simp [ev]⟩
theorem IsHomogeneousMatrixForm.mul {a b : ℕ} {f g : Mat m k → k} (hf : IsHomogeneousMatrixForm a f) (hg : IsHomogeneousMatrixForm b g) :
    IsHomogeneousMatrixForm (a + b) (fun y => f y * g y) := by
  obtain ⟨R, h1, h2⟩ := hf; obtain ⟨S, h3, h4⟩ := hg
  exact ⟨R * S, h1.mul h3, fun y => by beta_reduce; rw [← h2, ← h4]; simp [ev]⟩
theorem IsHomogeneousMatrixForm.add {a : ℕ} {f g : Mat m k → k} (hf : IsHomogeneousMatrixForm a f) (hg : IsHomogeneousMatrixForm a g) :
    IsHomogeneousMatrixForm a (fun y => f y + g y) := by
  obtain ⟨R, h1, h2⟩ := hf; obtain ⟨S, h3, h4⟩ := hg
  exact ⟨R + S, h1.add h3, fun y => by beta_reduce; rw [← h2, ← h4]; simp [ev]⟩
theorem IsHomogeneousMatrixForm.sub {a : ℕ} {f g : Mat m k → k} (hf : IsHomogeneousMatrixForm a f) (hg : IsHomogeneousMatrixForm a g) :
    IsHomogeneousMatrixForm a (fun y => f y - g y) := by
  obtain ⟨R, h1, h2⟩ := hf; obtain ⟨S, h3, h4⟩ := hg
  exact ⟨R - S, h1.sub h3, fun y => by beta_reduce; rw [← h2, ← h4]; simp [ev]⟩
theorem IsHomogeneousMatrixForm.zero (a : ℕ) : IsHomogeneousMatrixForm a (fun _ : Mat m k => 0) :=
  ⟨0, isHomogeneous_zero _ _ _, fun y => by simp [ev]⟩
theorem IsHomogeneousMatrixForm.congr {a b : ℕ} {f g : Mat m k → k} (hf : IsHomogeneousMatrixForm a f) (e : a = b) (h : ∀ y, f y = g y) :
    IsHomogeneousMatrixForm b g := by
  obtain rfl : f = g := funext h
  exact e ▸ hf
theorem IsHomogeneousMatrixForm.smul {a : ℕ} {f : Mat m k → k} (c : k) (hf : IsHomogeneousMatrixForm a f) : IsHomogeneousMatrixForm a (fun y => c * f y) :=
  ((IsHomogeneousMatrixForm.const c).mul hf).congr (by simp) fun _ => rfl
theorem IsHomogeneousMatrixForm.sum {ι : Type} (s : Finset ι) {a : ℕ} {f : ι → Mat m k → k} (hf : ∀ i, IsHomogeneousMatrixForm a (f i)) :
    IsHomogeneousMatrixForm a (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsHomogeneousMatrixForm.zero a
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (hf i).add ih
theorem IsHomogeneousMatrixForm.prod {ι : Type} (s : Finset ι) {f : ι → Mat m k → k} (hf : ∀ i, IsHomogeneousMatrixForm 1 (f i)) :
    IsHomogeneousMatrixForm s.card (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsHomogeneousMatrixForm.const (1 : k)
  | insert i s hi ih =>
    exact ((hf i).mul ih).congr (by rw [Finset.card_insert_of_notMem hi, add_comm]) fun y => by
      rw [Finset.prod_insert hi]

theorem IsHomogeneousMatrixForm.bil {a : ℕ} {A : Mat m k → Mat m k} (h : ∀ i j, IsHomogeneousMatrixForm a fun y => A y i j) (φ v : Fin m → k) :
    IsHomogeneousMatrixForm a fun y => φ ⬝ᵥ A y *ᵥ v :=
  (IsHomogeneousMatrixForm.sum Finset.univ fun i => (IsHomogeneousMatrixForm.sum Finset.univ fun j => (h i j).smul (v j)).smul (φ i)).congr rfl
    fun y => by simp [dotProduct, mulVec, mul_comm]

theorem IsHomogeneousMatrixForm.adj (i j : Fin m) : IsHomogeneousMatrixForm (m - 1) fun y : Mat m k => y.adjugate i j := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := i.pos; omega⟩
  refine (IsHomogeneousMatrixForm.smul ((-1) ^ (j + i : ℕ)) (IsHomogeneousMatrixForm.sum Finset.univ fun σ : Equiv.Perm (Fin n) =>
    IsHomogeneousMatrixForm.smul ((Equiv.Perm.sign σ : ℤ) : k) (IsHomogeneousMatrixForm.prod Finset.univ fun l =>
      IsHomogeneousMatrixForm.entry (j.succAbove (σ l)) (i.succAbove l)))).congr (by simp) fun y => ?_
  rw [adjugate_fin_succ_eq_det_submatrix, det_apply']
  simp

variable {Γ : Subgroup (GL (Fin m) k)}

theorem eq_zero_of_homogeneous_vanishing_on_generic (G : IsGenericSubgroup Γ) {n : ℕ} {f : Mat m k → k} (h : IsHomogeneousMatrixForm n f) (hn : n ≤ 4 * m ^ 2)
    (h0 : ∀ g ∈ Γ, f g.val = 0) (y : Mat m k) : f y = 0 := by
  obtain ⟨R, h1, h2⟩ := h
  rw [← h2, G R n hn h1 fun g hg => by rw [h2, h0 g hg]]; simp [ev]

theorem IsHomogeneousMatrixForm.mul_ne {a b : ℕ} {f g : Mat m k → k} [Infinite k] (hf : IsHomogeneousMatrixForm a f) (hg : IsHomogeneousMatrixForm b g)
    (f0 : ∃ y, f y ≠ 0) (g0 : ∃ y, g y ≠ 0) : ∃ y, f y * g y ≠ 0 := by
  obtain ⟨R, -, h2⟩ := hf; obtain ⟨S, -, h4⟩ := hg
  have r : R ≠ 0 := by rintro rfl; obtain ⟨y, hy⟩ := f0; exact hy (by rw [← h2]; simp [ev])
  have s : S ≠ 0 := by rintro rfl; obtain ⟨y, hy⟩ := g0; exact hy (by rw [← h4]; simp [ev])
  by_contra h
  push Not at h
  refine mul_ne_zero r s (MvPolynomial.funext fun x => ?_)
  have := h (Matrix.of fun i j => x (i, j))
  rw [← h2, ← h4] at this
  simpa [ev, aeval_eq_eval] using this

theorem ex_mulVec {v : Fin m → k} (hv : v ≠ 0) (w : Fin m → k) : ∃ y : Mat m k, y *ᵥ v = w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  refine ⟨vecMulVec w (Pi.single i (v i)⁻¹), ?_⟩
  have : v i ≠ 0 := hi
  ext j; simp [vecMulVec_mulVec, this]

theorem ex_bil {φ v : Fin m → k} (hφ : φ ≠ 0) (hv : v ≠ 0) : ∃ y : Mat m k, φ ⬝ᵥ y *ᵥ v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hφ
  obtain ⟨y, hy⟩ := ex_mulVec hv (Pi.single i 1)
  exact ⟨y, by rw [hy]; simpa using hi⟩

theorem adj_eq (g : GL (Fin m) k) : g.val.adjugate = g.val.det • g⁻¹.val := by
  have := congrArg (g⁻¹.val * ·) (mul_adjugate g.val)
  simpa [← Matrix.mul_assoc] using this

theorem exists_generic_four_dotProduct_ne_zero [Infinite k] (G : IsGenericSubgroup Γ) {φ1 φ2 φ3 φ4 v1 v2 v3 v4 : Fin m → k} (a1 : φ1 ≠ 0) (a2 : φ2 ≠ 0)
    (a3 : φ3 ≠ 0) (a4 : φ4 ≠ 0) (b1 : v1 ≠ 0) (b2 : v2 ≠ 0) (b3 : v3 ≠ 0) (b4 : v4 ≠ 0) :
    ∃ g ∈ Γ, φ1 ⬝ᵥ g.val *ᵥ v1 ≠ 0 ∧ φ2 ⬝ᵥ g.val *ᵥ v2 ≠ 0 ∧ φ3 ⬝ᵥ g⁻¹.val *ᵥ v3 ≠ 0 ∧
      φ4 ⬝ᵥ g⁻¹.val *ᵥ v4 ≠ 0 := by
  have hm : 0 < m := by obtain ⟨i, -⟩ := Function.ne_iff.1 a1; exact i.pos
  have L := fun φ v => IsHomogeneousMatrixForm.bil (A := fun y : Mat m k => y) IsHomogeneousMatrixForm.entry φ v
  have A := fun φ v => IsHomogeneousMatrixForm.bil (A := fun y : Mat m k => y.adjugate) IsHomogeneousMatrixForm.adj φ v
  have A0 : ∀ {φ v : Fin m → k}, φ ≠ 0 → v ≠ 0 → ∃ y : Mat m k, φ ⬝ᵥ y.adjugate *ᵥ v ≠ 0 := by
    intro φ v a b
    by_contra h
    push Not at h
    obtain ⟨y, hy⟩ := ex_bil a b
    refine hy (eq_zero_of_homogeneous_vanishing_on_generic G (L φ v) (by nlinarith) (fun g _ => ?_) y)
    have := h g⁻¹.val
    rw [adj_eq, inv_inv, smul_mulVec, dotProduct_smul, smul_eq_zero] at this
    exact this.resolve_left g⁻¹.det_ne_zero
  obtain ⟨y, hy⟩ := ((L φ1 v1).mul (L φ2 v2)).mul_ne ((A φ3 v3).mul (A φ4 v4))
    ((L _ _).mul_ne (L _ _) (ex_bil a1 b1) (ex_bil a2 b2))
    ((A _ _).mul_ne (A _ _) (A0 a3 b3) (A0 a4 b4))
  by_contra h
  refine hy (eq_zero_of_homogeneous_vanishing_on_generic G (((L φ1 v1).mul (L φ2 v2)).mul ((A φ3 v3).mul (A φ4 v4)))
    (by have : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m; omega) (fun g hg => ?_) y)
  by_contra h'
  simp only [adj_eq, smul_mulVec, dotProduct_smul, mul_eq_zero, smul_eq_mul, not_or] at h'
  exact h ⟨g, hg, h'.1.1, h'.1.2, h'.2.1.2, h'.2.2.2⟩

theorem ex_basis (W : Set (Fin m → k)) (h : ∀ ψ : Fin m → k, ψ ≠ 0 → ∃ w ∈ W, ψ ⬝ᵥ w ≠ 0) :
    ∃ A : Mat m k, (∀ i, A i ∈ W) ∧ IsUnit A := by
  have hs : Submodule.span k W = ⊤ := by
    by_contra hn
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hn)
    have e : ∀ w, f w = (fun i => f (Pi.single i 1)) ⬝ᵥ w := fun w => by
      rw [LinearMap.pi_apply_eq_sum_univ, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, mul_comm]; congr 2; ext j; simp [Pi.single_apply, eq_comm]
    obtain ⟨w, hw, hw'⟩ := h (fun i => f (Pi.single i 1)) fun h0 => hf (LinearMap.ext fun w => by
      rw [e, h0]; simp)
    exact hw' (by rw [← e]; exact hf' (Submodule.subset_span hw))
  have := Submodule.exists_fun_fin_finrank_span_eq k W
  rw [hs, finrank_top, Module.finrank_fin_fun] at this
  obtain ⟨f, h1, -, h2⟩ := this
  exact ⟨Matrix.of f, h1, linearIndependent_rows_iff_isUnit.1 h2⟩

end LarsenPinkRootElements.Form
end
section

open scoped MatrixGroups
open Matrix LarsenPink

namespace LarsenPinkRootElements.Form
variable {m : ℕ} {k : Type} [Field k] {F : Subfield k}

def IsClosedUnderSubfield {M : Type} [AddCommGroup M] [Module k M] (F : Subfield k) (S : Set M) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ ∀ a ∈ F, ∀ x ∈ S, a • x ∈ S
def T3 (F : Subfield k) (p : k → Prop) : Prop :=
  ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ p a ∧ p b ∧ p c

theorem t3 (hF : 5 ≤ Nat.card F) {p r : k → Prop} (h : ∀ a ∈ F, p a ∨ r a) : T3 F p ∨ T3 F r := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have key : ∀ p : k → Prop, 2 < {a : F | p a}.ncard → T3 F p := fun p hp => by
    obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩ := (Set.two_lt_ncard (Set.toFinite _)).1 hp
    exact ⟨a, a.2, b, b.2, c, c.2, by simpa using h1, by simpa using h2, by simpa using h3, ha, hb, hc⟩
  have e : {a : F | p a} ∪ {a : F | r a} = Set.univ := Set.eq_univ_of_forall fun a => h a a.2
  have := Set.ncard_union_le {a : F | p a} {a : F | r a}
  rw [e, Set.ncard_univ] at this
  by_cases h1 : 2 < {a : F | p a}.ncard
  · exact Or.inl (key p h1)
  · exact Or.inr (key r (by omega))

theorem quad {M : Type} [AddCommGroup M] [Module k M] {S : Set M} (hS : IsClosedUnderSubfield F S) {x y z : M}
    (h : T3 F fun a => x + a • y + a ^ 2 • z ∈ S) : x ∈ S ∧ z ∈ S := by
  obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3, pa, pb, pc⟩ := h
  have n1 := sub_ne_zero.2 h1; have n2 := sub_ne_zero.2 h2; have n3 := sub_ne_zero.2 h3
  have i1 := F.inv_mem (F.mul_mem (F.sub_mem ha hb) (F.sub_mem ha hc))
  have i2 := F.neg_mem (F.inv_mem (F.mul_mem (F.sub_mem ha hb) (F.sub_mem hb hc)))
  have i3 := F.inv_mem (F.mul_mem (F.sub_mem ha hc) (F.sub_mem hb hc))
  constructor
  · convert hS.1 _ (hS.1 _ (hS.2 _ (F.mul_mem i1 (F.mul_mem hb hc)) _ pa) _
      (hS.2 _ (F.mul_mem i2 (F.mul_mem ha hc)) _ pb)) _ (hS.2 _ (F.mul_mem i3 (F.mul_mem ha hb)) _ pc)
      using 1
    match_scalars <;> field_simp <;> ring
  · convert hS.1 _ (hS.1 _ (hS.2 _ i1 _ pa) _ (hS.2 _ i2 _ pb)) _ (hS.2 _ i3 _ pc) using 1
    match_scalars <;> field_simp <;> ring

theorem fs_zero : IsClosedUnderSubfield F ({0} : Set k) := ⟨by simp, by simp⟩

def cur (y z : Mat m k) (a : k) : Mat m k :=
  z + a • (y * z - z * y) + a ^ 2 • (-(y * z).trace • y)

structure RootElementSet (F : Subfield k) (Ω : Set (Mat m k)) : Prop where
  card : 5 ≤ Nat.card F
  tr : ∀ y ∈ Ω, ∀ z ∈ Ω, (y * z).trace ∈ F
  cur : ∀ y ∈ Ω, ∀ z ∈ Ω, ∀ a ∈ F, cur y z a ∈ Ω
  nb : ∀ y ∈ Ω, ∀ z ∈ Ω, y ≠ 0 → z ≠ 0 → ∃ w ∈ Ω, (y * w).trace ≠ 0 ∧ (z * w).trace ≠ 0

variable {Ω : Set (Mat m k)}

theorem RootElementSet.both (h : RootElementSet F Ω) {S : Set (Mat m k)} (hS : IsClosedUnderSubfield F S) {y z : Mat m k} (hy : y ∈ Ω)
    (hz : z ∈ Ω) (t : (y * z).trace ≠ 0) (h3 : T3 F fun a => Form.cur y z a ∈ S) : y ∈ S ∧ z ∈ S := by
  obtain ⟨h1, h2⟩ := quad hS h3
  refine ⟨?_, h1⟩
  have := hS.2 _ (F.neg_mem (F.inv_mem (h.tr y hy z hz))) _ h2
  rwa [smul_smul, neg_mul_neg, inv_mul_cancel₀ t, one_smul] at this

theorem trace_eq_zero_of_T3_cur (y z w : Mat m k) (h3 : T3 F fun a => (cur y z a * w).trace = 0) :
    (z * w).trace = 0 ∧ (y * z).trace * (y * w).trace = 0 := by
  have := quad (fs_zero (F := F)) (x := (z * w).trace) (y := ((y * z - z * y) * w).trace)
    (z := -((y * z).trace * (y * w).trace)) (by
      convert h3 using 2 with a
      simp [cur, add_mul])
  simpa using this

theorem RootElementSet.subset_or_subset_of_rootElementSet (h : RootElementSet F Ω) {A B : Set (Mat m k)} (hA : IsClosedUnderSubfield F A) (hB : IsClosedUnderSubfield F B)
    (H : ∀ y ∈ Ω, y ∈ A ∨ y ∈ B) : Ω ⊆ A ∨ Ω ⊆ B := by
  have nb : ∀ y ∈ Ω, ∀ z ∈ Ω, (y * z).trace ≠ 0 → (y ∈ A ∧ z ∈ A) ∨ (y ∈ B ∧ z ∈ B) :=
    fun y hy z hz t => (t3 h.card fun a ha => H _ (h.cur y hy z hz a ha)).imp
      (h.both hA hy hz t) (h.both hB hy hz t)
  by_contra hn
  simp only [not_or, Set.not_subset] at hn
  obtain ⟨⟨z, hz, zA⟩, y, hy, yB⟩ := hn
  have yA := (H y hy).resolve_right yB
  have zB := (H z hz).resolve_left zA
  obtain ⟨w, hw, t1, t2⟩ := h.nb y hy z hz
    (by rintro rfl; exact yB (by simpa using hB.2 0 F.zero_mem _ zB))
    (by rintro rfl; exact zA (by simpa using hA.2 0 F.zero_mem _ yA))
  rw [trace_mul_comm] at t1 t2
  rcases t3 h.card (p := fun a => (Form.cur w y a * z).trace = 0) (r := fun a => Form.cur w y a ∈ B)
    (fun a ha => or_iff_not_imp_left.2 fun t =>
      ((nb _ (h.cur w hw y hy a ha) z hz t).resolve_left fun e => zA e.2).1) with e | e
  · exact mul_ne_zero t1 t2 (trace_eq_zero_of_T3_cur w y z e).2
  · exact yB (h.both hB hw hy t1 e).2

theorem RootElementSet.subset_of_trace_ne_zero_mem (h : RootElementSet F Ω) {S : Set (Mat m k)} (hS : IsClosedUnderSubfield F S) {ω : Mat m k} (hω : ω ∈ Ω)
    (h0 : ω ≠ 0) (H : ∀ y ∈ Ω, (y * ω).trace ≠ 0 → y ∈ S) : Ω ⊆ S := by
  intro y hy
  rcases eq_or_ne y 0 with rfl | y0
  · obtain ⟨w, hw, t1, -⟩ := h.nb ω hω ω hω h0 h0
    simpa using hS.2 0 F.zero_mem _ (H w hw (by rwa [trace_mul_comm]))
  obtain ⟨w, hw, t1, t2⟩ := h.nb y hy ω hω y0 h0
  rcases t3 h.card (p := fun a => (Form.cur y w a * ω).trace = 0) (r := fun a => Form.cur y w a ∈ S)
    (fun a ha => or_iff_not_imp_left.2 fun t => H _ (h.cur y hy w hw a ha) t) with e | e
  · exact absurd (trace_eq_zero_of_T3_cur y w ω e).1 (by rwa [trace_mul_comm])
  · exact (h.both hS hy hw t1 e).1

theorem fld {l : ℕ} [Fact l.Prime] [CharP k l] (F : Subfield k) [Finite F] :
    ∃ f, 0 < f ∧ l ^ f = Nat.card F ∧ ∀ a, a ∈ F ↔ a ^ l ^ f = a := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F l
  have h1 : ∀ a ∈ F, a ^ l ^ (n : ℕ) = a := fun a ha => by
    have := congrArg Subtype.val (FiniteField.pow_card (⟨a, ha⟩ : F))
    rw [hn] at this; simpa using this
  refine ⟨n, n.2, by rw [Nat.card_eq_fintype_card, hn], fun a => ⟨h1 a, fun ha => ?_⟩⟩
  have hq : 1 < l ^ (n : ℕ) := hn ▸ Fintype.one_lt_card
  have hp := FiniteField.X_pow_card_sub_X_ne_zero k hq
  have sub : (Finset.univ.map ⟨(Subtype.val : F → k), Subtype.val_injective⟩) ⊆
      (Polynomial.X ^ l ^ (n : ℕ) - Polynomial.X : Polynomial k).roots.toFinset := fun b hb => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hb
    simp [hp, sub_eq_zero, h1 c c.2]
  have e := Finset.eq_of_subset_of_card_le sub ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (by
      rw [FiniteField.X_pow_card_sub_X_natDegree_eq k hq]; simp [hn])))
  have : a ∈ (Polynomial.X ^ l ^ (n : ℕ) - Polynomial.X : Polynomial k).roots.toFinset := by
    simp [hp, sub_eq_zero, ha]
  rw [← e] at this
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 this
  exact c.2

end LarsenPinkRootElements.Form
end
