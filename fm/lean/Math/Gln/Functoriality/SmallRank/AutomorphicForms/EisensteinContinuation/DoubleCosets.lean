import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
open Matrix Module
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.L
open SymplecticTransfer AdelicSymplecticBasics
section ring
variable {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] {n : ℕ}
def wl (lam : Fin n → ℤ) : Fin n ⊕ Fin n → ℤ := Sum.elim lam fun i => -lam i
def qj (n j : ℕ) : Fin n → ℤ := fun i => if (i : ℕ) < j then 1 else 0
theorem maximalParabolicWeight_eq_wl (n j : ℕ) : maximalParabolicWeight n j = wl (qj n j) := by
  funext x; rcases x with i | i <;> simp only [maximalParabolicWeight, wl, qj, Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> simp
def Fil (wt' wt : ι → ℤ) (g : Matrix ι ι A) : Prop := ∀ a b, wt' a < wt b → g a b = 0
theorem Fil.map {B : Type} [CommRing B] {wt' wt : ι → ℤ} {g : Matrix ι ι A} (h : Fil wt' wt g) (f : A →+* B) :
    Fil wt' wt (g.map f) := fun a b e => by simp [h a b e]
theorem Fil.conj {wt' wt : ι → ℤ} {g δ x : Matrix ι ι A} (h : Fil wt' wt g) (h' : Fil wt wt' δ)
    (e : g * δ = 1) (hx : Rad wt x) : Rad wt' (g * x * δ) := fun a a' hle => by
  have : g * x * δ = 1 + g * (x - 1) * δ := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, e]; abel
  rw [this, Matrix.add_apply, add_eq_left, mul_apply]
  refine Finset.sum_eq_zero fun b' _ => ?_
  by_cases h1 : wt b' < wt' a'
  · rw [h' _ _ h1, mul_zero]
  rw [mul_apply, Finset.sum_eq_zero, zero_mul]
  intro b _
  by_cases h2 : wt' a < wt b
  · rw [h _ _ h2, zero_mul]
  · rw [Matrix.sub_apply, hx b b' (by omega), sub_self, mul_zero]
theorem Fil.inv {l l' : Fin n → ℤ} {g : Sp n A} (h : Fil (wl l') (wl l) g.val) : Fil (wl l) (wl l') (g⁻¹).val := by
  have e : (g⁻¹).val = fromBlocks g.val.toBlocks₂₂ᵀ (-g.val.toBlocks₁₂ᵀ) (-g.val.toBlocks₂₁ᵀ) g.val.toBlocks₁₁ᵀ := by
    rw [SymplecticGroup.coe_inv]
    conv_lhs => rw [← fromBlocks_toBlocks g.val]
    simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]
  rw [e]
  rintro (a | a) (b | b) hh <;> simp only [wl, Sum.elim_inl, Sum.elim_inr] at hh
  · exact h (.inr b) (.inr a) (by simp only [wl, Sum.elim_inr]; omega)
  · exact neg_eq_zero.2 (h (.inl b) (.inr a) (by simp only [wl, Sum.elim_inr, Sum.elim_inl]; omega))
  · exact neg_eq_zero.2 (h (.inr b) (.inl a) (by simp only [wl, Sum.elim_inr, Sum.elim_inl]; omega))
  · exact h (.inl b) (.inl a) (by simp only [wl, Sum.elim_inl]; omega)
theorem Fil.conj_iff {l l' : Fin n → ℤ} {g : Sp n A} (h : Fil (wl l') (wl l) g.val) (x : Sp n A) :
    x ∈ unipotentRadicalSp (wl l) A ↔ g * x * g⁻¹ ∈ unipotentRadicalSp (wl l') A := by
  simp only [mem_unipotentRadicalSp]
  refine ⟨fun hx => h.conj h.inv (congrArg Subtype.val (mul_inv_cancel g)) hx, fun hx => ?_⟩
  have := h.inv.conj h (congrArg Subtype.val (inv_mul_cancel g)) hx
  have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
  rw [← e]; exact this
theorem mS_mem_unipotentRadicalSp_iff_rad {l : Fin n → ℤ} {a : GL (Fin n) A} : mS a ∈ unipotentRadicalSp (wl l) A ↔ Rad l a.val := by
  rw [mem_unipotentRadicalSp]
  refine ⟨fun h i j e => by simpa [siegelLevi_val, one_apply] using h (.inl i) (.inl j) e, fun h => ?_⟩
  have h' : Rad l (a⁻¹).val := h.inv (Units.inv_mul a)
  rintro (i | i) (j | j) e
  · simpa [siegelLevi_val, one_apply] using h i j e
  · simp [siegelLevi_val]
  · simp [siegelLevi_val]
  · have := h' j i (by simp only [wl, Sum.elim_inr] at e; omega)
    simp only [siegelLevi_val, fromBlocks_apply₂₂, transpose_apply, this, one_apply, Sum.inr.injEq, eq_comm]
theorem nS_mem_unipotentRadicalSp_wl_iff {l : Fin n → ℤ} {b : Sym n A} : nS b ∈ unipotentRadicalSp (wl l) A ↔ ∀ i j, l i ≤ -l j → b.1 i j = 0 := by
  rw [mem_unipotentRadicalSp]
  refine ⟨fun h i j e => by simpa [siegelUnipotent_val] using h (.inl i) (.inr j) e, fun h => ?_⟩
  rintro (i | i) (j | j) e
  · simp [siegelUnipotent_val, one_apply]
  · simpa [siegelUnipotent_val] using h i j e
  · simp [siegelUnipotent_val]
  · simp [siegelUnipotent_val, one_apply]
theorem cols (g : Sp n A) (x y) : ∑ i, g.val (.inl i) x * g.val (.inr i) y - ∑ i, g.val (.inr i) x * g.val (.inl i) y
    = -Matrix.J (Fin n) A x y := by
  have := congrFun₂ (SymplecticGroup.mem_iff'.1 g.2) x y
  rw [← this]
  simp [mul_apply, Matrix.J, Fintype.sum_sum_type, one_apply]
  abel
end ring
variable {K : Type} [Field K] {n : ℕ}
theorem ginv {X : Type} [Fintype X] [DecidableEq X] (C : Matrix (Fin n) X K) :
    ∃ G : Matrix X (Fin n) K, C * G * C = C ∧ G * C * G = G := by
  set f := Matrix.toLin' C
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g', hg'⟩ := LinearMap.exists_extend g
  have e : C * LinearMap.toMatrix' g' * C = C := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun hg' ⟨f x, x, rfl⟩
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨f x, x, rfl⟩)
    exact (congrArg f h1).trans h2
  refine ⟨LinearMap.toMatrix' g' * C * LinearMap.toMatrix' g', ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, e]
  · set G := LinearMap.toMatrix' g'
    calc G * C * G * C * (G * C * G) = G * (C * G * C) * (G * C * G) := by simp only [Matrix.mul_assoc]
      _ = G * C * (G * C * G) := by rw [e]
      _ = G * (C * G * C) * G := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e]
theorem adapted {U₁ U₃ : Submodule K (Fin n → K)} (h : U₁ ≤ U₃) : ∃ (a : GL (Fin n) K) (l : Fin n → ℤ),
    Antitone l ∧ (∀ i, l i = 1 ∨ l i = 0 ∨ l i = -1) ∧ (∀ v ∈ U₁, ∀ i, l i < 1 → (a.val *ᵥ v) i = 0) ∧
    (∀ v ∈ U₃, ∀ i, l i < 0 → (a.val *ᵥ v) i = 0) ∧ (∀ i, l i = 1 → (fun k => (a⁻¹).val k i) ∈ U₁) ∧
    ∀ i, 0 ≤ l i → (fun k => (a⁻¹).val k i) ∈ U₃ := by
  classical
  have i0 : LinearIndepOn K id (∅ : Set (Fin n → K)) := linearIndepOn_empty K _
  set s₁ := i0.extend (Set.empty_subset (U₁ : Set (Fin n → K)))
  have i1 : LinearIndepOn K id s₁ := i0.linearIndepOn_extend _
  have b1 : s₁ ⊆ U₁ := i0.extend_subset _
  set s₂ := i1.extend (b1.trans h)
  have i2 : LinearIndepOn K id s₂ := i1.linearIndepOn_extend _
  have b2 : s₂ ⊆ U₃ := i1.extend_subset _
  have c1 : s₁ ⊆ s₂ := i1.subset_extend _
  set B0 := Basis.extend i2
  have c2 := i2.subset_extend (Set.subset_univ s₂)
  set e := B0.indexEquiv (Pi.basisFun K (Fin n))
  set l0 : Fin n → ℤ := fun i => if (e.symm i).1 ∈ s₁ then 1 else if (e.symm i).1 ∈ s₂ then 0 else -1 with hl0
  set σ := Tuple.sort fun i => -l0 i
  set B := (B0.reindex e).reindex σ.symm
  have hB : ∀ i, B i = (e.symm (σ i)).1 := fun i => by simp [B, B0]
  have rp : ∀ (s : Set (Fin n → K)), s ⊆ s₂ → ∀ v ∈ Submodule.span K s, ∀ i, B i ∉ s → B.repr v i = 0 := by
    intro s hs v hv i hi
    have sub : s ⊆ B '' {i | B i ∈ s} := fun x hx =>
      ⟨σ.symm (e ⟨x, c2 (hs hx)⟩), by simp [hB, hx], by simp [hB]⟩
    have : v ∈ Submodule.span K (B '' {i | B i ∈ s}) := Submodule.span_mono sub hv
    exact Finsupp.notMem_support_iff.1 fun hh => hi (B.repr_support_subset_of_mem_span _ this hh)
  let a : GL (Fin n) K := ⟨B.toMatrix (Pi.basisFun K (Fin n)), (Pi.basisFun K (Fin n)).toMatrix B,
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have ha : ∀ v i, (a.val *ᵥ v) i = B.repr v i := fun v i => by
    have := congrFun (Basis.toMatrix_mulVec_repr (Pi.basisFun K (Fin n)) B v) i
    have e2 : ⇑((Pi.basisFun K (Fin n)).repr v) = v := funext fun k => by simp
    rw [e2] at this
    exact this
  have ha' : ∀ i, (fun k => (a⁻¹).val k i) = B i := fun i => funext fun k => by
    change (Pi.basisFun K (Fin n)).toMatrix B k i = _
    simp [Basis.toMatrix_apply]
  refine ⟨a, fun i => l0 (σ i), fun i j hij => ?_, fun i => ?_, fun v hv i hi => ?_, fun v hv i hi => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · have := Tuple.monotone_sort (fun i => -l0 i) hij
    simpa using this
  · simp only [hl0]; split_ifs <;> simp
  · rw [ha]
    refine rp s₁ c1 v (i0.subset_span_extend _ hv) i fun hh => ?_
    simp [hl0, ← hB, hh] at hi
  · rw [ha]
    refine rp s₂ le_rfl v (i1.subset_span_extend _ hv) i fun hh => ?_
    simp only [hl0, ← hB, hh] at hi
    split_ifs at hi <;> simp at hi
  · rw [ha']
    simp only [hl0, ← hB] at hi
    by_contra hh
    have : B i ∉ s₁ := fun h1 => hh (b1 h1)
    simp only [this, if_false] at hi
    split_ifs at hi <;> simp at hi
  · rw [ha']
    simp only [hl0, ← hB] at hi
    split_ifs at hi with h1 h2
    exacts [h (b1 h1), b2 h2, by simp at hi]
theorem J_zero {l : Fin n → ℤ} (h : ∀ i, 0 ≤ l i ∧ l i ≤ 1) {x y} (hx : wl l x = 1) (hy : 0 ≤ wl l y) :
    Matrix.J (Fin n) K x y = 0 := by
  rcases x with x | x <;> rcases y with y | y <;> simp only [wl, Sum.elim_inl, Sum.elim_inr] at hx hy
  · simp [Matrix.J]
  · have : x ≠ y := by rintro rfl; omega
    simp [Matrix.J, this]
  · have := h x; omega
  · simp [Matrix.J]
theorem exists_std (q : Fin n → ℤ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (γ : Sp n K) : ∃ a b, ∃ l : Fin n → ℤ,
    Antitone l ∧ (∀ i, l i = 1 ∨ l i = 0 ∨ l i = -1) ∧ Fil (wl l) (wl q) (mS a * nS b * γ).val := by
  classical
  let X := {x // wl q x = 1}
  let Y := {x // 0 ≤ wl q x}
  let TX : Sp n K → Matrix (Fin n) X K := fun g => of fun i x => g.val (.inl i) x.1
  let TY : Sp n K → Matrix (Fin n) Y K := fun g => of fun i x => g.val (.inl i) x.1
  let BX : Sp n K → Matrix (Fin n) X K := fun g => of fun i x => g.val (.inr i) x.1
  let BY : Sp n K → Matrix (Fin n) Y K := fun g => of fun i x => g.val (.inr i) x.1
  have rel : ∀ g : Sp n K, (TX g)ᵀ * BY g = (BX g)ᵀ * TY g := fun g => by
    ext x y
    have := cols g x.1 y.1
    rw [J_zero hq x.2 y.2, neg_zero, sub_eq_zero] at this
    exact this
  have relX : (TX γ)ᵀ * BX γ = (BX γ)ᵀ * TX γ := by
    ext x y
    exact congrFun₂ (rel γ) x ⟨y.1, by rw [y.2]; simp⟩
  set A : Matrix _ X K := TX γ
  set C : Matrix _ X K := BX γ
  obtain ⟨G, g1, g2⟩ := ginv C
  let b : Sym n K := ⟨-(A * G + Gᵀ * Aᵀ - Gᵀ * (Aᵀ * C) * G), by
    change _ᵀ = _
    simp only [transpose_neg, transpose_sub, transpose_add, transpose_mul, transpose_transpose, relX,
      Matrix.mul_assoc, add_comm]⟩
  set g := nS b * γ with hg
  have gv : g.val = fromBlocks 1 b.1 0 1 * γ.val := rfl
  have eB : ∀ i x, g.val (.inr i) x = γ.val (.inr i) x := fun i x => by
    simp [gv, mul_apply, Fintype.sum_sum_type, one_apply]
  have eT : (TX g) = A + b.1 * C := by
    ext i x; simp [TX, A, C, BX, gv, mul_apply, Fintype.sum_sum_type, one_apply]
  have eC : (BX g) = C := by ext i x; exact eB _ _
  have k1 : (TX g) * G = 0 := by
    have h1 : G * (C * G) = G := by rw [← Matrix.mul_assoc, g2]
    simp only [eT, b, Matrix.add_mul, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_assoc, h1]
    abel
  have k2 : (TX g)ᵀ * (BY g) = 0 := by
    have h1 : TX g = TX g * (1 - G * C) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, k1]; simp
    have h2 : C * (1 - G * C) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, g1]; simp
    rw [h1, transpose_mul, Matrix.mul_assoc, rel, eC, ← Matrix.mul_assoc, ← transpose_mul, h2]; simp
  have k3 : Cᵀ * (TY g) = 0 := by rw [← eC, ← rel, k2]
  obtain ⟨a, l, h1, h2, h3, h4, h5, h6⟩ := adapted (U₁ := Submodule.span K (Set.range (TX g)ᵀ))
    (U₃ := LinearMap.ker (Matrix.toLin' Cᵀ)) (Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact funext fun z => congrFun₂ k3 z ⟨x.1, by rw [x.2]; simp⟩))
  refine ⟨a, b, l, h1, h2, fun x y hxy => ?_⟩
  rw [mul_assoc, ← hg]
  have hy : wl q y = 1 ∨ wl q y = 0 ∨ wl q y = -1 := by
    rcases y with y | y <;> simp only [wl, Sum.elim_inl, Sum.elim_inr] <;> have := hq y <;> omega
  have mv : (mS a * g).val = fromBlocks a.val 0 0 (a⁻¹).valᵀ * g.val := rfl
  rcases x with i | i <;> simp only [wl, Sum.elim_inl, Sum.elim_inr] at hxy <;> have := h2 i
  · have e : (mS a * g).val (.inl i) y = (a.val *ᵥ fun k => g.val (.inl k) y) i := by
      simp [mv, mul_apply, Fintype.sum_sum_type, mulVec, dotProduct]
    rw [e]
    rcases hy with hy | hy | hy
    · exact h3 _ (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩) i (hy ▸ hxy)
    · exact h4 _ (funext fun z => congrFun₂ k3 z ⟨y, hy.ge⟩) i (hy ▸ hxy)
    · change _ < wl q y at hxy; omega
  · have e : (mS a * g).val (.inr i) y = ∑ k, (a⁻¹).val k i * g.val (.inr k) y := by
      simp [mv, mul_apply, Fintype.sum_sum_type]
    rw [e]
    change _ < wl q y at hxy
    rcases hy with hy | hy | hy
    · have := congrFun (h6 i (by omega)) ⟨y, hy⟩
      simpa [mulVec, dotProduct, C, BX, eB, mul_comm] using this
    · have m := h5 i (by omega)
      refine Submodule.span_induction (p := fun v _ => ∑ k, v k * g.val (.inr k) y = 0) ?_ (by simp) ?_ ?_ m
      · rintro _ ⟨x, rfl⟩; exact congrFun₂ k2 x ⟨y, hy.ge⟩
      · intro u v _ _ p p'; simp [add_mul, Finset.sum_add_distrib, p, p']
      · intro c v _ p; simp [mul_assoc, ← Finset.mul_sum, p]
    · omega
end EisensteinContinuation.L
