import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.InductionInGroup
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.InducedMatrices
variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {α β γ : Type}
def blk (A : Matrix α β (Matrix n n R)) : Matrix (α × n) (β × n) R := Matrix.of fun a b => A a.1 b.1 a.2 b.2
omit [DecidableEq n] in
theorem blk_mul [Fintype β] (A : Matrix α β (Matrix n n R)) (B : Matrix β γ (Matrix n n R)) : blk (A * B) = blk A * blk B := by
  ext a b; simp [blk, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
omit [Fintype n] in
theorem blk_one [DecidableEq α] : blk (1 : Matrix α α (Matrix n n R)) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩; by_cases h : a = b <;> simp [blk, Matrix.one_apply, h]
omit [Fintype n] [DecidableEq n] in
theorem blk_sub (A B : Matrix α β (Matrix n n R)) : blk (A - B) = blk A - blk B := rfl
theorem blk_diag [Fintype α] (A : α → Matrix n n R) : (blk (diagonal A)).det = ∏ a, (A a).det := by
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm n α)]
  congr 1
  ext ⟨a, i⟩ ⟨b, j⟩; by_cases h : i = j <;> simp [blk, blockDiagonal_apply, diagonal_apply, h]
theorem cyc {ι : Type} [Fintype ι] (m : ι → ℕ) (A : ι → Matrix n n R) (x : R) (M : Matrix (Σ i, Fin (m i + 1)) (Σ i, Fin (m i + 1)) (Matrix n n R))
    (hM : ∀ a b, M a b = if a.1 = b.1 ∧ (a.2 : ℕ) = b.2 + 1 then 1 else if a.1 = b.1 ∧ (a.2 : ℕ) = 0 ∧ (b.2 : ℕ) = m b.1 then A b.1 else 0) :
    (1 - x • blk M).det = ∏ i, (1 - x ^ (m i + 1) • A i).det := by
  let Sh : Matrix (Σ i, Fin (m i + 1)) (Σ i, Fin (m i + 1)) (Matrix n n R) := Matrix.of fun a b => if a.1 = b.1 ∧ (a.2 : ℕ) = b.2 + 1 then x • 1 else 0
  let V : Matrix (Σ i, Fin (m i + 1)) ι (Matrix n n R) := Matrix.of fun a i => if a.1 = i then x ^ (a.2 : ℕ) • 1 else 0
  let P : Matrix (Σ i, Fin (m i + 1)) ι (Matrix n n R) := Matrix.of fun a i => if a.1 = i ∧ (a.2 : ℕ) = 0 then 1 else 0
  let Q : Matrix ι (Σ i, Fin (m i + 1)) (Matrix n n R) := Matrix.of fun i b => if i = b.1 ∧ (b.2 : ℕ) = m b.1 then x • A i else 0
  have h1 : (1 - Sh) * V = P := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    refine Matrix.ext fun ⟨i, k⟩ j => ?_
    rw [Matrix.sub_apply, Matrix.mul_apply]
    induction k using Fin.cases with
    | zero => simp [Sh, V, P]
    | succ k =>
      rw [Finset.sum_eq_single ⟨i, k.castSucc⟩]
      · by_cases h : i = j <;> simp [Sh, V, P, h, smul_smul, pow_succ]
      · rintro ⟨i', l⟩ - h
        by_cases e : i = i'
        · subst e
          have : (k : ℕ) ≠ l := fun e => h (by congr 1; exact Fin.ext e.symm)
          simp [Sh, this]
        · simp [Sh, e]
      · simp
  have h2 : x • M = Sh + P * Q := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single b.1 (fun j _ h => by simp [Q, h]) (by simp), Matrix.smul_apply, hM]
    simp only [Sh, P, Q, of_apply]
    split_ifs <;> simp_all
  have h3 : Q * V = diagonal fun i => x ^ (m i + 1) • A i := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, Fin.last _⟩]
    · by_cases h : i = j <;> simp [Q, V, h, smul_smul, pow_succ, diagonal_apply]
    · rintro ⟨i', l⟩ - h
      by_cases e : i = i'
      · subst e
        have : (l : ℕ) ≠ m i := fun e => h (by congr 1; exact Fin.ext e)
        simp [Q, this]
      · simp [Q, e]
    · simp
  have h4 : (blk (1 - Sh)).det = 1 := by
    rw [← det_transpose, BlockTriangular.det (b := fun a => (a.1.2 : ℕ))]
    · refine Finset.prod_eq_one fun k _ => ?_
      refine (congrArg det ?_).trans det_one
      ext ⟨a, ha⟩ ⟨b, hb⟩
      have : (b.1.2 : ℕ) ≠ a.1.2 + 1 := by omega
      rw [blk_sub, blk_one]
      simp [toSquareBlock_def, blk, Sh, this, one_apply, eq_comm]
    · intro a b h
      have h' : (b.1.2 : ℕ) ≠ a.1.2 + 1 := by dsimp only at h; omega
      have : b ≠ a := by rintro rfl; exact h.false
      rw [blk_sub, blk_one]
      simp [blk, Sh, this, h']
  have h5 : 1 - x • blk M = blk (1 - Sh) * (1 - blk V * blk Q) := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, ← blk_mul, ← blk_mul, h1, ← blk_sub, sub_sub, ← h2, blk_sub, blk_one]; rfl
  rw [h5, det_mul, h4, one_mul, det_one_sub_mul_comm, ← blk_mul, h3, ← blk_one, ← blk_sub, ← blk_diag, ← diagonal_one, diagonal_sub]
open ProductFormulaTraceTheory ProductFormulaTraceTheory.InductionInGroup
variable {G : Type} [Group G] {H : Subgroup G} {d : ℕ} {f : MatrixValuedFunction G R d}
def IsLeftTransversal (H : Subgroup G) (r : α → G) : Prop := ∀ h, ∃! b, (r b)⁻¹ * h ∈ H
def ex (H : Subgroup G) (f : MatrixValuedFunction G R d) : MatrixValuedFunction G R d := fun g => if g ∈ H then f g else 0
def bm (H : Subgroup G) (f : MatrixValuedFunction G R d) (r : α → G) (r' : β → G) (g : G) := blk (Matrix.of fun a b => ex H f ((r a)⁻¹ * g * r' b))
theorem inducedBlockMatrix_mul₃ [Fintype β] (hf : IsMultiplicativeOn₄ H f) (r : α → G) {r' : β → G} (h : IsLeftTransversal H r') (r'' : γ → G) (g g' : G) :
    bm H f r r' g * bm H f r' r'' g' = bm H f r r'' (g * g') := by
  rw [bm, bm, bm, ← blk_mul]
  congr 1
  refine Matrix.ext fun a c => ?_
  obtain ⟨b, hb, un⟩ := h (g' * r'' c)
  rw [← mul_assoc] at hb
  rw [Matrix.mul_apply, Finset.sum_eq_single b (fun b' _ e => by
    have : (r' b')⁻¹ * g' * r'' c ∉ H := fun h => e (un b' (by rwa [mul_assoc] at h))
    simp [ex, this]) (by simp)]
  have e : (r a)⁻¹ * (g * g') * r'' c = (r a)⁻¹ * g * r' b * ((r' b)⁻¹ * g' * r'' c) := by group
  simp only [of_apply, ex, e, H.mul_mem_cancel_right hb, if_pos hb]
  split_ifs with h
  · exact (hf.2 _ h _ hb).symm
  · simp
theorem inducedBlockMatrix_eq_one [DecidableEq α] {r : α → G} (h : IsLeftTransversal H r) (g : G) (hg : ∀ x, x⁻¹ * g * x ∈ H ∧ f (x⁻¹ * g * x) = 1) : bm H f r r g = 1 := by
  rw [bm, ← blk_one]
  congr 1
  refine Matrix.ext fun a b => ?_
  by_cases e : a = b
  · subst e; simp [ex, hg]
  · have : (r a)⁻¹ * g * r b ∉ H := fun h' => e ((h (g * r b)).unique (by rwa [← mul_assoc]) (by rw [← mul_assoc]; exact (hg _).1))
    simp [e, ex, this]
theorem tv_pow_mul_of_rp {g : G} {y : α → G} {m : α → ℕ} (h : IsCosetOrbitRepresentatives H g y fun i => m i + 1) : IsLeftTransversal H fun a : Σ i, Fin (m i + 1) => g ^ (a.2 : ℕ) * y a.1 := by
  have z : ∀ i (k : ℤ), ((m i + 1 : ℕ) : ℤ) ∣ k ↔ (y i)⁻¹ * g ^ k * y i ∈ H := fun i k => by
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [Int.natCast_dvd_natCast, zpow_natCast]; exact h.2.2 i k
    · rw [dvd_neg, Int.natCast_dvd_natCast, ← H.inv_mem_iff]; convert h.2.2 i k using 2; group
  intro x
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨i, k, hk⟩ := h.1 x
    have h0 : (0 : ℤ) < (m i + 1 : ℕ) := by positivity
    have h1 := Int.emod_nonneg (-k) h0.ne'
    have h2 := Int.emod_lt_of_pos (-k) h0
    refine ⟨⟨i, ⟨(-k % (m i + 1 : ℕ)).toNat, by omega⟩⟩, ?_⟩
    have := H.mul_mem ((z i _).1 (Int.dvd_self_sub_emod (x := -k))) hk
    dsimp only
    rw [← zpow_natCast, Int.toNat_of_nonneg h1]
    generalize -k % (m i + 1 : ℕ) = t at this
    convert this using 1; group
  · rintro ⟨i, k⟩ ⟨j, l⟩ a b
    have : (y i)⁻¹ * g ^ ((l : ℕ) - (k : ℕ) : ℤ) * y j ∈ H := by convert H.mul_mem a (H.inv_mem b) using 1; group
    obtain rfl := h.2.1 _ _ _ this
    have := Int.eq_zero_of_abs_lt_dvd ((z i _).2 this) (by rw [abs_lt]; omega)
    congr 1; omega
theorem charpolyRev_induced_eq_prod_expand [Fintype α] (hf : IsMultiplicativeOn₄ H f) {g : G} {y : α → G} {m : α → ℕ} (h : IsCosetOrbitRepresentatives H g y fun i => m i + 1) :
    (bm H f (fun a : Σ i, Fin (m i + 1) => g ^ (a.2 : ℕ) * y a.1) (fun a => g ^ (a.2 : ℕ) * y a.1) g).charpolyRev =
      ∏ i, expand R (m i + 1) (f ((y i)⁻¹ * g ^ (m i + 1) * y i)).charpolyRev := by
  refine (cyc m (fun i => (f ((y i)⁻¹ * g ^ (m i + 1) * y i)).map C) X
    (Matrix.of fun a b => (ex H f ((g ^ (a.2 : ℕ) * y a.1)⁻¹ * g * (g ^ (b.2 : ℕ) * y b.1))).map C) ?_).trans (Finset.prod_congr rfl fun i _ => ?_)
  · rintro ⟨i, k⟩ ⟨j, l⟩
    have hm := (h.2.2 j _).1 dvd_rfl
    simp only [of_apply]
    split_ifs with a b
    · obtain ⟨rfl, a⟩ := a
      rw [a, show (g ^ (l + 1 : ℕ) * y i)⁻¹ * g * (g ^ (l : ℕ) * y i) = 1 by group]; simp [ex, hf.1]
    · obtain ⟨rfl, b, c⟩ := b
      rw [b, c, show (g ^ 0 * y i)⁻¹ * g * (g ^ m i * y i) = (y i)⁻¹ * g ^ (m i + 1) * y i by group, ex, if_pos hm]
    · rw [ex, if_neg]
      · simp
      intro c
      rw [mul_assoc] at c
      by_cases e : (l : ℕ) = m j
      · cases (tv_pow_mul_of_rp h _).unique (y₁ := ⟨i, k⟩) (y₂ := ⟨j, 0⟩) c (by rw [e]; convert hm using 1; simp; group)
        exact b ⟨rfl, rfl, e⟩
      · cases (tv_pow_mul_of_rp h _).unique (y₁ := ⟨i, k⟩) (y₂ := ⟨j, ⟨l + 1, by omega⟩⟩) c (by convert H.one_mem using 1; group)
        exact a ⟨rfl, rfl⟩
  · rw [charpolyRev, AlgHom.map_det]
    congr 1
    ext a b : 1
    by_cases e : a = b <;> simp [e]
theorem ind [H.FiniteIndex] (hf : IsMultiplicativeOn₄ H f) : ∃ U : G →* GL (Fin (H.index * d)) R, (∀ g, (∀ x, x⁻¹ * g * x ∈ H ∧ f (x⁻¹ * g * x) = 1) → U g = 1) ∧
    (∀ g (ι : Type) [Fintype ι] (y : ι → G) (m : ι → ℕ), IsCosetOrbitRepresentatives H g y m → (∀ i, m i ≠ 0) → (U g).val.charpolyRev = ∏ i, expand R (m i) (f ((y i)⁻¹ * g ^ m i * y i)).charpolyRev) ∧
    ∀ g (ι : Type) [Fintype ι] (r : ι → G), IsLeftTransversal H r → (U g).val.trace = ∑ i, (ex H f ((r i)⁻¹ * g * r i)).trace := by
  have := Fintype.ofFinite (G ⧸ H)
  obtain ⟨q, h⟩ : ∃ q : G ⧸ H → G, IsLeftTransversal H q := ⟨Quotient.out, fun x => by
    simp only [← QuotientGroup.eq, QuotientGroup.out_eq']; exact existsUnique_eq⟩
  have h1 : ∀ x : G, x⁻¹ * 1 * x ∈ H ∧ f (x⁻¹ * 1 * x) = 1 := by simp [hf.1]
  let e : (G ⧸ H) × Fin d ≃ Fin (H.index * d) := Fintype.equivFinOfCardEq (by simp [Subgroup.index])
  let U : G →* Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) R := ⟨⟨bm H f q q, inducedBlockMatrix_eq_one h 1 h1⟩, fun a b => (inducedBlockMatrix_mul₃ hf _ h _ a b).symm⟩
  have hU : ∀ g (ι : Type) [Fintype ι] (r : ι → G), IsLeftTransversal H r → U g = bm H f q r g * bm H f r q 1 ∧
      bm H f r r g = bm H f r q 1 * bm H f q r g := fun g ι _ r hr => by
    rw [inducedBlockMatrix_mul₃ hf _ h, inducedBlockMatrix_mul₃ hf _ hr, mul_one, one_mul]; exact ⟨rfl, rfl⟩
  refine ⟨((reindexAlgEquiv R R e).toRingEquiv.toMonoidHom.comp U).toHomUnits, fun g hg => Units.ext ?_, fun g ι _ y m hr hm => ?_, fun g ι _ r hr => ?_⟩
  · change reindexAlgEquiv R R e (bm H f _ _ g) = 1
    rw [inducedBlockMatrix_eq_one h g hg, map_one]
  · obtain ⟨m, rfl⟩ : ∃ m' : ι → ℕ, m = fun i => m' i + 1 := ⟨fun i => m i - 1, funext fun i => by have := hm i; dsimp only; omega⟩
    change (reindex e e (U g)).charpolyRev = _
    rw [← reverse_charpoly, charpoly_reindex, reverse_charpoly, ← charpolyRev_induced_eq_prod_expand hf hr, (hU g _ _ (tv_pow_mul_of_rp hr)).1, (hU g _ _ (tv_pow_mul_of_rp hr)).2, charpolyRev, charpolyRev,
      Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul]
  · change (reindex e e (U g)).trace = _
    have : (reindex e e (U g)).trace = (U g).trace := e.symm.sum_comp fun a => U g a a
    rw [this, (hU g _ _ hr).1, trace_mul_comm, ← (hU g _ _ hr).2]
    simp [trace, bm, blk, Fintype.sum_prod_type]
theorem exists_ik_eq_prod_expand (H : Subgroup G) [H.FiniteIndex] (g : (⊤ : Subgroup G)) : ∃ (ι : Type) (_ : Fintype ι) (y : ι → G) (m : ι → ℕ), IsCosetOrbitRepresentatives H g.1 y m ∧
    (∀ i, m i ≠ 0) ∧ ∀ (R : Type) [CommRing R] (κ : G → R[X]), ik H ⊤ κ g = ∏ i, expand R (m i) (κ ((y i)⁻¹ * g.1 ^ m i * y i)) := by
  obtain ⟨ι, fi, y, m, a, b, -, c⟩ := exists_inducedFactor_eq_prod_expand (H.subgroupOf ⊤) g
  exact ⟨ι, fi, fun i => (y i).1, m, ⟨fun h => a.1 ⟨h, trivial⟩, a.2.1, a.2.2⟩, b, fun R _ κ => c R fun h => κ h⟩
end PadicSections.G.FunctionFieldLanglands.InducedMatrices
theorem PadicSections.G.FunctionFieldLanglands.inducedMatrices_holds : PadicSections.G.FunctionFieldLanglands.InducedMatrixStatement := by
  intro G R _ _ H _ d f hf
  obtain ⟨U, a, b, -⟩ := InducedMatrices.ind hf
  refine ⟨U, a, fun g => ?_⟩
  obtain ⟨ι, _, y, m, c, d, e⟩ := InducedMatrices.exists_ik_eq_prod_expand H g
  rw [e, b g ι y m c d]; rfl
