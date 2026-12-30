import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Statement
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q.MatrixLimitBlockForm

section Lim
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type} [Field K]
variable {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}

theorem limit_matrix_fun_mul (g h : ∀ j, GL ι (k j)) :
    limitMatrix₃ π (fun j => g j * h j) = limitMatrix₃ π g * limitMatrix₃ π h := by
  ext a b
  simp only [limitMatrix₃, Matrix.of_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
  congr 1
  ext j
  simp [Matrix.mul_apply, Finset.sum_apply]

theorem limit_matrix_fun_one : limitMatrix₃ π (fun _ => (1 : GL ι (k _))) = (1 : Matrix ι ι K) := by
  ext a b
  by_cases h : a = b
  · subst h
    simp only [limitMatrix₃, Matrix.of_apply, Units.val_one, Matrix.one_apply_eq]
    exact map_one π
  · simp only [limitMatrix₃, Matrix.of_apply, Units.val_one, Matrix.one_apply_ne h]
    exact map_zero π

def limitGL (π : (∀ j, k j) →+* K) (g : ∀ j, GL ι (k j)) : GL ι K where
  val := limitMatrix₃ π g
  inv := limitMatrix₃ π fun j => (g j)⁻¹
  val_inv := by rw [← limit_matrix_fun_mul]; simp only [mul_inv_cancel]; exact limit_matrix_fun_one
  inv_val := by rw [← limit_matrix_fun_mul]; simp only [inv_mul_cancel]; exact limit_matrix_fun_one

theorem limitGL_congr (hU : LarsenPinkRootElements.IsUltraproduct U π) {g h : ∀ j, GL ι (k j)} (e : ∀ᶠ j in (U : Filter ℕ), g j = h j) :
    limitGL π g = limitGL π h := by
  refine Units.ext ?_
  ext a b
  show π _ = π _
  rw [LarsenPinkRootElements.LarsenPinkInequality₂.pi_eq hU]
  filter_upwards [e] with j hj
  rw [hj]

theorem eventually_eq_of_limitGL_eq (hU : LarsenPinkRootElements.IsUltraproduct U π) {g h : ∀ j, GL ι (k j)} (e : limitGL π g = limitGL π h) :
    ∀ᶠ j in (U : Filter ℕ), g j = h j := by
  have e' : (limitGL π g).val = (limitGL π h).val := by rw [e]
  have h1 : ∀ a b, ∀ᶠ j in (U : Filter ℕ), (g j).val a b = (h j).val a b := fun a b =>
    (LarsenPinkRootElements.LarsenPinkInequality₂.pi_eq hU (fun j => (g j).val a b) (fun j => (h j).val a b)).1
      (show limitMatrix₃ π g a b = limitMatrix₃ π h a b from by
        have : limitMatrix₃ π g = limitMatrix₃ π h := e'
        rw [this])
  have h2 := eventually_all.2 fun a => eventually_all.2 (h1 a)
  filter_upwards [h2] with j hj
  exact Units.ext (Matrix.ext hj)

theorem mem_upGrp_iff_exists_limitGL (hU : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Set (GL ι (k j))) (h : GL ι K) :
    h ∈ upGrp U π S ↔ ∃ g : ∀ j, GL ι (k j), (∀ᶠ j in (U : Filter ℕ), g j ∈ S j) ∧ h = limitGL π g := by
  constructor
  · rintro ⟨a, ha, e⟩
    have : ∀ j, ∃ g : GL ι (k j), a j ∈ coordS (S j) →
        g ∈ S j ∧ (fun ij : ι × ι => g.val ij.1 ij.2) = a j := by
      intro j
      by_cases hj : a j ∈ coordS (S j)
      · obtain ⟨g, hg, e⟩ := hj
        exact ⟨g, fun _ => ⟨hg, e⟩⟩
      · exact ⟨1, fun x => absurd x hj⟩
    choose g hg using this
    refine ⟨g, ha.mono fun j x => (hg j x).1, Units.ext ?_⟩
    ext a' b'
    have e1 := congrFun e (a', b')
    show h.val a' b' = π fun j => (g j).val a' b'
    refine e1.trans ?_
    show (π fun j => a j (a', b')) = _
    rw [LarsenPinkRootElements.LarsenPinkInequality₂.pi_eq hU]
    filter_upwards [ha] with j hj
    exact (congrFun (hg j hj).2 (a', b')).symm
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun j ij => (g j).val ij.1 ij.2, hg.mono fun j x => ⟨g j, x, rfl⟩, rfl⟩

theorem mem_upGrp_subgroup_iff_exists_limitGL (hU : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Subgroup (GL ι (k j))) (h : GL ι K) :
    h ∈ upGrp U π (fun j => (S j : Set (GL ι (k j)))) ↔
      ∃ g : ∀ j, GL ι (k j), (∀ j, g j ∈ S j) ∧ h = limitGL π g := by
  classical
  rw [mem_upGrp_iff_exists_limitGL hU]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun j => if g j ∈ S j then g j else 1, fun j => ?_, limitGL_congr hU ?_⟩
    · by_cases hj : g j ∈ S j
      · simp [hj]
      · simp [hj, (S j).one_mem]
    · filter_upwards [hg] with j hj
      have hj' : g j ∈ S j := hj
      simp [hj']
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, Eventually.of_forall hg, rfl⟩
end Lim

section Reindex
variable {α β F : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Field F]

theorem semis_reindex (e : α ≃ β) {M : Matrix α α F} (hs : IsDiagonalisableMatrix M) :
    IsDiagonalisableMatrix (Matrix.reindexAlgEquiv F F e M) := by
  obtain ⟨X, d, rfl⟩ := hs
  let φ : Matrix α α F →* Matrix β β F := (Matrix.reindexAlgEquiv F F e : Matrix α α F ≃ₐ[F] Matrix β β F)
  refine ⟨Units.map φ X, d ∘ e.symm, ?_⟩
  have h1 : Matrix.reindexAlgEquiv F F e (Matrix.diagonal d) = Matrix.diagonal (d ∘ e.symm) := by
    simp [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  rw [map_mul, map_mul, h1]
  rfl
end Reindex

section Blk
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

def unipotentBlock (x : F) : Matrix (Fin 2) (Fin 2) F := !![1, x; 0, 1]

theorem tblk_mul_tblk (x y : F) : unipotentBlock x * unipotentBlock y = unipotentBlock (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentBlock, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem tblk_zero_eq_one : unipotentBlock (0 : F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentBlock]

def blockDiagUnipotentGL (g : GL ι F) (x : F) : GL (ι ⊕ Fin 2) F where
  val := Matrix.fromBlocks g.val 0 0 (unipotentBlock x)
  inv := Matrix.fromBlocks g⁻¹.val 0 0 (unipotentBlock (-x))
  val_inv := by simp [Matrix.fromBlocks_multiply, tblk_mul_tblk, tblk_zero_eq_one]
  inv_val := by simp [Matrix.fromBlocks_multiply, tblk_mul_tblk, tblk_zero_eq_one]

theorem blk_mul (g h : GL ι F) (x y : F) : blockDiagUnipotentGL g x * blockDiagUnipotentGL h y = blockDiagUnipotentGL (g * h) (x + y) :=
  Units.ext (by simp [blockDiagUnipotentGL, Matrix.fromBlocks_multiply, tblk_mul_tblk])

theorem blk_one : blockDiagUnipotentGL (1 : GL ι F) 0 = 1 :=
  Units.ext (by simp [blockDiagUnipotentGL, tblk_zero_eq_one])

theorem blk_lim {k : ℕ → Type} [∀ j, Field (k j)] {K : Type} [Field K] (π : (∀ j, k j) →+* K)
    (d : ∀ j, GL ι (k j)) (x : ∀ j, k j) :
    limitGL π (fun j => blockDiagUnipotentGL (d j) (x j)) = blockDiagUnipotentGL (limitGL π d) (π x) := by
  refine Units.ext ?_
  ext a b
  rcases a with a | a <;> rcases b with b | b
  · rfl
  · exact map_zero π
  · exact map_zero π
  · fin_cases a <;> fin_cases b
    · exact map_one π
    · rfl
    · exact map_zero π
    · exact map_one π

theorem unip_tblk (x : F) : Unip (unipotentBlock x) := by
  refine ⟨2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentBlock, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem blk_semis {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (h1b : JordanDecompositionUnipotents) (g : GL ι K) (x : K)
    (hs : IsDiagonalisableMatrix (blockDiagUnipotentGL g x).val) : x = 0 := by
  have h1 := semis_reindex (Equiv.sumComm ι (Fin 2)) hs
  have h2 : Matrix.reindexAlgEquiv K K (Equiv.sumComm ι (Fin 2)) (blockDiagUnipotentGL g x).val =
      Matrix.fromBlocks (unipotentBlock x) 0 0 g.val := by
    rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
    exact Matrix.fromBlocks_submatrix_sum_swap_sum_swap _ _ _ _
  rw [h2] at h1
  obtain ⟨e1, -, -, e4, -⟩ := h1b (Fin 2) ι K
  have h3 := e4 _ (Matrix.toBlocks_fromBlocks₂₁ _ _ _ _) h1
  rw [Matrix.toBlocks_fromBlocks₁₁] at h3
  have h4 := e1 _ h3 (unip_tblk x)
  have h5 := congrFun (congrFun h4 0) 1
  simpa [unipotentBlock] using h5
end Blk

end AutomorphyLifting.Q.MatrixLimitBlockForm
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q.MatrixLimitBlockForm

section Ghat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

def blockUnipotentHom (D : Subgroup (GL ι F)) (χ : GL ι F → F)
    (hχ : ∀ g ∈ D, ∀ h ∈ D, χ (g * h) = χ g + χ h) : D →* GL (ι ⊕ Fin 2) F where
  toFun g := blockDiagUnipotentGL g.1 (χ g.1)
  map_one' := by
    have h := hχ 1 D.one_mem 1 D.one_mem
    rw [mul_one] at h
    have h0 : χ 1 = 0 := by simpa using h
    simp only [OneMemClass.coe_one, h0]
    exact blk_one
  map_mul' g h := by
    simp only [Subgroup.coe_mul, blk_mul, hχ g.1 g.2 h.1 h.2]

def blockUnipotentSubgroup (D : Subgroup (GL ι F)) (χ : GL ι F → F)
    (hχ : ∀ g ∈ D, ∀ h ∈ D, χ (g * h) = χ g + χ h) : Subgroup (GL (ι ⊕ Fin 2) F) :=
  (blockUnipotentHom D χ hχ).range

theorem mem_ghat_iff {D : Subgroup (GL ι F)} {χ : GL ι F → F}
    {hχ : ∀ g ∈ D, ∀ h ∈ D, χ (g * h) = χ g + χ h} {h : GL (ι ⊕ Fin 2) F} :
    h ∈ blockUnipotentSubgroup D χ hχ ↔ ∃ d ∈ D, h = blockDiagUnipotentGL d (χ d) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.1, d.2, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨⟨d, hd⟩, rfl⟩

theorem finite_ghat (D : Subgroup (GL ι F)) [Finite D] (χ : GL ι F → F)
    (hχ : ∀ g ∈ D, ∀ h ∈ D, χ (g * h) = χ g + χ h) : Finite (blockUnipotentSubgroup D χ hχ) :=
  Finite.of_surjective (blockUnipotentHom D χ hχ).rangeRestrict (blockUnipotentHom D χ hχ).rangeRestrict_surjective
end Ghat

section Up
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type} [Field K]
variable {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}
variable {D : ∀ j, Subgroup (GL ι (k j))} {χ : ∀ j, GL ι (k j) → k j}
  {hχ : ∀ j, ∀ g ∈ D j, ∀ h ∈ D j, χ j (g * h) = χ j g + χ j h}

theorem mem_upGrp_ghat_iff (hU : LarsenPinkRootElements.IsUltraproduct U π) (h : GL (ι ⊕ Fin 2) K) :
    h ∈ upGrp U π (fun j => (blockUnipotentSubgroup (D j) (χ j) (hχ j) : Set (GL (ι ⊕ Fin 2) (k j)))) ↔
      ∃ d : ∀ j, GL ι (k j), (∀ j, d j ∈ D j) ∧ h = blockDiagUnipotentGL (limitGL π d) (π fun j => χ j (d j)) := by
  rw [mem_upGrp_subgroup_iff_exists_limitGL hU (fun j => blockUnipotentSubgroup (D j) (χ j) (hχ j))]
  constructor
  · rintro ⟨g, hg, rfl⟩
    choose d hd e using fun j => mem_ghat_iff.1 (hg j)
    refine ⟨d, hd, ?_⟩
    rw [← blk_lim]
    congr 1
    exact funext e
  · rintro ⟨d, hd, rfl⟩
    refine ⟨fun j => blockDiagUnipotentGL (d j) (χ j (d j)), fun j => mem_ghat_iff.2 ⟨d j, hd j, rfl⟩, ?_⟩
    rw [blk_lim]

theorem tri_up (hU : LarsenPinkRootElements.IsUltraproduct U π) :
    IsBlockTriangularInjective (upGrp U π (fun j => (blockUnipotentSubgroup (D j) (χ j) (hχ j) : Set (GL (ι ⊕ Fin 2) (k j))))) := by
  constructor
  · intro g hg
    obtain ⟨d, -, rfl⟩ := (mem_upGrp_ghat_iff hU g).1 hg
    exact Matrix.toBlocks_fromBlocks₂₁ _ _ _ _
  · intro g1 h1 g2 h2 e
    obtain ⟨d1, -, rfl⟩ := (mem_upGrp_ghat_iff hU g1).1 h1
    obtain ⟨d2, -, rfl⟩ := (mem_upGrp_ghat_iff hU g2).1 h2
    have e1 : limitGL π d1 = limitGL π d2 := by
      refine Units.ext ?_
      simpa [blockDiagUnipotentGL, Matrix.toBlocks_fromBlocks₁₁] using e
    have e2 := eventually_eq_of_limitGL_eq hU e1
    have e3 : (π fun j => χ j (d1 j)) = π fun j => χ j (d2 j) := by
      rw [LarsenPinkRootElements.LarsenPinkInequality₂.pi_eq hU]
      filter_upwards [e2] with j hj
      rw [hj]
    rw [e1, e3]

theorem pSet_upGrp_ghat (hU : LarsenPinkRootElements.IsUltraproduct U π) :
    pSet (upGrp U π (fun j => (blockUnipotentSubgroup (D j) (χ j) (hχ j) : Set (GL (ι ⊕ Fin 2) (k j))))) =
      upGrp U π (fun j => (D j : Set (GL ι (k j)))) := by
  ext h
  rw [mem_upGrp_subgroup_iff_exists_limitGL hU D]
  constructor
  · rintro ⟨g, hg, e⟩
    obtain ⟨d, hd, rfl⟩ := (mem_upGrp_ghat_iff hU g).1 hg
    refine ⟨d, hd, Units.ext ?_⟩
    rw [e]
    exact Matrix.toBlocks_fromBlocks₁₁ _ _ _ _
  · rintro ⟨d, hd, rfl⟩
    exact ⟨blockDiagUnipotentGL (limitGL π d) (π fun j => χ j (d j)), (mem_upGrp_ghat_iff hU _).2 ⟨d, hd, rfl⟩,
      (Matrix.toBlocks_fromBlocks₁₁ _ _ _ _).symm⟩
end Up

end AutomorphyLifting.Q.MatrixLimitBlockForm
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q.MatrixLimitBlockForm

theorem hyper_tendsto (l : ℕ → ℕ) (hl : ∀ j, j < l j) :
    Tendsto l (hyperfilter ℕ : Ultrafilter ℕ) atTop := by
  have h1 : Tendsto l atTop atTop :=
    tendsto_atTop_mono (fun j => (hl j).le) tendsto_id
  have h2 : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  exact h1.mono_left h2

theorem core_A (h1b : JordanDecompositionUnipotents) (hS : SemisimpleElementsDense) (hU0 : PropU0) (hU1 : PropU1) (hU2 : PropU2) (hB : BurnsideIrreducibleSpans)
    (n : ℕ) (l : ℕ → ℕ) [∀ j, Fact (l j).Prime] (hl : ∀ j, j < l j)
    (H D : ∀ j, Subgroup (GL (Fin n) (kl (l j)))) (hfin : ∀ j, Finite (H j)) (hirr : ∀ j, ActsIrreducibly₂ (H j))
    (hDH : ∀ j, D j ≤ H j) (hN : ∀ j, NormalisesSet (H j : Set (GL (Fin n) (kl (l j)))) (D j : Set _))
    (χ : ∀ j, GL (Fin n) (kl (l j)) → kl (l j))
    (hχ : ∀ j, ∀ g ∈ D j, ∀ h ∈ D j, χ j (g * h) = χ j g + χ j h)
    (b : ∀ j, GL (Fin n) (kl (l j))) (hb : ∀ j, b j ∈ D j) (hne : ∀ j, χ j (b j) ≠ 0) : False := by
  have hT := hyper_tendsto l hl
  obtain ⟨K, iK, π, hup, hac, hcz⟩ := hU0 l (hyperfilter ℕ) hT
  set U : Ultrafilter ℕ := hyperfilter ℕ with hUdef
  let Gh : ∀ j, Subgroup (GL (Fin n ⊕ Fin 2) (kl (l j))) := fun j => blockUnipotentSubgroup (D j) (χ j) (hχ j)
  have hDfin : ∀ j, Finite (D j) := fun j =>
    haveI := hfin j
    Finite.of_injective (Subgroup.inclusion (hDH j)) (Subgroup.inclusion_injective _)
  have hFiniteAdelicSubgroup : ∀ j, Finite (Gh j) := fun j =>
    haveI := hDfin j
    finite_ghat (D j) (χ j) (hχ j)
  obtain ⟨Gs, hGs⟩ := (hU1 (Fin n ⊕ Fin 2) (fun j => kl (l j)) K U π hup).2.1 Gh
  have hJ := (hU2 (Fin n ⊕ Fin 2) l K U π Gh hup hFiniteAdelicSubgroup hT).1
  have hTri : IsBlockTriangularInjective (Gs : Set (GL (Fin n ⊕ Fin 2) K)) := by
    rw [hGs]
    exact tri_up hup
  have hJ' : JordanC (Gs : Set (GL (Fin n ⊕ Fin 2) K)) := by
    rw [hGs]
    exact hJ
  have hNr : NormalisesSet (upGrp U π fun j => (H j : Set (GL (Fin n) (kl (l j)))))
      (pSet (Gs : Set (GL (Fin n ⊕ Fin 2) K))) := by
    rw [hGs, pSet_upGrp_ghat hup]
    exact (hU1 (Fin n) (fun j => kl (l j)) K U π hup).2.2.1 _ _ hN
  have hSp : SpanAll (upGrp U π fun j => (H j : Set (GL (Fin n) (kl (l j))))) :=
    (hU1 (Fin n) (fun j => kl (l j)) K U π hup).2.2.2.1 _ fun j => hB n (l j) (H j) (hirr j)
  have hcl := hS (Fin n) (Fin 2) K Gs _ hTri hJ' hNr hSp
  have hmem : blockDiagUnipotentGL (limitGL π b) (π fun j => χ j (b j)) ∈ (Gs : Set (GL (Fin n ⊕ Fin 2) K)) := by
    rw [hGs]
    exact (mem_upGrp_ghat_iff hup _).2 ⟨b, hb, rfl⟩
  have hP := hcl hmem (X (Sum.inr 0, Sum.inr 1)) (by
    rintro s ⟨hs, hss⟩
    have hs' : s ∈ upGrp U π (fun j => (Gh j : Set (GL (Fin n ⊕ Fin 2) (kl (l j))))) := by
      rw [← hGs]
      exact hs
    obtain ⟨d, -, rfl⟩ := (mem_upGrp_ghat_iff hup s).1 hs'
    have h0 := blk_semis h1b _ _ hss
    simp [evalAt, blockDiagUnipotentGL, unipotentBlock, h0])
  have h1 : (π fun j => χ j (b j)) = 0 := by
    simpa [evalAt, blockDiagUnipotentGL, unipotentBlock] using hP
  obtain ⟨j, hj⟩ := ((hup.2 _).1 h1).exists
  exact hne j hj

end AutomorphyLifting.Q.MatrixLimitBlockForm

namespace AutomorphyLifting.Q

theorem propA_of (h1b : JordanDecompositionUnipotents) (hS : SemisimpleElementsDense) (hU0 : PropU0) (hU1 : PropU1) (hU2 : PropU2)
    (hB : BurnsideIrreducibleSpans) : NormalSubgroupAdditiveCharactersVanish := by
  intro n _
  by_contra hc
  push Not at hc
  choose l hp H D hl hfin hirr hDH hN χ hχ b hb hne using hc
  have := hp
  exact MatrixLimitBlockForm.core_A h1b hS hU0 hU1 hU2 hB n l hl H D hfin hirr hDH hN χ hχ b hb hne

end AutomorphyLifting.Q
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q.MatrixLimitBlockForm

section Emb
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

def equivSumEmpty : ι ≃ ι ⊕ Empty := (Equiv.sumEmpty ι Empty).symm

def reindexSumEmpty : Matrix ι ι F ≃ₐ[F] Matrix (ι ⊕ Empty) (ι ⊕ Empty) F := Matrix.reindexAlgEquiv F F equivSumEmpty

def embE : GL ι F →* GL (ι ⊕ Empty) F :=
  Units.map (reindexSumEmpty : Matrix ι ι F ≃ₐ[F] Matrix (ι ⊕ Empty) (ι ⊕ Empty) F)

theorem embE_val_eq_reindexSumEmpty (g : GL ι F) : (embE g).val = reindexSumEmpty g.val := rfl

theorem reindexSumEmpty_apply (x : Matrix ι ι F) (a b : ι) : reindexSumEmpty x (Sum.inl a) (Sum.inl b) = x a b := by
  simp [reindexSumEmpty, equivSumEmpty, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]

theorem reindexSumEmpty_upper_left_block (x : Matrix ι ι F) : (reindexSumEmpty x).toBlocks₁₁ = x := by
  ext a b
  exact reindexSumEmpty_apply x a b

theorem reindexSumEmpty_lower_left_block (x : Matrix ι ι F) : (reindexSumEmpty x).toBlocks₂₁ = 0 := by
  ext i
  exact i.elim

theorem block_triangular_map_sum_empty (G : Subgroup (GL ι F)) :
    IsBlockTriangularInjective ((G.map embE : Subgroup (GL (ι ⊕ Empty) F)) : Set (GL (ι ⊕ Empty) F)) := by
  constructor
  · rintro _ ⟨g, -, rfl⟩
    exact reindexSumEmpty_lower_left_block g.val
  · rintro _ ⟨g, -, rfl⟩ _ ⟨h, -, rfl⟩ e
    have e' : (embE g).val.toBlocks₁₁ = (embE h).val.toBlocks₁₁ := e
    rw [embE_val_eq_reindexSumEmpty, embE_val_eq_reindexSumEmpty, reindexSumEmpty_upper_left_block, reindexSumEmpty_upper_left_block] at e'
    rw [Units.ext e']

theorem pSet_map_embE (G : Subgroup (GL ι F)) :
    pSet ((G.map embE : Subgroup (GL (ι ⊕ Empty) F)) : Set (GL (ι ⊕ Empty) F)) = G := by
  ext h
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, e⟩
    rw [embE_val_eq_reindexSumEmpty, reindexSumEmpty_upper_left_block] at e
    rwa [Units.ext e]
  · intro hh
    exact ⟨embE h, ⟨h, hh, rfl⟩, by rw [embE_val_eq_reindexSumEmpty, reindexSumEmpty_upper_left_block]⟩

theorem jordan_closed_map_sum_empty (G : Subgroup (GL ι F)) (hJ : JordanC (G : Set (GL ι F))) :
    JordanC ((G.map embE : Subgroup (GL (ι ⊕ Empty) F)) : Set (GL (ι ⊕ Empty) F)) := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨s, hs, u, hu, e1, e2, e3, e4⟩ := hJ g hg
  refine ⟨embE s, ⟨s, hs, rfl⟩, embE u, ⟨u, hu, rfl⟩, by rw [e1, map_mul], ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, e2]
  · exact semis_reindex equivSumEmpty e3
  · have h1 : (embE u).val - 1 = reindexSumEmpty (u.val - 1) := by
      rw [embE_val_eq_reindexSumEmpty, map_sub, map_one]
    rw [Unip, h1]
    exact IsNilpotent.map e4 reindexSumEmpty

def linearFormPoly₂ {K : Type} [Field K] (W : ι → ι → K) : MvPolynomial ((ι ⊕ Empty) × (ι ⊕ Empty)) K :=
  ∑ a, ∑ b, C (W a b) * X (Sum.inl a, Sum.inl b)

theorem evalAt_linearFormPoly {K : Type} [Field K] (W : ι → ι → K) (x : Matrix ι ι K) :
    evalAt (reindexSumEmpty x) (linearFormPoly₂ W) = ∑ a, ∑ b, W a b * x a b := by
  simp [evalAt, linearFormPoly₂, reindexSumEmpty_apply]

theorem form_sum {F : Type} [Field F] (f : Matrix ι ι F →ₗ[F] F) (x : Matrix ι ι F) :
    f x = ∑ a, ∑ b, f (Matrix.single a b 1) * x a b := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : Matrix.single a b (x a b) = x a b • Matrix.single a b (1 : F) := by
    simp [Matrix.smul_single]
  rw [h, map_smul, smul_eq_mul, mul_comm]

theorem form_zero {K : Type} [Field K] (W : ι → ι → K) (G : Set (GL ι K)) (hs : SpanAll G)
    (h : ∀ g ∈ G, ∑ a, ∑ b, W a b * g.val a b = 0) (a b : ι) : W a b = 0 := by
  let Φ : Matrix ι ι K →ₗ[K] K := ∑ a, ∑ b, W a b • Matrix.entryLinearMap K K a b
  have hΦ : ∀ x, Φ x = ∑ a, ∑ b, W a b * x a b := fun x => by
    simp [Φ, LinearMap.sum_apply]
  have hle : Submodule.span K ((fun g : GL ι K => g.val) '' G) ≤ LinearMap.ker Φ := by
    rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact (hΦ _).trans (h g hg)
  have h1 : Φ (Matrix.single a b 1) = 0 := hle (by rw [hs]; trivial)
  rw [hΦ] at h1
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b] at h1
  · simpa using h1
  · intro b' _ hb
    simp [Matrix.single_apply, hb.symm]
  · simp
  · intro a' _ ha
    simp [Matrix.single_apply, ha.symm]
  · simp
end Emb

end AutomorphyLifting.Q.MatrixLimitBlockForm
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q.MatrixLimitBlockForm

theorem false_of_forms_vanishing_on_order_prime_to_char (h1b : JordanDecompositionUnipotents) (hS : SemisimpleElementsDense) (hU0 : PropU0) (hU1 : PropU1) (hU2 : PropU2) (hB : BurnsideIrreducibleSpans)
    (n : ℕ) (l : ℕ → ℕ) [∀ j, Fact (l j).Prime] (hl : ∀ j, j < l j)
    (H : ∀ j, Subgroup (GL (Fin n) (kl (l j)))) (hfin : ∀ j, Finite (H j)) (hirr : ∀ j, ActsIrreducibly₂ (H j))
    (f : ∀ j, Matrix (Fin n) (Fin n) (kl (l j)) →ₗ[kl (l j)] kl (l j)) (hf0 : ∀ j, f j ≠ 0)
    (hf : ∀ j, ∀ g ∈ H j, ¬ l j ∣ orderOf g → f j g.val = 0) : False := by
  have hT := hyper_tendsto l hl
  obtain ⟨K, iK, π, hup, hac, hcz⟩ := hU0 l (hyperfilter ℕ) hT
  set U : Ultrafilter ℕ := hyperfilter ℕ with hUdef
  obtain ⟨Gs, hGs⟩ := (hU1 (Fin n) (fun j => kl (l j)) K U π hup).2.1 H
  obtain ⟨hJ, hlim⟩ := hU2 (Fin n) l K U π H hup hfin hT
  have hJ' : JordanC (Gs : Set (GL (Fin n) K)) := by
    rw [hGs]
    exact hJ
  have hSp : SpanAll (upGrp U π fun j => (H j : Set (GL (Fin n) (kl (l j))))) :=
    (hU1 (Fin n) (fun j => kl (l j)) K U π hup).2.2.2.1 _ fun j => hB n (l j) (H j) (hirr j)
  have hNr : NormalisesSet (upGrp U π fun j => (H j : Set (GL (Fin n) (kl (l j)))))
      (pSet ((Gs.map embE : Subgroup (GL (Fin n ⊕ Empty) K)) : Set (GL (Fin n ⊕ Empty) K))) := by
    rw [pSet_map_embE, ← hGs]
    intro g hg h hh
    exact Gs.mul_mem (Gs.mul_mem hg hh) (Gs.inv_mem hg)
  have hcl := hS (Fin n) Empty K (Gs.map embE) _ (block_triangular_map_sum_empty Gs) (jordan_closed_map_sum_empty Gs hJ') hNr hSp
  let w : ∀ j, Fin n → Fin n → kl (l j) := fun j a b => f j (Matrix.single a b 1)
  let W : Fin n → Fin n → K := fun a b => π fun j => w j a b
  have hlimW : ∀ h : ∀ j, GL (Fin n) (kl (l j)),
      ∑ a, ∑ b, W a b * (limitGL π h).val a b = π fun j => f j (h j).val := by
    intro h
    have h1 : (fun j => f j (h j).val) =
        ∑ a, ∑ b, (fun j => w j a b) * (fun j => (h j).val a b) := by
      ext j
      rw [form_sum (f j) (h j).val]
      simp [Finset.sum_apply, w]
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]
    rfl
  have hvan : ∀ g ∈ (upGrp U π fun j => (H j : Set (GL (Fin n) (kl (l j))))),
      ∑ a, ∑ b, W a b * g.val a b = 0 := by
    intro g hg
    have hg' : g ∈ Gs := by
      have : g ∈ (Gs : Set (GL (Fin n) K)) := by rw [hGs]; exact hg
      exact this
    have h1 := hcl (show embE g ∈ ((Gs.map embE : Subgroup _) : Set _) from ⟨g, hg', rfl⟩) (linearFormPoly₂ W) (by
      rintro _ ⟨⟨s, hs, rfl⟩, hss⟩
      have hs' : IsDiagonalisableMatrix s.val := by
        have h2 := ((h1b (Fin n) Empty K).2.2.2.1) _ (reindexSumEmpty_lower_left_block s.val) hss
        rwa [reindexSumEmpty_upper_left_block] at h2
      have hs2 : s ∈ (upGrp U π fun j => (H j : Set (GL (Fin n) (kl (l j))))) := by
        rw [← hGs]
        exact hs
      obtain ⟨h, hh, rfl⟩ := (mem_upGrp_subgroup_iff_exists_limitGL hup H s).1 hs2
      have h3 := hlim h hh hs'
      rw [embE_val_eq_reindexSumEmpty, evalAt_linearFormPoly, hlimW]
      rw [hup.2]
      filter_upwards [h3] with j hj
      exact hf j _ (hh j) hj)
    rwa [embE_val_eq_reindexSumEmpty, evalAt_linearFormPoly] at h1
  have hW := form_zero W _ hSp hvan
  have h2 : ∀ᶠ j in (U : Filter ℕ), ∀ a b, w j a b = 0 :=
    eventually_all.2 fun a => eventually_all.2 fun b => (hup.2 _).1 (hW a b)
  obtain ⟨j, hj⟩ := h2.exists
  refine hf0 j (LinearMap.ext fun x => ?_)
  rw [form_sum (f j) x]
  simp only [LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [show f j (Matrix.single a b 1) = 0 from hj a b, zero_mul]

end AutomorphyLifting.Q.MatrixLimitBlockForm

namespace AutomorphyLifting.Q

theorem propSp_of (h1b : JordanDecompositionUnipotents) (hS : SemisimpleElementsDense) (hU0 : PropU0) (hU1 : PropU1) (hU2 : PropU2)
    (hB : BurnsideIrreducibleSpans) : PrimeToEllElementsSpan := by
  intro n _
  by_contra hc
  push Not at hc
  have hc' : ∀ C : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (H : Subgroup (GL (Fin n) (kl l)))
      (f : Matrix (Fin n) (Fin n) (kl l) →ₗ[kl l] kl l), C < l ∧ Finite H ∧ ActsIrreducibly₂ H ∧ f ≠ 0 ∧
        ∀ g ∈ H, ¬ l ∣ orderOf g → f g.val = 0 := by
    intro C
    obtain ⟨l, hp, H, h1, h2, h3, h4⟩ := hc C
    obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h4)
    exact ⟨l, hp, H, f, h1, h2, h3, hf, fun g hg ho => hk (Submodule.subset_span ⟨g, hg, rfl, ho⟩)⟩
  choose l hp H f hl hfin hirr hf0 hf using hc'
  have := hp
  exact MatrixLimitBlockForm.false_of_forms_vanishing_on_order_prime_to_char h1b hS hU0 hU1 hU2 hB n l hl H hfin hirr f hf0 hf

end AutomorphyLifting.Q

end
end
