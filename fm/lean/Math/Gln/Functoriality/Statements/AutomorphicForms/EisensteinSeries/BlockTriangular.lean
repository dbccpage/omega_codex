import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
section
open Matrix Topology
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.Hex
open AutomorphicRepresentation (HasLeviBlocks)
section blk
variable {A : Type} [CommRing A] {r : ℕ} {m : Fin r → ℕ}
def blockIndex (m : Fin r → ℕ) (a : Fin (∑ i, m i)) : Fin r := (finSigmaFinEquiv.symm a).1
def diagonalBlock₂ (i : Fin r) (M : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A) : Matrix (Fin (m i)) (Fin (m i)) A :=
  fun a b => M (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩)
theorem blockIndex_sig (i : Fin r) (a : Fin (m i)) : blockIndex m (finSigmaFinEquiv ⟨i, a⟩) = i := by
  simp [blockIndex]
theorem diagonalBlock_mul (M M' : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A) (h : M.BlockTriangular (blockIndex m))
    (h' : M'.BlockTriangular (blockIndex m)) (i : Fin r) : diagonalBlock₂ i (M * M') = diagonalBlock₂ i M * diagonalBlock₂ i M' := by
  ext a c
  simp only [diagonalBlock₂, Matrix.mul_apply]
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Finset.sum_eq_single i]
  · intro j _ hj
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases lt_or_gt_of_ne hj with hl | hl
    · rw [h (by rw [blockIndex_sig, blockIndex_sig]; exact hl), zero_mul]
    · rw [h' (by rw [blockIndex_sig, blockIndex_sig]; exact hl), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi
theorem diagonalBlock_one (i : Fin r) : diagonalBlock₂ i (1 : Matrix (Fin (∑ i, m i)) (Fin (∑ i, m i)) A) = 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp [diagonalBlock₂]
  · have : finSigmaFinEquiv (⟨i, a⟩ : Σ i, Fin (m i)) ≠ finSigmaFinEquiv ⟨i, b⟩ := fun e => hab (by
      simpa using finSigmaFinEquiv.injective e)
    simp [diagonalBlock₂, this, hab]
def BlockTriangularUnits (m : Fin r → ℕ) (A : Type) [CommRing A] : Set (GL (Fin (∑ i, m i)) A) :=
  {p | p.val.BlockTriangular (blockIndex m) ∧ (p⁻¹).val.BlockTriangular (blockIndex m)}
theorem exists_levi (p : GL (Fin (∑ i, m i)) A) (hp : p ∈ BlockTriangularUnits m A) : ∃ y, HasLeviBlocks p y := by
  have e1 : ∀ i, diagonalBlock₂ i p.val * diagonalBlock₂ i (p⁻¹).val = 1 := fun i => by
    rw [← diagonalBlock_mul _ _ hp.1 hp.2]; simp [diagonalBlock_one]
  have e2 : ∀ i, diagonalBlock₂ i (p⁻¹).val * diagonalBlock₂ i p.val = 1 := fun i => by
    rw [← diagonalBlock_mul _ _ hp.2 hp.1]; simp [diagonalBlock_one]
  exact ⟨fun i => ⟨diagonalBlock₂ i p.val, diagonalBlock₂ i (p⁻¹).val, e1 i, e2 i⟩, hp.1, fun i a b => rfl⟩
theorem mem_blockTriangularUnits (p : GL (Fin (∑ i, m i)) A) (y) (h : HasLeviBlocks p y) (h' : HasLeviBlocks p⁻¹ (y⁻¹)) : p ∈ BlockTriangularUnits m A := ⟨h.1, h'.1⟩
variable [TopologicalSpace A] [IsTopologicalRing A]
theorem closed_blockTriangularUnits [T1Space A] : IsClosed (BlockTriangularUnits m A) := by
  simp only [BlockTriangularUnits, Matrix.BlockTriangular, Set.ofPred_and, Set.ofPred_forall]
  exact IsClosed.inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const)
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((Units.continuous_val.comp continuous_inv).matrix_elem i j) continuous_const)
theorem cont_block {X : Type} [TopologicalSpace X] (p : X → GL (Fin (∑ i, m i)) A) (hp : Continuous p)
    (y : X → ∀ i, GL (Fin (m i)) A) (h : ∀ x, HasLeviBlocks (p x) (y x)) (h' : ∀ x, HasLeviBlocks (p x)⁻¹ (y x)⁻¹) (i : Fin r) :
    Continuous fun x => y x i := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun a b => ?_, continuous_matrix fun a b => ?_⟩
  · have : (fun x => ((Units.val ∘ fun x => y x i) x) a b) =
        fun x => (p x).val (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩) :=
      funext fun x => ((h x).2 i a b).symm
    rw [this]
    exact (Units.continuous_val.comp hp).matrix_elem _ _
  · have : (fun x => ((y x i)⁻¹).val a b) =
        fun x => ((p x)⁻¹).val (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩) :=
      funext fun x => ((h' x).2 i a b).symm
    rw [this]
    exact (Units.continuous_val.comp (continuous_inv.comp hp)).matrix_elem _ _
end blk
end IsobaricSumTheory.Hex
end
end
section
open NumberField IsDedekindDomain Matrix Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.Hex
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks)
open AutomorphicRepComparison (HasAdelicLeviComponent)
open RankinSelbergTheory (G)
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
def BlockTriangularAdelic (K : Type) [Field K] [NumberField K] (m : Fin r → ℕ) : Set (G K (∑ i, m i)) :=
  {p | (∀ w, p.1.1 w ∈ BlockTriangularUnits m ℝ) ∧ (∀ w, p.1.2 w ∈ BlockTriangularUnits m ℂ) ∧ p.2 ∈ BlockTriangularUnits m (FiniteAdeles₄ K)}
theorem closed_blockTriangularAdelic : IsClosed (BlockTriangularAdelic K m) := by
  simp only [BlockTriangularAdelic, Set.ofPred_and, Set.ofPred_forall]
  exact IsClosed.inter
    (isClosed_iInter fun w => closed_blockTriangularUnits.preimage ((continuous_apply w).comp (continuous_fst.comp continuous_fst)))
    (IsClosed.inter
      (isClosed_iInter fun w => closed_blockTriangularUnits.preimage ((continuous_apply w).comp (continuous_snd.comp continuous_fst)))
      (closed_blockTriangularUnits.preimage continuous_snd))
theorem exists_leviComponent_of_blockTriangular (p : G K (∑ i, m i)) (hp : p ∈ BlockTriangularAdelic K m) : ∃ y, HasAdelicLeviComponent p y := by
  choose y1 h1 using fun w => exists_levi _ (hp.1 w)
  choose y2 h2 using fun w => exists_levi _ (hp.2.1 w)
  obtain ⟨y3, h3⟩ := exists_levi _ hp.2.2
  exact ⟨fun i => ((fun w => y1 w i, fun w => y2 w i), y3 i), h1, h2, h3⟩
theorem mem_blockTriangularAdelic (hB : IsobaricSumTheory.Bas) (hL : IsobaricSumTheory.Lev) (hm : ∀ i, 0 < m i) (p : G K (∑ i, m i)) (y) (h : HasAdelicLeviComponent p y) : p ∈ BlockTriangularAdelic K m := by
  have h' := ((hL hB K r m hm).2.2.2.2.2.1 p y h).1
  exact ⟨fun w => ⟨h.1 w |>.1, (h'.1 w).1⟩, fun w => ⟨h.2.1 w |>.1, (h'.2.1 w).1⟩, h.2.2.1, h'.2.2.1⟩
theorem closed_mul {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {P C : Set H}
    (hP : IsClosed P) (hC : IsCompact C) : IsClosedMap fun x : P × C => x.1.1 * x.2.1 := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  let e : H × C ≃ₜ H × C :=
    { toFun := fun x => (x.1 * x.2.1, x.2)
      invFun := fun x => (x.1 * x.2.1⁻¹, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 : IsClosedMap (Prod.map Subtype.val id : P × C → H × C) :=
    (hP.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id).isClosedMap
  exact (isClosedMap_fst_of_compactSpace.comp e.isClosedMap).comp h1
def yOf (p : BlockTriangularAdelic K m) : ∀ i, G K (m i) := (exists_leviComponent_of_blockTriangular p.1 p.2).choose
theorem yOf_spec (p : BlockTriangularAdelic K m) : HasAdelicLeviComponent p.1 (yOf p) := (exists_leviComponent_of_blockTriangular p.1 p.2).choose_spec
theorem yOf_cont (hB : IsobaricSumTheory.Bas) (hL : IsobaricSumTheory.Lev) (hm : ∀ i, 0 < m i) (i : Fin r) :
    Continuous fun p : BlockTriangularAdelic K m => yOf p i := by
  have hs := fun p : BlockTriangularAdelic K m => yOf_spec p
  have hi := fun p : BlockTriangularAdelic K m => ((hL hB K r m hm).2.2.2.2.2.1 p.1 _ (hs p)).1
  have c0 : Continuous fun p : BlockTriangularAdelic K m => p.1 := continuous_subtype_val
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)) ?_
  · exact cont_block (fun p : BlockTriangularAdelic K m => p.1.1.1 w)
      ((continuous_apply w).comp (continuous_fst.comp (continuous_fst.comp c0)))
      (fun p i => (yOf p i).1.1 w) (fun p => (hs p).1 w) (fun p => (hi p).1 w) i
  · exact cont_block (fun p : BlockTriangularAdelic K m => p.1.1.2 w)
      ((continuous_apply w).comp (continuous_snd.comp (continuous_fst.comp c0)))
      (fun p i => (yOf p i).1.2 w) (fun p => (hs p).2.1 w) (fun p => (hi p).2.1 w) i
  · exact cont_block (fun p : BlockTriangularAdelic K m => p.1.2) (continuous_snd.comp c0)
      (fun p i => (yOf p i).2) (fun p => (hs p).2.2) (fun p => (hi p).2.2) i
theorem logAbsDet_levi_eq_of_mul_eq (hB : IsobaricSumTheory.Bas) (hL : IsobaricSumTheory.Lev) (hm : ∀ i, 0 < m i) (p p' : G K (∑ i, m i)) (y y' : ∀ i, G K (m i))
    (k k' : G K (∑ i, m i)) (hk : k ∈ StandardMaximalCompactAdelic K _) (hk' : k' ∈ StandardMaximalCompactAdelic K _) (h : HasAdelicLeviComponent p y) (h' : HasAdelicLeviComponent p' y')
    (e : p * k = p' * k') (i : Fin r) : IsobaricSumTheory.LogAbsDet (y i) = IsobaricSumTheory.LogAbsDet (y' i) := by
  obtain ⟨-, -, -, -, l5, l6, -⟩ := hL hB K r m hm
  obtain ⟨-, b2, -, b4, -⟩ := hB K (m i)
  have hq : HasAdelicLeviComponent (p'⁻¹ * p) (y'⁻¹ * y) := l5 _ _ _ _ (l6 _ _ h').1 h
  have hmem : p'⁻¹ * p ∈ StandardMaximalCompactAdelic K (∑ i, m i) := by
    have : p'⁻¹ * p = k' * k⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
    rw [this]
    exact mul_mem hk' (inv_mem hk)
  have h0 : IsobaricSumTheory.LogAbsDet ((y'⁻¹ * y) i) = 0 := b4 _ ((l6 _ _ hq).2.2.1 hmem i)
  have : y i = y' i * (y'⁻¹ * y) i := by simp
  rw [this, b2, h0, add_zero]
end IsobaricSumTheory.Hex
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (HasAdelicLeviComponent)
open RankinSelbergTheory (G)
open IsobaricSumTheory.Hex
theorem blockTriangular_main_statement : IsobaricSumTheory.Hex := by
  intro hB hL K _ _ r m hm
  obtain ⟨-, -, -, -, -, -, -, -, l9, -⟩ := hL hB K r m hm
  choose p y k hk hl e using l9
  have hKc : IsCompact (StandardMaximalCompactAdelic K (∑ i, m i) : Set (G K (∑ i, m i))) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, bc, -⟩ := hB K (∑ i, m i)
    exact bc
  refine ⟨fun g i => LogAbsDet (y g i), ?_, ?_⟩
  · let μ : BlockTriangularAdelic K m × (StandardMaximalCompactAdelic K (∑ i, m i) : Set (G K (∑ i, m i))) → G K (∑ i, m i) := fun x => x.1.1 * x.2.1
    have hμc : Continuous μ := by fun_prop
    have hμs : Function.Surjective μ := fun g =>
      ⟨(⟨p g, mem_blockTriangularAdelic hB hL hm _ _ (hl g)⟩, ⟨k g, hk g⟩), (e g).symm⟩
    have hq := (closed_mul closed_blockTriangularAdelic hKc).isQuotientMap hμc hμs
    refine hq.continuous_iff.2 (continuous_pi fun i => ?_)
    have : (fun x => LogAbsDet (y (μ x) i)) = fun x : BlockTriangularAdelic K m × (StandardMaximalCompactAdelic K (∑ i, m i) : Set (G K (∑ i, m i))) => LogAbsDet (yOf x.1 i) :=
      funext fun x => logAbsDet_levi_eq_of_mul_eq hB hL hm _ _ _ _ _ _ (hk _) x.2.2 (hl _) (yOf_spec x.1) (e _).symm i
    have hc : Continuous fun x : BlockTriangularAdelic K m × (StandardMaximalCompactAdelic K (∑ i, m i) : Set (G K (∑ i, m i))) => LogAbsDet (yOf x.1 i) :=
      (hB K (m i)).1.comp ((yOf_cont hB hL hm i).comp continuous_fst)
    exact this ▸ hc
  · intro q z c hc hz
    funext i
    exact logAbsDet_levi_eq_of_mul_eq hB hL hm _ _ _ _ _ _ (hk _) hc (hl _) hz (e _).symm i
end IsobaricSumTheory
end
end
