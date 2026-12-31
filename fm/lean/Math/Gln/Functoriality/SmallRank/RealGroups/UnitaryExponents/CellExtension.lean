import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.UnitaryQuotient
section
open Matrix MeasureTheory Finset Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {j l : ℕ}

theorem blockTriangular_one_add_radicalMatrix {n : ℕ} {a : Fin n → ℤ × ℂ} (an : Antitone fun i => (a i).2.re) (Y : OppositeRadicalPosition a → ℂ) :
    (1 + nMQ a Y).BlockTriangular OrderDual.toDual := by
  intro r s h
  have h' : r < s := h
  simp only [Matrix.add_apply, Matrix.one_apply, nMQ]
  rw [if_neg h'.ne, dif_neg (not_lt.2 (an h'.le)), add_zero]

theorem det_one_add_radicalMatrix_of_antitone_re {n : ℕ} {a : Fin n → ℤ × ℂ} (an : Antitone fun i => (a i).2.re) (Y : OppositeRadicalPosition a → ℂ) :
    (1 + nMQ a Y).det = 1 := by
  rw [det_of_isLowerTriangular _ (blockTriangular_one_add_radicalMatrix an Y)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [nMQ]

theorem radicalElement_val_of_antitone_re {n : ℕ} {a : Fin n → ℤ × ℂ} (an : Antitone fun i => (a i).2.re) (Y : OppositeRadicalPosition a → ℂ) :
    (lowerUnipotentOfRadical a Y).val = 1 + nMQ a Y := by
  rw [lowerUnipotentOfRadical, dif_pos (by rw [det_one_add_radicalMatrix_of_antitone_re an]; exact one_ne_zero)]; rfl

def Last (a : Fin (j + l) → ℤ × ℂ) : Prop := ∀ r s : Fin (j + l), j ≤ r.val → j ≤ s.val → (a r).2.re = (a s).2.re

theorem bB_nQ {a : Fin (j + l) → ℤ × ℂ} (an : Antitone fun i => (a i).2.re) (Y : OppositeRadicalPosition a → ℂ) : bB (lowerUnipotentOfRadical a Y).val = 0 := by
  ext r s
  simp only [bB, BlockReindexed, toBlocks₁₂, reindex_apply, submatrix_apply, of_apply, Equiv.symm_symm, radicalElement_val_of_antitone_re an,
    Matrix.add_apply, Matrix.one_apply, nMQ, Matrix.zero_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have h1 : (Fin.castAdd l r : Fin (j + l)) ≠ Fin.natAdd j s := by simp [Fin.ext_iff]; omega
  have h2 : (Fin.castAdd l r : Fin (j + l)) ≤ Fin.natAdd j s := by simp [Fin.le_def]; omega
  rw [if_neg h1, dif_neg (not_lt.2 (an h2)), add_zero]

theorem bD_nQ {a : Fin (j + l) → ℤ × ℂ} (an : Antitone fun i => (a i).2.re) (la : Last a) (Y : OppositeRadicalPosition a → ℂ) :
    bD (lowerUnipotentOfRadical a Y).val = 1 := by
  ext r s
  simp only [bD, BlockReindexed, toBlocks₂₂, reindex_apply, submatrix_apply, of_apply, Equiv.symm_symm, radicalElement_val_of_antitone_re an,
    Matrix.add_apply, Matrix.one_apply, nMQ, finSumFinEquiv_apply_right]
  rw [dif_neg (by rw [la (Fin.natAdd j r) (Fin.natAdd j s) (by simp) (by simp)]; exact lt_irrefl _), add_zero]
  by_cases h : r = s
  · simp [h]
  · simp [h, Fin.ext_iff]; exact fun e => h (Fin.ext e)

theorem split_int {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p] (F : (ι → ℂ) → ℂ) :
    ∫ Y, F Y = ∫ q : ({i // p i} → ℂ) × ({i // ¬ p i} → ℂ),
      F ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℂ) p).symm q) ∂(volume.prod volume) :=
  ((measurePreserving_piEquivPiSubtypeProd (fun _ : ι => (volume : Measure ℂ)) p).symm _).integral_comp' F |>.symm

theorem reidx {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (F : (ι → ℂ) → ℂ) :
    ∫ y : κ → ℂ, F (y ∘ e) = ∫ x, F x := by
  have h := measurePreserving_piCongrLeft (fun _ : κ => (volume : Measure ℂ)) e
  have := h.integral_comp' (fun y : κ → ℂ => F (y ∘ e))
  refine this.symm.trans ?_
  show ∫ x : ι → ℂ, F ((MeasurableEquiv.piCongrLeft (fun _ => ℂ) e x) ∘ e) = ∫ x : ι → ℂ, F x
  congr 1; funext x
  congr 1; funext i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]

section idx
variable (a : Fin (j + l) → ℤ × ℂ)
abbrev pA (p : OppositeRadicalPosition a) : Prop := p.1.1.val < j

def eC (an : Antitone fun i => (a i).2.re) (la : Last a) (b : Brk (fun i => (a i).2.re) j) :
    LowerLeftBlockIndex (j + l) j ≃ {p : OppositeRadicalPosition a // ¬ pA a p} where
  toFun x := ⟨⟨x.1, b.2 _ _ x.2.1 x.2.2⟩, by simp [pA]; exact x.2.2⟩
  invFun p := ⟨p.1.1, by
    refine ⟨?_, not_lt.1 p.2⟩
    by_contra h
    exact lt_irrefl _ ((la _ _ (not_lt.1 p.2) (not_lt.1 h)) ▸ p.1.2)⟩
  left_inv x := rfl
  right_inv p := rfl

def eA {a'' : Fin (j + l) → ℤ × ℂ} (an : Antitone fun i => (a i).2.re) (an'' : Antitone fun i => (a'' i).2.re)
    (ag : ∀ i : Fin (j + l), i.val < j → a'' i = a i) :
    {p : OppositeRadicalPosition a // pA a p} ≃ {p : OppositeRadicalPosition a'' // pA a'' p} where
  toFun p := ⟨⟨p.1.1, by
    have h1 : p.1.1.2 < p.1.1.1 := lt_of_not_ge fun h => absurd (an h) (not_le.2 p.1.2)
    rw [ag _ p.2, ag _ (by have := Fin.lt_def.1 h1; have := p.2; simp [pA] at *; omega)]; exact p.1.2⟩, p.2⟩
  invFun p := ⟨⟨p.1.1, by
    have h1 : p.1.1.2 < p.1.1.1 := lt_of_not_ge fun h => absurd (an'' h) (not_le.2 p.1.2)
    rw [← ag _ p.2, ← ag _ (by have := Fin.lt_def.1 h1; have := p.2; simp [pA] at *; omega)]; exact p.1.2⟩, p.2⟩
  left_inv p := rfl
  right_inv p := rfl
end idx

theorem nQ_val_apply {n : ℕ} {a : Fin n → ℤ × ℂ} (an : Antitone fun i => (a i).2.re) (Y : OppositeRadicalPosition a → ℂ) (r s : Fin n) :
    (lowerUnipotentOfRadical a Y).val r s = (if r = s then 1 else 0) + (if h : (a r).2.re < (a s).2.re then Y ⟨(r, s), h⟩ else 0) := by
  rw [radicalElement_val_of_antitone_re an]; rfl

theorem leviPart_val_of_lower_block_form {g : G ℂ (j + l)} (hB : bB g.val = 0) (hD : bD g.val = 1) : (mc g).val = bm (bA g.val) 1 := by
  rw [mc_val (by rw [hD, det_one]; exact isUnit_one), (radical_levi_of_lower_block_form hB hD).2]

theorem eq_leviPart_mul_oppositeUnipotent {g : G ℂ (j + l)} (hB : bB g.val = 0) (hD : bD g.val = 1) : g = mc g * nb j (miN (bC g.val)) := by
  refine Units.ext (eq_of_Gs_eq ?_)
  rw [Units.val_mul, blockReindexed_mul, Gs_nb_eq_fromBlocks, leviPart_val_of_lower_block_form hB hD, Gs_bm_eq_fromBlocks, lowerLeftBlockMatrix_radicalCoordinates, fromBlocks_multiply, blockReindexed_eq_fromBlocks, hB, hD]
  simp

theorem radicalCoordinates_lowerLeftBlockMatrix (X : LowerLeftBlockIndex (j + l) j → ℂ) : miN (lowerLeftBlockMatrix X) = X := by
  funext p
  simp only [miN, lowerLeftBlockMatrix]
  congr 1
  ext <;> simp <;> omega

theorem bA_apply₂ (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) (r s : Fin j) : bA g r s = g (Fin.castAdd l r) (Fin.castAdd l s) := by
  simp [bA, BlockReindexed, toBlocks₁₁]
theorem bC_apply (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) (r : Fin l) (s : Fin j) :
    bC g r s = g (Fin.natAdd j r) (Fin.castAdd l s) := by
  simp [bC, BlockReindexed, toBlocks₂₁]

section lam
variable {a : Fin (j + l) → ℤ × ℂ} (an : Antitone fun i => (a i).2.re) (la : Last a) (b : Brk (fun i => (a i).2.re) j)

abbrev spl (a : Fin (j + l) → ℤ × ℂ) := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : OppositeRadicalPosition a => ℂ) (pA a)).symm

theorem spl_apply (q : ({p : OppositeRadicalPosition a // pA a p} → ℂ) × ({p : OppositeRadicalPosition a // ¬ pA a p} → ℂ)) (p : OppositeRadicalPosition a) :
    spl a q p = if h : pA a p then q.1 ⟨p, h⟩ else q.2 ⟨p, h⟩ := rfl

include an in
theorem bA_nQ_spl_eq_of_fst (yA : {p : OppositeRadicalPosition a // pA a p} → ℂ) (yC yC' : {p : OppositeRadicalPosition a // ¬ pA a p} → ℂ) :
    bA (lowerUnipotentOfRadical a (spl a (yA, yC))).val = bA (lowerUnipotentOfRadical a (spl a (yA, yC'))).val := by
  ext r s
  rw [bA_apply₂, bA_apply₂, nQ_val_apply an, nQ_val_apply an]
  congr 1
  split_ifs with h
  · rw [spl_apply, spl_apply, dif_pos (show pA a _ by simp [pA]), dif_pos (show pA a _ by simp [pA])]
  · rfl

include an la b in
theorem bC_nQ_spl_eq (yA : {p : OppositeRadicalPosition a // pA a p} → ℂ) (yC : {p : OppositeRadicalPosition a // ¬ pA a p} → ℂ) :
    bC (lowerUnipotentOfRadical a (spl a (yA, yC))).val = lowerLeftBlockMatrix (yC ∘ eC a an la b) := by
  ext r s
  have hb : (a (Fin.natAdd j r)).2.re < (a (Fin.castAdd l s)).2.re := b.2 _ _ (by simp) (by simp)
  have hn : ¬ pA a ⟨(Fin.natAdd j r, Fin.castAdd l s), hb⟩ := by simp [pA]
  rw [bC_apply, nQ_val_apply an, if_neg (by simp [Fin.ext_iff]; omega), zero_add, dif_pos hb, spl_apply, dif_neg hn]
  rfl

include an la b in
theorem lam_a {φ : G ℂ (j + l) → ℂ} (hI : Integrable fun Y => φ (lowerUnipotentOfRadical a Y)) :
    LanglandsIntertwiningIntegralAtOne a φ = ∫ yA : {p : OppositeRadicalPosition a // pA a p} → ℂ, RightRadicalIntegral φ (mc (lowerUnipotentOfRadical a (spl a (yA, 0)))) := by
  have mp := measurePreserving_piEquivPiSubtypeProd (fun _ : OppositeRadicalPosition a => (volume : Measure ℂ)) (pA a)
  have hi : Integrable (fun q => φ (lowerUnipotentOfRadical a (spl a q))) (volume.prod volume) :=
    ((mp.symm _).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hI
  rw [LanglandsIntertwiningIntegralAtOne, split_int (pA a) (fun Y => φ (lowerUnipotentOfRadical a Y)), integral_prod _ hi]
  refine integral_congr_ae (.of_forall fun yA => ?_)
  have key : ∀ yC, lowerUnipotentOfRadical a (spl a (yA, yC)) = mc (lowerUnipotentOfRadical a (spl a (yA, 0))) * nb j (yC ∘ eC a an la b) := by
    intro yC
    conv_lhs => rw [eq_leviPart_mul_oppositeUnipotent (bB_nQ an _) (bD_nQ an la _)]
    rw [bC_nQ_spl_eq an la b, radicalCoordinates_lowerLeftBlockMatrix]
    congr 1
    exact Units.ext (by rw [leviPart_val_of_lower_block_form (bB_nQ an _) (bD_nQ an la _), leviPart_val_of_lower_block_form (bB_nQ an _) (bD_nQ an la _), bA_nQ_spl_eq_of_fst an yA yC 0])
  refine (integral_congr_ae (.of_forall fun yC => congrArg φ (key yC))).trans ?_
  exact reidx (eC a an la b) (fun x => φ (mc (lowerUnipotentOfRadical a (spl a (yA, 0))) * nb j x))
end lam
end RankinSelbergTheory.UnitaryExponents
end
end
section
open Matrix MeasureTheory Finset Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {j l : ℕ}

section lamb
variable {a'' : Fin (j + l) → ℤ × ℂ} (an'' : Antitone fun i => (a'' i).2.re) (la'' : Last a'')

include an'' la'' in
theorem bC_nQ_spl_eq_of_snd (yA yA' : {p : OppositeRadicalPosition a'' // pA a'' p} → ℂ) (yC : {p : OppositeRadicalPosition a'' // ¬ pA a'' p} → ℂ) :
    bC (lowerUnipotentOfRadical a'' (spl a'' (yA, yC))).val = bC (lowerUnipotentOfRadical a'' (spl a'' (yA', yC))).val := by
  ext r s
  rw [bC_apply, bC_apply, nQ_val_apply an'', nQ_val_apply an'']
  congr 1
  split_ifs with h
  · rw [spl_apply, spl_apply, dif_neg (show ¬ pA a'' _ by simp [pA]), dif_neg (show ¬ pA a'' _ by simp [pA])]
  · rfl

def cα (a'' : Fin (j + l) → ℤ × ℂ) : ℂ := ∫ yC : {p : OppositeRadicalPosition a'' // ¬ pA a'' p} → ℂ, (αf (bC (lowerUnipotentOfRadical a'' (spl a'' (0, yC))).val) : ℂ)

include an'' la'' in
theorem lam_b (c : ℝ) (φ : G ℂ (j + l) → ℂ) :
    LanglandsIntertwiningIntegralAtOne a'' (BigCellExtension c φ) = (∫ yA : {p : OppositeRadicalPosition a'' // pA a'' p} → ℂ, RightRadicalIntegral φ (mc (lowerUnipotentOfRadical a'' (spl a'' (yA, 0))))) * cα a'' := by
  classical
  rw [LanglandsIntertwiningIntegralAtOne, split_int (pA a'') (fun Y => BigCellExtension c φ (lowerUnipotentOfRadical a'' Y)), cα, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have hB := bB_nQ an'' (spl a'' q)
  have hD := bD_nQ an'' la'' (spl a'' q)
  have u : IsUnit (bD (lowerUnipotentOfRadical a'' (spl a'' q)).val).det := by rw [hD, det_one]; exact isUnit_one
  simp only
  rw [BigCellExtension, if_pos u, (radical_levi_of_lower_block_form hB hD).1, hD, det_one, norm_one, Real.one_rpow, Complex.ofReal_one, mul_one, mul_comm]
  congr 1
  · congr 1
    exact Units.ext (by rw [leviPart_val_of_lower_block_form hB hD, leviPart_val_of_lower_block_form (bB_nQ an'' _) (bD_nQ an'' la'' _), show q = (q.1, q.2) from rfl,
      bA_nQ_spl_eq_of_fst an'' q.1 q.2 0])
  · rw [show q = (q.1, q.2) from rfl, bC_nQ_spl_eq_of_snd an'' la'' q.1 0 q.2]
end lamb

theorem lam_tr {a a'' : Fin (j + l) → ℤ × ℂ} (an : Antitone fun i => (a i).2.re) (la : Last a)
    (an'' : Antitone fun i => (a'' i).2.re) (la'' : Last a'') (ag : ∀ i : Fin (j + l), i.val < j → a'' i = a i)
    (φ : G ℂ (j + l) → ℂ) :
    ∫ yA : {p : OppositeRadicalPosition a'' // pA a'' p} → ℂ, RightRadicalIntegral φ (mc (lowerUnipotentOfRadical a'' (spl a'' (yA, 0)))) =
      ∫ yA : {p : OppositeRadicalPosition a // pA a p} → ℂ, RightRadicalIntegral φ (mc (lowerUnipotentOfRadical a (spl a (yA, 0)))) := by
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans (reidx (eA a an an'' ag) (fun y => RightRadicalIntegral φ (mc (lowerUnipotentOfRadical a (spl a (y, 0))))))
  refine congrArg (RightRadicalIntegral φ) (Units.ext ?_)
  rw [leviPart_val_of_lower_block_form (bB_nQ an'' _) (bD_nQ an'' la'' _), leviPart_val_of_lower_block_form (bB_nQ an _) (bD_nQ an la _)]
  congr 1
  ext r s
  rw [bA_apply₂, bA_apply₂, nQ_val_apply an'', nQ_val_apply an]
  congr 1
  by_cases h : (a (Fin.castAdd l r)).2.re < (a (Fin.castAdd l s)).2.re
  · have h'' : (a'' (Fin.castAdd l r)).2.re < (a'' (Fin.castAdd l s)).2.re := by rwa [ag _ (by simp), ag _ (by simp)]
    rw [dif_pos h'', dif_pos h, spl_apply, spl_apply, dif_pos (show pA a'' _ by simp [pA]), dif_pos (show pA a _ by simp [pA])]
    rfl
  · have h'' : ¬ (a'' (Fin.castAdd l r)).2.re < (a'' (Fin.castAdd l s)).2.re := by rwa [ag _ (by simp), ag _ (by simp)]
    rw [dif_neg h'', dif_neg h]

theorem cα_ne {a'' : Fin (j + l) → ℤ × ℂ} (an'' : Antitone fun i => (a'' i).2.re) (la'' : Last a'') : cα a'' ≠ 0 := by
  classical
  set f : ({p : OppositeRadicalPosition a'' // ¬ pA a'' p} → ℂ) → ℝ := fun yC => αf (bC (lowerUnipotentOfRadical a'' (spl a'' (0, yC))).val)
  have cf : Continuous f := by
    refine αf_cont.comp ?_
    have : Continuous fun yC : {p : OppositeRadicalPosition a'' // ¬ pA a'' p} → ℂ => (lowerUnipotentOfRadical a'' (spl a'' (0, yC))).val := by
      simp only [radicalElement_val_of_antitone_re an'']
      refine continuous_const.add (continuous_pi fun r => continuous_pi fun s => ?_)
      simp only [nMQ]
      split_ifs with h
      · simp only [spl_apply]
        split_ifs
        · exact continuous_const
        · exact continuous_apply _
      · exact continuous_const
    show Continuous fun yC => (BlockReindexed (lowerUnipotentOfRadical a'' (spl a'' (0, yC))).val).submatrix Sum.inr Sum.inl
    exact (this.matrix_reindex _ _).matrix_submatrix _ _
  have cs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : {p : OppositeRadicalPosition a'' // ¬ pA a'' p} → ℂ) 1) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    obtain ⟨p, hp⟩ : ∃ p, 1 < ‖y p‖ := by
      by_contra! h
      exact absurd hy (not_lt.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 h))
    have pc : p.1.1.2.val < j := by
      by_contra h
      exact lt_irrefl _ ((la'' _ _ (not_lt.1 p.2) (not_lt.1 h)) ▸ p.1.2)
    have e : bC (lowerUnipotentOfRadical a'' (spl a'' (0, y))).val ⟨p.1.1.1.val - j, by omega⟩ ⟨p.1.1.2.val, pc⟩ = y p := by
      rw [bC_apply, nQ_val_apply an'']
      have i1 : Fin.natAdd j ⟨p.1.1.1.val - j, by omega⟩ = p.1.1.1 := Fin.ext (by simp; have := p.2; simp [pA] at this; omega)
      have i2 : Fin.castAdd l ⟨p.1.1.2.val, pc⟩ = p.1.1.2 := Fin.ext (by simp)
      rw [i1, i2, if_neg (fun e => lt_irrefl _ (e ▸ p.1.2)), zero_add, dif_pos p.1.2, spl_apply, dif_neg p.2]
    set M : Fin l → Fin j → ℂ := bC (lowerUnipotentOfRadical a'' (spl a'' (0, y))).val with hM
    have : 1 < ‖M‖ :=
      lt_of_lt_of_le (e ▸ hp) ((norm_le_pi_norm (M ⟨p.1.1.1.val - j, by omega⟩) ⟨p.1.1.2.val, pc⟩).trans
        (norm_le_pi_norm M _))
    show max 0 (1 - ‖M‖) = 0
    exact max_eq_left (by linarith)
  have f0 : f 0 = 1 := by
    have : bC (lowerUnipotentOfRadical a'' (spl a'' (0, 0))).val = 0 := by
      ext r s
      rw [bC_apply, nQ_val_apply an'', if_neg (by simp [Fin.ext_iff]; omega), zero_add]
      split_ifs <;> simp [spl_apply]
    simp only [f]
    rw [this]
    unfold αf
    rw [show ‖(show Fin l → Fin j → ℂ from (0 : Matrix (Fin l) (Fin j) ℂ))‖ = 0 from norm_zero]
    norm_num
  have pos := cf.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) cs (fun y => le_max_left _ _) (x := 0) (by rw [f0]; exact one_ne_zero)
  show (∫ yC, ((f yC : ℝ) : ℂ)) ≠ 0
  rw [integral_complex_ofReal]
  exact_mod_cast pos.ne'

theorem lam_id {a a'' : Fin (j + l) → ℤ × ℂ} (an : Antitone fun i => (a i).2.re) (la : Last a)
    (b : Brk (fun i => (a i).2.re) j)
    (an'' : Antitone fun i => (a'' i).2.re) (la'' : Last a'') (ag : ∀ i : Fin (j + l), i.val < j → a'' i = a i)
    (c : ℝ) {φ : G ℂ (j + l) → ℂ} (hI : Integrable fun Y => φ (lowerUnipotentOfRadical a Y)) :
    LanglandsIntertwiningIntegralAtOne a'' (BigCellExtension c φ) = LanglandsIntertwiningIntegralAtOne a φ * cα a'' := by
  rw [lam_b an'' la'' c φ, lam_tr an la an'' la'' ag φ, lam_a an la b hI]
end RankinSelbergTheory.UnitaryExponents
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L

theorem lam_const {n : ℕ} {a : Fin n → ℤ × ℂ} (h : ∀ i i', (a i).2.re = (a i').2.re) (φ : G ℂ n → ℂ) :
    LanglandsIntertwiningIntegralAtOne a φ = φ 1 := by
  have he : IsEmpty (OppositeRadicalPosition a) := ⟨fun p => lt_irrefl _ (h p.1.1 p.1.2 ▸ p.2)⟩
  rw [LanglandsIntertwiningIntegralAtOne, integral_unique]
  have u : (volume : Measure (OppositeRadicalPosition a → ℂ)).real Set.univ = 1 := by
    rw [Measure.real, MeasureTheory.volume_pi, Measure.pi_of_empty (x := default)]; simp
  rw [u, one_smul]
  have z : ∀ Y, nMQ a Y = 0 := fun Y => by
    ext r s; simp only [nMQ, Matrix.zero_apply]; split_ifs with h1
    · exact (he.false ⟨(r, s), h1⟩).elim
    · rfl
  congr 1
  refine Units.ext ?_
  rw [lowerUnipotentOfRadical, dif_pos (by rw [z, add_zero, det_one]; exact one_ne_zero)]
  show 1 + nMQ a _ = 1
  rw [z, add_zero]

theorem complexCharacter_of_norm_eq_one₂ (k : ℤ) (u : ℂ) {x : ℂ} (hx : ‖x‖ = 1) : chC k u x = x ^ k := by
  rw [chC, hx]; simp only [Complex.ofReal_one, div_one, Complex.one_cpow, mul_one]

def dualShiftedCharacters {n : ℕ} (a : Fin n → ℤ × ℂ) (c : ℝ) : Fin n → ℂ → ℂ := fun i => chC (-(a i).1) (c - (a i).2)

theorem kill_base {n : ℕ} {a : Fin n → ℤ × ℂ} (h : ∀ i i', (a i).2.re = (a i').2.re) {φ : G ℂ n → ℂ}
    (hf : Continuous φ) (e : Eqv (chi a) φ) (hk : Kill a φ) : φ 1 = 0 := by
  obtain ⟨v, hv, ev, v0, z⟩ := hk
  rcases Nat.eq_zero_or_pos n with n0 | n0
  · subst n0
    have o : ∀ k : G ℂ 0, k = 1 := fun k => Units.ext (Subsingleton.elim _ _)
    obtain ⟨g, hg⟩ := Function.ne_iff.1 v0
    have zg := z g
    have := isProbabilityMeasure_hm (MaximalCompactGL ℂ 0)
    simp only [o (_ * g), o (Subtype.val _), integral_const, probReal_univ, one_smul] at zg
    rw [o g] at hg
    simp only [mul_eq_zero] at zg
    exact zg.resolve_right hg
  set c := (a ⟨0, n0⟩).2.re
  set χo : Fin n → ℂ → ℂ := dualShiftedCharacters a c with hχo
  have qo : ∀ i, IsQuasiCharacter₂ (χo i) := fun i => LocalHarmonicAnalysis.Lr.G.qcC _ _
  have uo : ∀ i x, x ≠ 0 → ‖χo i x‖ = 1 := fun i x hx => by
    rw [hχo, dualShiftedCharacters, LocalHarmonicAnalysis.Lr.G.norm_complexCharacter _ _ hx, show (c - (a i).2 : ℂ).re = 0 by simp [c, h i ⟨0, n0⟩]]; simp
  have pt : ∀ i x, x ≠ 0 → chC 0 c x * (chi a i x)⁻¹ = χo i x := fun i x hx => by
    have inv : (chi a i x)⁻¹ = chC (-(a i).1) (-(a i).2) x := inv_eq_of_mul_eq_one_right (by
      rw [chi, chC_mul _ _ _ _ hx]; simp [chC])
    rw [inv, chC_mul _ _ _ _ hx, hχo, dualShiftedCharacters]; congr 1 <;> ring
  set cd : G ℂ n →* ℂ := charCompDet (complexCharHom 0 c)
  have cdK : ∀ k ∈ MaximalCompactGL ℂ n, cd k = 1 := fun k hk => detCharacter_of_mem_unitary c hk
  let f : G ℂ n → ℂ := fun g => cd g * v g
  have fe : Eqv χo f := fun b g hb => by
    simp only [f, map_mul, ev b g hb]
    have : cd b * cB (fun i x => (chi a i x)⁻¹) b = cB χo b := by
      rw [show cd b = chC 0 c b.val.det from rfl, det_of_isUpperTriangular hb,
        show chC 0 c (∏ i, b.val i i) = ∏ i, chC 0 c (b.val i i) from map_prod (complexCharHom 0 c) _ _, cB, cB,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [← mul_assoc, pt i _ (tri_ne hb i)]
    rw [← this]; ring
  have fc : Continuous f := ((LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG (smoothG_cdet (contDiffOn_complexCharHom 0 c))).mul hv)
  obtain ⟨f₀, e₀, k₀, c₀, -⟩ := (LocalHarmonicAnalysis.Lr.ext (𝕜 := ℂ) n).2.2 χo (fun g => conj (φ g)) qo fun t ht tt k hk => by
    rw [e t k tt, map_mul, cB, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have n1 := tri_K ht tt i
    have cj : (starRingEnd ℂ) (t.val i i) = (t.val i i)⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, n1]; simp
    rw [map_mul, n1, Complex.ofReal_one, Complex.one_cpow, map_one, mul_one, chi, complexCharacter_of_norm_eq_one₂ _ _ n1, hχo, dualShiftedCharacters,
      complexCharacter_of_norm_eq_one₂ _ _ n1, map_zpow₀, cj, _root_.inv_zpow']
  have pz : Lr.pr f₀ f = 0 := funext fun g => by
    simp only [Lr.pr, Pi.zero_apply]
    have : ∀ k : MaximalCompactGL ℂ n, (starRingEnd ℂ) (f₀ k) * f (k * g) = cd g * (φ k * v (k * g)) := fun k => by
      rw [k₀ k k.2, Complex.conj_conj]
      simp only [f, map_mul, cdK k k.2, one_mul]; ring
    simp only [this, integral_const_mul, z g, mul_zero]
  have cd0 : ∀ g, cd g ≠ 0 := fun g hz => by
    have := detCharacter_mul_detCharacter (n := n) c (-c) g
    rw [add_neg_cancel, detCharacter_zero] at this
    rw [show charCompDet (complexCharHom 0 (c : ℂ)) g = cd g from rfl, hz, zero_mul] at this
    exact zero_ne_one this
  rcases LocalHarmonicAnalysis.irreducible_principalSeries_complex n χo qo uo f₀ f (c₀ (Complex.continuous_conj.comp hf)) fc e₀ fe pz with h0 | h0
  · have := k₀ 1 (one_mem _)
    rw [h0, Pi.zero_apply, eq_comm, map_eq_zero] at this
    exact this
  · exact absurd (funext fun g => (mul_eq_zero.1 (congrFun h0 g)).resolve_left (cd0 g)) v0

theorem up_re {j l : ℕ} (a : Fin (j + l) → ℤ × ℂ) (c : ℝ) (i : Fin (j + l)) :
    (up j a c i).2.re = if j ≤ i.val then (a i).2.re + c else (a i).2.re := by
  simp only [up]; split_ifs <;> simp

theorem intertwiningVanishesOnNoncyclic₂ : IntertwiningVanishesOnNoncyclic := by
  intro n a an φ hf e hk
  suffices H : ∀ d, ∀ n (a : Fin n → ℤ × ℂ), (univ.image fun i => (a i).2.re).card = d →
      Antitone (fun i => (a i).2.re) → ∀ φ : G ℂ n → ℂ, Continuous φ → Eqv (chi a) φ → Kill a φ → LanglandsIntertwiningIntegralAtOne a φ = 0 from
    H _ n a rfl an φ hf e hk
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro n a hd an φ hf e hk
  by_cases h1 : d ≤ 1
  · have hall : ∀ i i', (a i).2.re = (a i').2.re := fun i i' =>
      Finset.card_le_one.1 (hd ▸ h1) _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ i'))
    rw [lam_const hall]; exact kill_base hall hf e hk
  push_neg at h1
  set S := univ.image fun i => (a i).2.re with hS
  have Sne : S.Nonempty := Finset.card_pos.1 (by omega)
  set m := S.min' Sne with hm
  have mle : ∀ i, m ≤ (a i).2.re := fun i => S.min'_le _ (mem_image_of_mem _ (mem_univ i))
  obtain ⟨i0, -, hi0⟩ := mem_image.1 (S.min'_mem Sne)
  obtain ⟨i1, hi1⟩ : ∃ i, m < (a i).2.re := by
    by_contra! hc
    have : S.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      obtain ⟨i', -, rfl⟩ := mem_image.1 hy
      rw [le_antisymm (hc i) (mle i), le_antisymm (hc i') (mle i')]
    omega
  generalize hj : (univ.filter fun i : Fin n => m < (a i).2.re).card = j
  have hjj : ∀ i : Fin n, i.val < j ↔ m < (a i).2.re := fun i => hj ▸
    Fin.lt_card_filter_univ_iff_apply_of_imp _ fun x y l hx => hx.trans_le (an l)
  have j0 : 0 < j := by have := (hjj i1).2 hi1; omega
  have jn : j ≤ n := hj ▸ (Finset.card_filter_le _ _).trans (by simp)
  have eqm : ∀ i : Fin n, j ≤ i.val → (a i).2.re = m := fun i hi =>
    le_antisymm (not_lt.1 fun h => absurd ((hjj i).2 h) (by omega)) (mle i)
  obtain ⟨l, rfl⟩ : ∃ l, n = j + l := ⟨n - j, by omega⟩
  have b : Brk (fun i => (a i).2.re) j := ⟨by omega, fun x y hx hy => by
    simp only; rw [eqm y hy]; exact (hjj x).1 hx⟩
  have la : Last a := fun r s hr hs => by rw [eqm r hr, eqm s hs]
  set p : Fin (j + l) := ⟨j - 1, by omega⟩
  have hp : m < (a p).2.re := (hjj p).1 (by simp [p]; omega)
  set c := (a p).2.re - m
  set a'' := up j a c
  have r'' : ∀ i : Fin (j + l), (a'' i).2.re = if j ≤ i.val then (a p).2.re else (a i).2.re := fun i => by
    rw [up_re]; split_ifs with h
    · rw [eqm i h]; simp [c]
    · rfl
  have an'' : Antitone fun i => (a'' i).2.re := fun x y hxy => by
    simp only [r'']
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact an (show x ≤ p from Fin.le_def.2 (by simp [p]; omega))
    · exact absurd (h2.trans (Fin.le_def.1 hxy)) h1
    · exact an hxy
  have la'' : Last a'' := fun r s hr hs => by rw [r'', r'', if_pos hr, if_pos hs]
  have ag : ∀ i : Fin (j + l), i.val < j → a'' i = a i := fun i hi => by simp [a'', up, not_le.2 hi]
  have hd'' : (univ.image fun i => (a'' i).2.re) = S.erase m := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, S]
    constructor
    · rintro ⟨i, rfl⟩
      rw [r'']
      split_ifs with h
      · exact ⟨hp.ne', p, rfl⟩
      · exact ⟨((hjj i).1 (by omega)).ne', i, rfl⟩
    · rintro ⟨hx, i, rfl⟩
      have hi : i.val < j := (hjj i).2 (lt_of_le_of_ne (mle i) (Ne.symm hx))
      exact ⟨i, by rw [r'', if_neg (by omega)]⟩
  have cd : (univ.image fun i => (a'' i).2.re).card < d := by
    rw [hd'', card_erase_of_mem (S.min'_mem Sne)]; omega
  have k'' := kill_up a an b hf e c hk
  have z := ih _ cd (j + l) a'' rfl an'' (BigCellExtension c φ) (continuous_Ef a an b hf e c) (eqv_chi_up_Ef a c e) k''
  rw [lam_id an la b an'' la'' ag c (RankinSelbergTheory.UnitaryQuotientLemmas.gindikinKarpelevichBlockParabolic₂ (j + l) a an φ hf e)] at z
  exact (mul_eq_zero.1 z).resolve_right (cα_ne an'' la'')

theorem lq : UnitaryQuotientUniqueness := lq_of _root_.RankinSelbergTheory.UnitaryQuotientLemmas.gindikinKarpelevichBlockParabolic₂ intertwiningVanishesOnNoncyclic₂ _root_.RankinSelbergTheory.UnitaryQuotientLemmas.nzQ
theorem h2 : ArchimedeanComponentProperty → H2 := fun hM => h2_of hM lq
theorem h1 : ArchimedeanComponentProperty → H1 := fun hM => h1_of hM lq
theorem h0 : CrudeArchimedeanBound → H0 := fun hM => h0_of hM lq
theorem h0' : H0 := h0 ms0
end RankinSelbergTheory.UnitaryExponents
end
end
