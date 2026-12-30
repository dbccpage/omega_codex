import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
structure AwayFromPlaceHypotheses [IsCMField E] (I : Finset ℕ) (w : AutomorphicRepresentationsGL.CP E) (R : ℝ) (t : ProductTestFunction₄ E N) : Prop where
  sup : ∀ w', w' ≠ w → ∀ y, t.fi w' y ≠ 0 → memExpEntryBall R y
  inv : ∀ w', w' ≠ w → ∀ g ∈ (SymmetricComplexGL N).K, inM I (g : Matrix (Fin N) (Fin N) ℂ) → ∀ y,
    t.fi w' ((TwistedTraceFormula.thJ g)⁻¹ * y * g) = t.fi w' y
  finite_support_condition : ∀ y, t.ff y ≠ 0 → lip (((1, 1), y) : AdelicGeneralLinear E N) ≤ R ∧ lip (((1, 1), y) : AdelicGeneralLinear E N)⁻¹ ≤ R
  finite_invariance : ∀ k ∈ LeviMaximalCompact₃ E (N := N) I, ∀ y, t.ff ((thJ k).2⁻¹ * y * k.2) = t.ff y
def LocalIntegrationByParts : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → PolygonSymmetryOfKernelSupport → MahlerCompactness → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (I : Finset ℕ) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))), IsThetaStableBreakSet N I → IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) →
  IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) → ∃ C T1 : ℝ, ∀ (r : ℕ) (R B : ℝ) (w : AutomorphicRepresentationsGL.CP E) (ψ : GC N → Matrix (Fin N) (Fin N) ℂ)
  (t : ProductTestFunction₄ E N) (G : (Fin (N / 2) → ℝ) → ℝ) (T : ℝ) (μ : Measure (AdelicLeviType E N I)) (α : AdelicLeviType E N I → ℝ)
  (αQ : ℕ → AdelicLeviType E N I → ℝ) (β : ℕ → AdelicGeneralLinear E N → AdelicGeneralLinear E N), 1 ≤ R → 1 ≤ r → T1 * R ≤ T → μ.IsHaarMeasure →
  Fld I ψ R r B → Reg J r B (t.upd w 0) → AwayFromPlaceHypotheses I w R t →
  (∀ m : GC N, inM I (m : Matrix (Fin N) (Fin N) ℂ) → t.fi w m = dv ψ m) →
  ContDiff ℝ (⊤ : ℕ∞) G → HasCompactSupport G →
  (∀ m ∈ AdelicLevi₂ E (N := N) I, G (halfPolygonVector h2 m) ≠ 0 → standardFlagPolygonIndicator h2 I m = 1 → ∀ j ∈ I, T ≤ (adelicDegreeFunction h2 m).gap j + (adelicDegreeFunction h2 m).gap (N - j)) →
  (∀ m ∈ AdelicLevi₂ E (N := N) I, ∀ i : Fin (N / 2), fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) ≠ 0 →
    T ≤ (adelicDegreeFunction h2 m).gap ((i : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((i : ℕ) + 1))) →
  FdW ((RationalLeviTwoPowerGroup E (N := N) I).subgroupOf (AdelicLevi₂ E I)) α →
  (∀ i, FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) I (I ∪ {i, N - i})).subgroupOf (AdelicLevi₂ E I)) (αQ i)) →
  (∀ i, IwP I (I ∪ {i, N - i}) (β i)) →
  LevelIntegral I μ α (fun m => G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 I m) t.fn id =
    -∑ i : Fin (N / 2), if (i : ℕ) + 1 ∈ I then 0 else
      LevelIntegral I μ (αQ (i + 1)) (fun m => fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) * standardFlagPolygonIndicator h2 (I ∪ {(i : ℕ) + 1, N - (i + 1)}) m)
        (t.upd w fun y => lq ((i : ℕ) + 1) (ψ y)).fn (β ((i : ℕ) + 1))
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
variable {N : ℕ}
section mat
variable {R : Type} [CommRing R] {I : Finset ℕ}
theorem blockTriangular_iff_blockIndex {x : Matrix (Fin N) (Fin N) R} : isBlockUpperTriangularFor I x ↔ x.BlockTriangular (bk I) := Iff.rfl
theorem blockDiagonal_iff_blockTriangular {x : Matrix (Fin N) (Fin N) R} :
    isBlockDiagonalFor I x ↔ x.BlockTriangular (bk I) ∧ x.BlockTriangular (OrderDual.toDual ∘ bk I) := by
  constructor
  · intro h
    exact ⟨fun a b e => h a b (ne_of_gt e), fun a b e => h a b (ne_of_lt e)⟩
  · rintro ⟨h1, h2⟩ a b e
    rcases lt_or_gt_of_ne e with e | e
    · exact h2 e
    · exact h1 e
theorem blockTriangular_one₂ : isBlockUpperTriangularFor I (1 : Matrix (Fin N) (Fin N) R) := blockTriangular_one
theorem blockDiagonal_one₄ : isBlockDiagonalFor I (1 : Matrix (Fin N) (Fin N) R) := blockDiagonal_iff_blockTriangular.2 ⟨blockTriangular_one, blockTriangular_one⟩
theorem blockTriangular_mul₂ {x y : Matrix (Fin N) (Fin N) R} (hx : isBlockUpperTriangularFor I x) (hy : isBlockUpperTriangularFor I y) : isBlockUpperTriangularFor I (x * y) :=
  BlockTriangular.mul hx hy
theorem blockDiagonal_mul₄ {x y : Matrix (Fin N) (Fin N) R} (hx : isBlockDiagonalFor I x) (hy : isBlockDiagonalFor I y) : isBlockDiagonalFor I (x * y) :=
  blockDiagonal_iff_blockTriangular.2 ⟨BlockTriangular.mul (blockDiagonal_iff_blockTriangular.1 hx).1 (blockDiagonal_iff_blockTriangular.1 hy).1, BlockTriangular.mul (blockDiagonal_iff_blockTriangular.1 hx).2 (blockDiagonal_iff_blockTriangular.1 hy).2⟩
theorem blockTriangular_gl_inv {α : Type} [LinearOrder α] {b : Fin N → α} {g : GL (Fin N) R} (h : g.val.BlockTriangular b) :
    (g⁻¹).val.BlockTriangular b := by
  letI := g.invertible
  have := blockTriangular_inv_of_blockTriangular h
  rwa [Matrix.coe_units_inv]
theorem blockTriangular_inv {g : GL (Fin N) R} (h : isBlockUpperTriangularFor I g.val) : isBlockUpperTriangularFor I (g⁻¹).val := blockTriangular_gl_inv h
theorem blockDiagonal_inv₂ {g : GL (Fin N) R} (h : isBlockDiagonalFor I g.val) : isBlockDiagonalFor I (g⁻¹).val :=
  blockDiagonal_iff_blockTriangular.2 ⟨blockTriangular_gl_inv (blockDiagonal_iff_blockTriangular.1 h).1, blockTriangular_gl_inv (blockDiagonal_iff_blockTriangular.1 h).2⟩
theorem blockIndex_le_of_le (a b : Fin N) (h : a ≤ b) : bk I a ≤ bk I b := by
  unfold bk
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans (Fin.le_def.1 h)⟩
theorem bk_eq_iff_of_le {a b : Fin N} (h : a ≤ b) : bk I a = bk I b ↔ ∀ i ∈ I, (a : ℕ) < i → ¬ i ≤ (b : ℕ) := by
  have sub : I.filter (· ≤ (a : ℕ)) ⊆ I.filter (· ≤ (b : ℕ)) := fun i hi => by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans (Fin.le_def.1 h)⟩
  constructor
  · intro e i hi h1 h2
    have := Finset.eq_of_subset_of_card_le sub (le_of_eq e.symm)
    have m : i ∈ I.filter (· ≤ (b : ℕ)) := by simp [hi, h2]
    rw [← this] at m
    simp only [Finset.mem_filter] at m
    omega
  · intro H
    unfold bk
    congr 1
    refine Finset.Subset.antisymm sub fun i hi => ?_
    simp only [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_contra c
    exact H i hi.1 (by omega) hi.2
theorem blockIndex_rev_eq (hI : IsThetaStableBreakSet N I) {a b : Fin N} (e : bk I a = bk I b) : bk I a.rev = bk I b.rev := by
  wlog h : a ≤ b generalizing a b
  · exact (this e.symm (le_of_not_ge h)).symm
  have hr : b.rev ≤ a.rev := Fin.rev_le_rev.2 h
  refine Eq.symm ((bk_eq_iff_of_le hr).2 fun i hi h1 h2 => ?_)
  have := (bk_eq_iff_of_le h).1 e (N - i) (hI.2 i hi)
  have hi' := (hI.1 i hi)
  simp only [Fin.val_rev] at h1 h2
  have := a.2; have := b.2
  exact (bk_eq_iff_of_le h).1 e (N - i) (hI.2 i hi) (by omega) (by omega)
end mat
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
variable {N : ℕ} {E : Type} [Field E] [NumberField E] {I : Finset ℕ}
theorem blockDiagonal_map₃ {R S : Type} [Ring R] [Ring S] (f : R →+* S) {x : Matrix (Fin N) (Fin N) R} (h : isBlockDiagonalFor I x) :
    isBlockDiagonalFor I (x.map f) := fun a b e => by simp [h a b e]
theorem blockTriangular_map {R S : Type} [Ring R] [Ring S] (f : R →+* S) {x : Matrix (Fin N) (Fin N) R} (h : isBlockUpperTriangularFor I x) :
    isBlockUpperTriangularFor I (x.map f) := fun a b e => by simp [h a b e]
variable (E) in
def MAs (I : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) where
  carrier := {x | HoldsAtAllPlaces (fun x => isBlockDiagonalFor I x) x}
  mul_mem' {x y} hx hy := ⟨fun w => blockDiagonal_mul₄ (hx.1 w) (hy.1 w), fun w => blockDiagonal_mul₄ (hx.2.1 w) (hy.2.1 w), blockDiagonal_mul₄ hx.2.2 hy.2.2⟩
  one_mem' := ⟨fun w => blockDiagonal_one₄, fun w => blockDiagonal_one₄, blockDiagonal_one₄⟩
  inv_mem' {x} hx := ⟨fun w => blockDiagonal_inv₂ (hx.1 w), fun w => blockDiagonal_inv₂ (hx.2.1 w), blockDiagonal_inv₂ hx.2.2⟩
variable (E) in
def QAs (I : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) where
  carrier := {x | HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I x) x}
  mul_mem' {x y} hx hy := ⟨fun w => blockTriangular_mul₂ (hx.1 w) (hy.1 w), fun w => blockTriangular_mul₂ (hx.2.1 w) (hy.2.1 w), blockTriangular_mul₂ hx.2.2 hy.2.2⟩
  one_mem' := ⟨fun w => blockTriangular_one₂, fun w => blockTriangular_one₂, blockTriangular_one₂⟩
  inv_mem' {x} hx := ⟨fun w => blockTriangular_inv (hx.1 w), fun w => blockTriangular_inv (hx.2.1 w), blockTriangular_inv hx.2.2⟩
theorem mem_adelicLevi {x : AdelicGeneralLinear E N} : x ∈ AdelicLevi₂ E I ↔ HoldsAtAllPlaces (fun x => isBlockDiagonalFor I x) x := by
  have : AdelicLevi₂ E (N := N) I = MAs E I := Subgroup.closure_eq (MAs E I)
  rw [this]; rfl
theorem mem_adelicParabolic {x : AdelicGeneralLinear E N} : x ∈ AdelicParabolic₃ E I ↔ HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I x) x := by
  have : AdelicParabolic₃ E (N := N) I = QAs E I := Subgroup.closure_eq (QAs E I)
  rw [this]; rfl
variable (E) in
def MEs (I : Finset ℕ) : Subgroup (GL (Fin N) E) where
  carrier := {x | isBlockDiagonalFor I x.val}
  mul_mem' {x y} hx hy := blockDiagonal_mul₄ hx hy
  one_mem' := blockDiagonal_one₄
  inv_mem' {x} hx := blockDiagonal_inv₂ hx
variable (E) in
def QEs (I : Finset ℕ) : Subgroup (GL (Fin N) E) where
  carrier := {x | isBlockUpperTriangularFor I x.val}
  mul_mem' {x y} hx hy := blockTriangular_mul₂ hx hy
  one_mem' := blockTriangular_one₂
  inv_mem' {x} hx := blockTriangular_inv hx
theorem mem_rationalLevi {γ : GL (Fin N) E} : γ ∈ RationalLevi E I ↔ isBlockDiagonalFor I γ.val := by
  have : RationalLevi E (N := N) I = MEs E I := Subgroup.closure_eq (MEs E I)
  rw [this]; rfl
theorem mem_rationalParabolic {γ : GL (Fin N) E} : γ ∈ RationalParabolic₃ E I ↔ isBlockUpperTriangularFor I γ.val := by
  have : RationalParabolic₃ E (N := N) I = QEs E I := Subgroup.closure_eq (QEs E I)
  rw [this]; rfl
theorem rational_mem_adelicLevi {γ : GL (Fin N) E} (h : γ ∈ RationalLevi E I) : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ ∈ AdelicLevi₂ E I := by
  have h' := mem_rationalLevi.1 h
  exact mem_adelicLevi.2 ⟨fun w => blockDiagonal_map₃ _ h', fun w => blockDiagonal_map₃ _ h', blockDiagonal_map₃ _ h'⟩
theorem rational_mem_adelicParabolic {γ : GL (Fin N) E} (h : γ ∈ RationalParabolic₃ E I) : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ ∈ AdelicParabolic₃ E I := by
  have h' := mem_rationalParabolic.1 h
  exact mem_adelicParabolic.2 ⟨fun w => blockTriangular_map _ h', fun w => blockTriangular_map _ h', blockTriangular_map _ h'⟩
theorem complexPlaceInclusion_mem_adelicLevi (w : AutomorphicRepresentationsGL.CP E) {g : GL (Fin N) ℂ} (h : isBlockDiagonalFor I g.val) : AutomorphicRepresentationsGL.jC w g ∈ AdelicLevi₂ E I := by
  refine mem_adelicLevi.2 ⟨fun w' => ?_, fun w' => ?_, ?_⟩
  · simpa [AutomorphicRepresentationsGL.jC] using blockDiagonal_one₄
  · by_cases e : w' = w
    · subst e; simpa [AutomorphicRepresentationsGL.jC] using h
    · simpa [AutomorphicRepresentationsGL.jC, e] using blockDiagonal_one₄
  · simpa [AutomorphicRepresentationsGL.jC] using blockDiagonal_one₄
theorem sc_blk {R : Type} [Field R] (u : Rˣ) : isBlockDiagonalFor I ((u • (1 : GL (Fin N) R)).val) := fun a b e => by
  have : a ≠ b := fun h => e (by rw [h])
  simp [Units.smul_def, this]
theorem twoPowScalar_mem (k : ℤ) : sc2 E (N := N) k ∈ AdelicLevi₂ E I :=
  mem_adelicLevi.2 ⟨fun w => sc_blk _, fun w => sc_blk _, blockDiagonal_one₄⟩
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace LeviCovering
section spec
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (b : ι → κ)
def bM (F : ∀ k, Matrix {i // b i = k} {i // b i = k} ℂ) : Matrix ι ι ℂ :=
  (blockDiagonal' F).submatrix (Equiv.sigmaFiberEquiv b).symm (Equiv.sigmaFiberEquiv b).symm
theorem blockMatrix_mul₆ (F G : ∀ k, Matrix {i // b i = k} {i // b i = k} ℂ) :
    bM b F * bM b G = bM b (fun k => F k * G k) := by
  rw [bM, bM, bM, submatrix_mul_equiv, blockDiagonal'_mul]
theorem conjTranspose_bM (F : ∀ k, Matrix {i // b i = k} {i // b i = k} ℂ) :
    (bM b F)ᴴ = bM b (fun k => (F k)ᴴ) := by
  rw [bM, bM, conjTranspose_submatrix, blockDiagonal'_conjTranspose]
theorem blockMatrix_one₅ : bM b (fun k => (1 : Matrix {i // b i = k} {i // b i = k} ℂ)) = 1 := by
  have e : (fun k => (1 : Matrix {i // b i = k} {i // b i = k} ℂ)) = 1 := rfl
  rw [bM, e, blockDiagonal'_one, submatrix_one_equiv]
theorem bM_diagonal (d : ι → ℂ) : bM b (fun k => diagonal fun i : {i // b i = k} => d i) = diagonal d := by
  rw [bM, blockDiagonal'_diagonal, submatrix_diagonal_equiv]
  congr 1
theorem bM_apply_of_ne (F : ∀ k, Matrix {i // b i = k} {i // b i = k} ℂ) (i j : ι) (h : b i ≠ b j) : bM b F i j = 0 := by
  simp only [bM, submatrix_apply, Equiv.sigmaFiberEquiv, Equiv.coe_fn_symm_mk]
  exact blockDiagonal'_apply_ne _ _ _ h
theorem blockMatrix_apply₂ (F : ∀ k, Matrix {i // b i = k} {i // b i = k} ℂ) (k : κ) (i j : {i // b i = k}) :
    bM b F i.1 j.1 = F k i j := by
  have e : ∀ x : {i // b i = k}, (Equiv.sigmaFiberEquiv b).symm x.1 = ⟨k, x⟩ := fun x =>
    (Equiv.sigmaFiberEquiv b).symm_apply_eq.2 rfl
  simp only [bM, submatrix_apply]
  rw [e i, e j]
  exact blockDiagonal'_apply_eq F k i j
theorem bM_toSquareBlock (Y : Matrix ι ι ℂ) (hb : ∀ i j, b i ≠ b j → Y i j = 0) :
    bM b (fun k => Y.toSquareBlock b k) = Y := by
  ext i j
  by_cases h : b i = b j
  · exact blockMatrix_apply₂ b _ (b j) ⟨i, h⟩ ⟨j, rfl⟩
  · rw [bM_apply_of_ne b _ i j h, hb i j h]
theorem blk_spec (Y : Matrix ι ι ℂ) (hY : Yᴴ = Y) (hb : ∀ i j, b i ≠ b j → Y i j = 0) :
    ∃ (U : Matrix ι ι ℂ) (d : ι → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ (∀ i j, b i ≠ b j → U i j = 0) ∧
      Y = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by
  have hk : ∀ k, (Y.toSquareBlock b k).IsHermitian := fun k => by
    ext i j
    have := congrFun (congrFun hY i.1) j.1
    simpa [toSquareBlock_def] using this
  let V : ∀ k, Matrix {i // b i = k} {i // b i = k} ℂ := fun k => (hk k).eigenvectorUnitary
  have h1 : ∀ k, V k * (V k)ᴴ = 1 := fun k => by
    have := Unitary.coe_mul_star_self (hk k).eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have h2 : ∀ k, (V k)ᴴ * V k = 1 := fun k => by
    have := Unitary.coe_star_mul_self (hk k).eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have h3 : ∀ k, Y.toSquareBlock b k = V k * diagonal (fun i => (((hk k).eigenvalues i : ℝ) : ℂ)) * (V k)ᴴ := fun k => by
    have := (hk k).spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, Function.comp_def] using this
  let d : ι → ℝ := fun i => (hk (b i)).eigenvalues ⟨i, rfl⟩
  refine ⟨bM b V, d, ?_, ?_, bM_apply_of_ne b V, ?_⟩
  · rw [conjTranspose_bM, blockMatrix_mul₆]; simp only [h1]; exact blockMatrix_one₅ b
  · rw [conjTranspose_bM, blockMatrix_mul₆]; simp only [h2]; exact blockMatrix_one₅ b
  · rw [conjTranspose_bM, ← bM_diagonal b, blockMatrix_mul₆, blockMatrix_mul₆]
    conv_lhs => rw [← bM_toSquareBlock b Y hb]
    congr 1
    funext k
    have h4 : (diagonal fun i => (((hk k).eigenvalues i : ℝ) : ℂ)) = diagonal fun i : {i // b i = k} => ((d i : ℝ) : ℂ) := by
      congr 1
      funext i
      obtain ⟨i, rfl⟩ := i
      rfl
    rw [h3 k, h4]
end spec
end LeviCovering
end C
end TwistedTraceFormula
end
end
section
open Matrix
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace LeviCovering
variable {N : ℕ} (I : Finset ℕ)
def BlockDiagonalSubgroup : Subgroup (GC N) where
  carrier := {g | isBlockDiagonalFor I g.val}
  one_mem' := FundamentalDomainFolding.blockDiagonal_one₄
  mul_mem' := fun ha hb => FundamentalDomainFolding.blockDiagonal_mul₄ ha hb
  inv_mem' := fun h => FundamentalDomainFolding.blockDiagonal_inv₂ h
def dG (d : Fin N → ℂˣ) : GC N :=
  ⟨diagonal fun a => (d a : ℂ), diagonal fun a => ((d a)⁻¹ : ℂˣ), by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩
theorem dG_mem_Mc (d : Fin N → ℂˣ) : dG d ∈ BlockDiagonalSubgroup (N := N) I := fun a b e => by
  have : a ≠ b := fun h => e (by rw [h])
  simp [dG, this]
def dH : (Fin N → ℂˣ) →* BlockDiagonalSubgroup (N := N) I where
  toFun d := ⟨dG d, dG_mem_Mc I d⟩
  map_one' := by
    refine Subtype.ext (Units.ext ?_)
    simp [dG]
  map_mul' d e := by
    refine Subtype.ext (Units.ext ?_)
    simp [dG, diagonal_mul_diagonal]
def pG (σ : Equiv.Perm (Fin N)) : GC N :=
  ⟨(1 : Matrix (Fin N) (Fin N) ℂ).submatrix σ id, (1 : Matrix (Fin N) (Fin N) ℂ).submatrix σ.symm id, by
    ext i j; rw [Matrix.mul_apply]
    exact (Finset.sum_eq_single (σ i) (fun c _ hc => by simp [Matrix.one_apply, hc.symm]) (by simp)).trans (by simp [Matrix.one_apply]), by
    ext i j; rw [Matrix.mul_apply]
    exact (Finset.sum_eq_single (σ.symm i) (fun c _ hc => by simp [Matrix.one_apply, hc.symm]) (by simp)).trans (by simp [Matrix.one_apply])⟩
theorem permutation_mem_blockDiagonalSubgroup {σ : Equiv.Perm (Fin N)} (h : ∀ a, bk I (σ a) = bk I a) : pG σ ∈ BlockDiagonalSubgroup (N := N) I := fun a b e => by
  have : σ a ≠ b := fun h' => e (by rw [← h', h])
  simp [pG, this]
theorem pG_mul_dG (σ : Equiv.Perm (Fin N)) (d : Fin N → ℂˣ) : pG σ * dG d = dG (d ∘ σ) * pG σ := by
  refine Units.ext ?_
  ext i j
  simp only [pG, dG, Units.val_mul, mul_diagonal, diagonal_mul, submatrix_apply, id, Function.comp, Matrix.one_apply]
  by_cases h : σ i = j
  · subst h; simp [mul_comm]
  · simp [h]
variable {I}
theorem psi_perm (ψ : BlockDiagonalSubgroup (N := N) I →* ℝ≥0) {σ : Equiv.Perm (Fin N)} (h : ∀ a, bk I (σ a) = bk I a) (d : Fin N → ℂˣ) :
    ψ (dH I (d ∘ σ)) = ψ (dH I d) := by
  have e : (⟨pG σ, permutation_mem_blockDiagonalSubgroup I h⟩ : BlockDiagonalSubgroup (N := N) I) * dH I d = dH I (d ∘ σ) * ⟨pG σ, permutation_mem_blockDiagonalSubgroup I h⟩ :=
    Subtype.ext (pG_mul_dG σ d)
  have e2 := congrArg ψ e
  rw [map_mul, map_mul, mul_comm] at e2
  have p0 : ψ ⟨pG σ, permutation_mem_blockDiagonalSubgroup I h⟩ ≠ 0 := by
    intro p
    have := congrArg ψ (mul_inv_cancel (⟨pG σ, permutation_mem_blockDiagonalSubgroup I h⟩ : BlockDiagonalSubgroup (N := N) I))
    rw [map_mul, p, zero_mul, map_one] at this
    exact zero_ne_one this
  exact (mul_right_cancel₀ p0 e2).symm
theorem blockScalar_central (k : ℕ) (c : ℂˣ) (g : BlockDiagonalSubgroup (N := N) I) :
    g * dH I (fun a => if bk I a = k then c else 1) = dH I (fun a => if bk I a = k then c else 1) * g := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  change (g.1.val * diagonal (fun a => ((if bk I a = k then c else 1 : ℂˣ) : ℂ)) : Matrix (Fin N) (Fin N) ℂ) i j =
    (diagonal (fun a => ((if bk I a = k then c else 1 : ℂˣ) : ℂ)) * g.1.val : Matrix (Fin N) (Fin N) ℂ) i j
  rw [mul_diagonal, diagonal_mul]
  by_cases h : bk I i = bk I j
  · simp only [h]; rw [mul_comm]
  · rw [show g.1.val i j = 0 from g.2 i j h]; simp
theorem psi_single (ψ : BlockDiagonalSubgroup (N := N) I →* ℝ≥0) (hz : ∀ z : BlockDiagonalSubgroup (N := N) I, (∀ g, g * z = z * g) → ψ z = 1) (a : Fin N) (c : ℂˣ) :
    ψ (dH I (Pi.mulSingle a c)) = 1 := by
  have e : (fun x : Fin N => (if bk I x = bk I a then c else 1 : ℂˣ)) = ∏ x ∈ Finset.univ.filter (fun x : Fin N => bk I x = bk I a), Pi.mulSingle x c := by
    funext y
    rw [Finset.prod_apply]
    by_cases h : bk I y = bk I a
    · rw [if_pos h, Finset.prod_eq_single y (fun x _ hx => by simp [hx.symm]) (fun q => absurd (by simpa using h) q)]
      simp
    · rw [if_neg h]
      refine (Finset.prod_eq_one fun x hx => ?_).symm
      have : y ≠ x := fun q => h (by rw [q]; simpa using hx)
      simp [this]
  have all : ∀ x ∈ Finset.univ.filter (fun x : Fin N => bk I x = bk I a), ψ (dH I (Pi.mulSingle x c)) = ψ (dH I (Pi.mulSingle a c)) := fun x hx => by
    have hx' : bk I x = bk I a := by simpa using hx
    have h1 : ∀ y, bk I (Equiv.swap x a y) = bk I y := fun y => by
      rcases eq_or_ne y x with rfl | h1
      · simp [hx']
      rcases eq_or_ne y a with rfl | h2
      · simp [hx']
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [← psi_perm ψ h1 (Pi.mulSingle a c)]
    congr 2
    funext y
    simp only [Function.comp, Pi.mulSingle_apply]
    by_cases h : y = x
    · simp [h]
    · have : Equiv.swap x a y ≠ a := fun q => h (by simpa using congrArg (Equiv.swap x a) q)
      simp [h, this]
  let φ : (Fin N → ℂˣ) →* ℝ≥0 := ψ.comp (dH I)
  have h2 : φ (fun x : Fin N => (if bk I x = bk I a then c else 1 : ℂˣ)) = 1 := hz _ (blockScalar_central (bk I a) c)
  have all' : ∀ x ∈ Finset.univ.filter (fun x : Fin N => bk I x = bk I a), φ (Pi.mulSingle x c) = φ (Pi.mulSingle a c) := all
  rw [e, map_prod, Finset.prod_congr rfl all', Finset.prod_const] at h2
  exact (pow_eq_one_iff_of_nonneg zero_le (Finset.card_ne_zero.2 ⟨a, by simp⟩)).1 h2
theorem psi_diag (ψ : BlockDiagonalSubgroup (N := N) I →* ℝ≥0) (hz : ∀ z : BlockDiagonalSubgroup (N := N) I, (∀ g, g * z = z * g) → ψ z = 1) (d : Fin N → ℂˣ) :
    ψ (dH I d) = 1 := by
  let φ : (Fin N → ℂˣ) →* ℝ≥0 := ψ.comp (dH I)
  change φ d = 1
  rw [← Finset.univ_prod_mulSingle d, map_prod]
  exact Finset.prod_eq_one fun a _ => psi_single ψ hz a _
theorem exp_eq_conj_diagonal_exp {Y : Matrix (Fin N) (Fin N) ℂ} (s : ℝ) (U : GC N) (d : Fin N → ℝ) (h : Y = U.val * diagonal (fun i => (d i : ℂ)) * (U⁻¹).val) :
    AutomorphicRepresentationsGL.matrixExpGL Y s = U * dG (fun a => Units.mk0 (Complex.exp (s * d a)) (Complex.exp_ne_zero _)) * U⁻¹ := by
  refine Units.ext ?_
  have e : (AutomorphicRepresentationsGL.matrixExpGL Y s).val = NormedSpace.exp ((s : ℂ) • Y) := IsUnit.unit_spec _
  have e2 : (s : ℂ) • Y = U.val * diagonal (fun i => (s : ℂ) * d i) * (U⁻¹).val := by
    have hd : diagonal (fun i => (s : ℂ) * d i) = (s : ℂ) • diagonal (fun i => (d i : ℂ)) := by
      ext i j
      by_cases q : i = j
      · simp [q]
      · simp [q]
    rw [h, hd, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, e2, Matrix.exp_units_conj, Matrix.exp_diagonal]
  simp only [Units.val_mul, dG]
  congr 3
  funext a
  simp [Complex.exp_eq_exp_ℂ, Pi.coe_exp]
theorem psi_exp (ψ : BlockDiagonalSubgroup (N := N) I →* ℝ≥0) (hz : ∀ z : BlockDiagonalSubgroup (N := N) I, (∀ g, g * z = z * g) → ψ z = 1)
    {Y : Matrix (Fin N) (Fin N) ℂ} (hY : Yᴴ = Y) (hM : inM I Y) (s : ℝ) (h : AutomorphicRepresentationsGL.matrixExpGL Y s ∈ BlockDiagonalSubgroup (N := N) I) :
    ψ ⟨AutomorphicRepresentationsGL.matrixExpGL Y s, h⟩ = 1 := by
  let b : Fin N → Fin (I.card + 1) := fun a => ⟨bk I a, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  have hb : ∀ i j, b i ≠ b j → bk I i ≠ bk I j := fun i j q e => q (Fin.ext e)
  have hb' : ∀ i j, bk I i ≠ bk I j → b i ≠ b j := fun i j q e => q (congrArg Fin.val e)
  obtain ⟨U, d, h1, h2, h3, h4⟩ := blk_spec b Y hY (fun i j q => hM i j (hb i j q))
  let Ug : GC N := ⟨U, Uᴴ, h1, h2⟩
  have hU : Ug ∈ BlockDiagonalSubgroup (N := N) I := fun i j q => h3 i j (hb' i j q)
  have e := exp_eq_conj_diagonal_exp (Y := Y) s Ug d h4
  let u : BlockDiagonalSubgroup (N := N) I := ⟨Ug, hU⟩
  have e2 : (⟨AutomorphicRepresentationsGL.matrixExpGL Y s, h⟩ : BlockDiagonalSubgroup (N := N) I) = u * dH I (fun a => Units.mk0 (Complex.exp (s * d a)) (Complex.exp_ne_zero _)) * u⁻¹ :=
    Subtype.ext e
  rw [e2, map_mul, map_mul, psi_diag ψ hz, mul_one, ← map_mul, mul_inv_cancel, map_one]
end LeviCovering
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Set
open scoped Pointwise
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Cv
open LocalHarmonicAnalysis.FlathNumberField Ch Cl
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem tb (h1 : DegreeInvariance) (h : DegreeSupermodularNorthcott) (K : Type) [Field K] [NumberField K] (N : ℕ) {S : Set (GL (Fin N) (AdeleRingProduct K))} (hS : IsCompact S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Q : ℝ) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (γ : GL (Fin N) K) (t : Fin N → ℝ) (z : GL (Fin N) (AdeleRingProduct K)), 0 ≤ Q →
      (∀ k, 1 ≤ k → k < N → pol h x k ≤ Q) → z ∈ S → (∀ i j, i ≤ j → t j ≤ t i) →
      jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) = aT t * z → ∀ i, |t i - (∑ j, t j) / N| ≤ A * (Q + 1) := by
  obtain ⟨B, hB0, hB⟩ := lip_cpt h1 (isClosedEmbedding_jG.isCompact_preimage (hS.union hS.inv))
  set dK : ℝ := Fintype.card (AutomorphicRepresentationsGL.RP K) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP K) with hdK
  have dpos : 0 < dK := by
    have a0 : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.RP K) := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP K) := Nat.cast_nonneg _
    rcases nonempty_realPlace_or_complexPlace₂ K with w | w
    · have : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.RP K) := by exact_mod_cast Fintype.card_pos_iff.2 w
      linarith
    · have : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.CP K) := by exact_mod_cast Fintype.card_pos_iff.2 w
      linarith
  let cF : ℕ → ℝ := fun k => if hk : k ≤ N then
    ∑ᶠ v : Pl K, Real.log (nuF v (1 : GL (Fin N) (Fv K v)) (columnMatrix₄ (sb K hk))) else 0
  let M0 : ℝ := ∑ k ∈ Finset.range (N + 1), |cF k|
  have hM00 : 0 ≤ M0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM0 : ∀ k, k ≤ N → |cF k| ≤ M0 := fun k hk =>
    Finset.single_le_sum (f := fun k => |cF k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  have hdeg : ∀ k (hk : k ≤ N) (t : Fin N → ℝ), deg (tG (aT t : GL (Fin N) (AdeleRingProduct K))) (standardFlagSubspace K N k) =
      dK * ∑ j : Fin k, t (Fin.castLE hk j) - cF k := by
    intro k hk t; rw [deg_aT h1 hk t]; simp only [cF, dif_pos hk, hdK]
  set a0 : ℝ := 2 * N * B + 2 * M0 with ha0
  have a00 : 0 ≤ a0 := by positivity
  refine ⟨(N + 1) * ((1 + a0) / dK) + 1, by positivity, fun Q x γ t z hQ polarization_condition hz hct e => ?_⟩
  have e' : jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) = aT t * z := e
  set A := tG (aT t : GL (Fin N) (AdeleRingProduct K)) with hA
  have hx' : AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x = A * tG z := isClosedEmbedding_jG.injective (by rw [e', map_mul, hA, jG_tG_eq_self, jG_tG_eq_self])
  have hz1 : tG z ∈ jG ⁻¹' (S ∪ S⁻¹) := Or.inl (by show jG (tG z) ∈ S; rw [jG_tG_eq_self]; exact hz)
  have hz2 : (tG z)⁻¹ ∈ jG ⁻¹' (S ∪ S⁻¹) := Or.inr (by show jG (tG z)⁻¹ ∈ S⁻¹; rw [map_inv, jG_tG_eq_self]; exact Set.inv_mem_inv.2 hz)
  have up : ∀ W, deg A W ≤ deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) W + finrank K W * B := fun W => by
    have := hB _ hz1 A W; rw [← hx'] at this; linarith
  have lo : ∀ W, deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) W - finrank K W * B ≤ deg A W := fun W => by
    have := hB _ hz2 (A * tG z) W; rw [mul_inv_cancel_right, ← hx'] at this; exact this
  set τ : ℝ := (∑ j, t j) / N with hτ
  have hsum : ∑ j, (t j - τ) = 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hτ]
    field_simp
    ring
  have hU : ∀ k (hk : k ≤ N), 1 ≤ k → ∑ j : Fin k, (t (Fin.castLE hk j) - τ) ≤ (Q + a0) / dK := by
    intro k hk h1k
    obtain ⟨W, hW, hdW⟩ := deg_rat h1 x γ (standardFlagSubspace K N k)
    rw [rk_std hk] at hW
    have a1 := up (standardFlagSubspace K N k)
    rw [hdeg k hk t, rk_std hk, hdW] at a1
    have p1 := deg_le_p h x W
    rw [hW] at p1
    have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have p2 : (adelicDegreeFunction h x).p k ≤ Q + (k : ℝ) / N * deg x ⊤ := by
      rcases lt_or_eq_of_le hk with hk' | rfl
      · have := polarization_condition k h1k hk'
        simp only [pol] at this
        linarith
      · rw [pol_top h x h1k, div_self hNr.ne', one_mul]; linarith
    obtain ⟨W', hW', hdW'⟩ := deg_rat h1 x γ (standardFlagSubspace K N N)
    rw [rk_std le_rfl] at hW'
    have a2 := lo (standardFlagSubspace K N N)
    rw [hdeg N le_rfl t, rk_std le_rfl, hdW',
      Submodule.eq_top_of_finrank_eq (hW'.trans (finrank_fin_fun K).symm)] at a2
    have e2 : ∑ j : Fin N, t (Fin.castLE le_rfl j) = ∑ j, t j := Finset.sum_congr rfl fun j _ => rfl
    rw [e2] at a2
    set lam : ℝ := (k : ℝ) / N with hlam
    have l0 : 0 ≤ lam := by positivity
    have l1 : lam ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hNr.le
    have lN : lam * N = k := by rw [hlam]; field_simp
    have kτ : (k : ℝ) * τ = lam * ∑ j, t j := by rw [hτ, hlam]; ring
    have a3 := mul_le_mul_of_nonneg_left a2 l0
    have a4 : -(lam * cF N) ≤ M0 := by
      have b1 : |lam * cF N| ≤ |cF N| := by
        rw [abs_mul, abs_of_nonneg l0]
        exact mul_le_of_le_one_left (abs_nonneg _) l1
      linarith [neg_abs_le (lam * cF N), hM0 N le_rfl]
    have a5 : cF k ≤ M0 := (le_abs_self _).trans (hM0 k hk)
    have a6 : (k : ℝ) * B ≤ N * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hB0
    have a7 : lam * (N * B) = k * B := by rw [← mul_assoc, lN]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, kτ,
      le_div_iff₀ dpos]
    linarith
  have U0 : 0 ≤ (Q + a0) / dK := by positivity
  have bd := abs_le_of_almost_antitone_of_partial_sums_le (fun i => t i - τ) 0 ((Q + a0) / dK) 0
    (fun i j hij => by have := hct i j hij; show t j - τ ≤ t i - τ + 0; linarith) hU hsum.ge
  intro i
  have b := bd i
  simp only [abs_zero, zero_add] at b
  rw [abs_of_nonneg U0] at b
  have u1 : (Q + a0) / dK ≤ (1 + a0) / dK * (Q + 1) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ dpos.le
    nlinarith [mul_nonneg a00 hQ]
  have u4 : ((N : ℝ) + 1) * ((Q + a0) / dK) ≤ ((N : ℝ) + 1) * ((1 + a0) / dK * (Q + 1)) :=
    mul_le_mul_of_nonneg_left u1 (by positivity)
  have u5 : (((N : ℝ) + 1) * ((1 + a0) / dK) + 1) * (Q + 1) = ((N : ℝ) + 1) * ((1 + a0) / dK * (Q + 1)) + (Q + 1) := by ring
  rw [u5]
  linarith
end TwistedTraceFormula.C.Cv
end
end
section
open NumberField Matrix Module Set
open scoped Pointwise
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.Cv
open LocalHarmonicAnalysis.FlathNumberField Ch Cl
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def PermutationMatrixUnit₃ (K : Type) [Field K] (σ : Equiv.Perm (Fin N)) : GL (Fin N) K :=
  ⟨Equiv.Perm.permMatrix K σ, Equiv.Perm.permMatrix K σ⁻¹, by rw [← Matrix.permMatrix_mul]; simp,
    by rw [← Matrix.permMatrix_mul]; simp⟩

theorem map_Pm_mul_aT (σ : Equiv.Perm (Fin N)) (t : Fin N → ℝ) :
    GeneralLinearGroup.map (φK K) (PermutationMatrixUnit₃ K σ) * (aT t : GL (Fin N) (AdeleRingProduct K)) =
      aT (t ∘ σ) * GeneralLinearGroup.map (φK K) (PermutationMatrixUnit₃ K σ) := by
  refine Units.ext (Matrix.ext fun a c => ?_)
  rw [Units.val_mul, Units.val_mul, aT_val, aT_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : σ a = c
  · subst h
    simp [mul_comm]
  · have : (PermutationMatrixUnit₃ K σ).val a c = 0 := by
      show Equiv.Perm.permMatrix K σ a c = 0
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, h]
    have e : (GeneralLinearGroup.map (φK K) (PermutationMatrixUnit₃ K σ)).val a c = 0 := by
      show φK K ((PermutationMatrixUnit₃ K σ).val a c) = 0
      rw [this, map_zero]
    rw [e, zero_mul, mul_zero]

theorem normOneProj_blk {I : Finset ℕ} {x : AutomorphicRepresentationsGL.GA K (Fin N)} (hx : x ∈ AdelicLevi₂ K (N := N) I) : isBlockDiagonalFor I (jG x).val := fun a c h => by
  obtain ⟨b1, b2, b3⟩ := FundamentalDomainFolding.mem_adelicLevi.1 hx
  show (((fun w => (x.1.1 w).val a c, fun w => (x.1.2 w).val a c), x.2.val a c) : AdeleRingProduct K) = 0
  rw [b3 a c h]
  simp only [fun w => b1 w a c h, fun w => b2 w a c h]
  rfl

theorem exists_compact_covering_adelicLevi (h1 : DegreeInvariance) (h : DegreeSupermodularNorthcott) (K : Type) [Field K] [NumberField K] (N : ℕ) (I : Finset ℕ) :
    ∃ (Ω : Set (AutomorphicRepresentationsGL.GA K (Fin N))) (A : ℝ), IsCompact Ω ∧ 0 ≤ A ∧ ∀ (Q : ℝ) (x : AutomorphicRepresentationsGL.GA K (Fin N)), 0 ≤ Q →
      x ∈ AdelicLevi₂ K (N := N) I → (∀ k, 1 ≤ k → k < N → pol h x k ≤ Q) →
      ∃ (γ : GL (Fin N) K) (e : ℤ) (m : Fin N → ℤ), isBlockDiagonalFor I γ.val ∧ (∀ i, |(m i : ℝ)| ≤ A * (Q + 1)) ∧ ∃ z ∈ Ω,
        sc2 K e * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) = tG (aT (fun i => (m i : ℝ)) : GL (Fin N) (AdeleRingProduct K)) * z := by
  obtain ⟨S, hS, hred⟩ := siegel_reduction_blockDiagonal K N I
  let S' : Set (GL (Fin N) (AdeleRingProduct K)) := ⋃ σ : Equiv.Perm (Fin N), (fun z => GeneralLinearGroup.map (φK K) (PermutationMatrixUnit₃ K σ) * z) '' S
  have hS' : IsCompact S' := isCompact_iUnion fun σ => hS.image (continuous_const.mul continuous_id)
  obtain ⟨A, hA0, hA⟩ := tb h1 h K N hS'
  refine ⟨jG ⁻¹' (((aT : (Fin N → ℝ) → GL (Fin N) (AdeleRingProduct K)) '' Set.pi univ fun _ => Icc 0 1) * S), A + 3,
    isClosedEmbedding_jG.isCompact_preimage (((isCompact_univ_pi fun _ => isCompact_Icc).image aT_cont).mul hS),
    by positivity, fun Q x hQ hx polarization_condition => ?_⟩
  obtain ⟨γ, t, z, hz, hγ, e⟩ := hred (jG x) (normOneProj_blk hx) (by rw [← map_inv]; exact normOneProj_blk (inv_mem hx))
  let σ : Equiv.Perm (Fin N) := Tuple.sort (fun i => -t i)
  have mono : Monotone ((fun i => -t i) ∘ σ) := Tuple.monotone_sort _
  have anti : ∀ i j, i ≤ j → (t ∘ σ) j ≤ (t ∘ σ) i := fun i j hij => by
    have := mono hij
    simp only [Function.comp] at this ⊢
    linarith
  have e' : jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ (PermutationMatrixUnit₃ K σ * γ) * x) = aT (t ∘ σ) * (GeneralLinearGroup.map (φK K) (PermutationMatrixUnit₃ K σ) * z) := by
    rw [map_mul (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _), map_mul jG, map_mul jG, adelicEmbedding_rational_eq_map, adelicEmbedding_rational_eq_map, mul_assoc, e, ← mul_assoc, map_Pm_mul_aT, mul_assoc]
  have hb := hA Q x _ (t ∘ σ) _ hQ polarization_condition (mem_iUnion.2 ⟨σ, z, hz, rfl⟩) anti e'
  have hsum : ∑ j, (t ∘ σ) j = ∑ j, t j := Equiv.sum_comp σ t
  rw [hsum] at hb
  set τ : ℝ := (∑ j, t j) / N with hτ
  have hb' : ∀ i, |t i - τ| ≤ A * (Q + 1) := fun i => by
    have := hb (σ.symm i)
    simpa using this
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set e0 : ℤ := ⌊τ / Real.log 2⌋ with he0
  have f1 : (e0 : ℝ) * Real.log 2 ≤ τ := (le_div_iff₀ l0).1 (Int.floor_le _)
  have f2 : τ < ((e0 : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ l0).1 (Int.lt_floor_add_one _)
  let m : Fin N → ℤ := fun i => ⌊t i - e0 * Real.log 2⌋
  let r : Fin N → ℝ := fun i => t i - e0 * Real.log 2 - m i
  have g1 : ∀ i, (m i : ℝ) ≤ t i - e0 * Real.log 2 := fun i => Int.floor_le _
  have g2 : ∀ i, t i - e0 * Real.log 2 < m i + 1 := fun i => Int.lt_floor_add_one _
  have hx' : AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x = tG (aT t : GL (Fin N) (AdeleRingProduct K)) * tG z :=
    isClosedEmbedding_jG.injective (by rw [map_mul, map_mul, adelicEmbedding_rational_eq_map, jG_tG_eq_self, jG_tG_eq_self]; exact e)
  refine ⟨γ, -e0, m, hγ, fun i => ?_, tG (aT r * z), ?_, ?_⟩
  · have b := abs_le.1 (hb' i)
    have f3 := g1 i
    have f4 := g2 i
    rw [abs_le]
    constructor <;> nlinarith [b.1, b.2]
  · rw [mem_preimage, jG_tG_eq_self]
    exact Set.mul_mem_mul ⟨r, fun i _ => ⟨sub_nonneg.2 (g1 i), by have := g2 i; show _ - _ ≤ (1 : ℝ); linarith⟩, rfl⟩ hz
  · have ee : (fun _ => ((-e0 : ℤ) : ℝ) * Real.log 2) + t = (fun i => (m i : ℝ)) + r := by
      funext i
      simp only [Pi.add_apply, r]
      push_cast
      ring
    have q1 : tG ((aT r : GL (Fin N) (AdeleRingProduct K)) * z) = tG (aT r : GL (Fin N) (AdeleRingProduct K)) * tG z := adelicGeneralLinearMap_mul _ _
    have q2 : ∀ a b : Fin N → ℝ, tG (aT a : GL (Fin N) (AdeleRingProduct K)) * tG (aT b : GL (Fin N) (AdeleRingProduct K)) =
        tG (aT (a + b) : GL (Fin N) (AdeleRingProduct K)) := fun a b => by rw [← adelicGeneralLinearMap_mul, aT_add]
    rw [q1, hx', sc_aT, ← mul_assoc, ← mul_assoc, q2, q2, ee]
end TwistedTraceFormula.C.Cv
end
end
