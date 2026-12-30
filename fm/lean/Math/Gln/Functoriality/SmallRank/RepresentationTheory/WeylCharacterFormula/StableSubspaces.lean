import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.GelfandInvariantsPrincipalSeries
section
open Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.WeylCharacterFormula₂
open UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
theorem shift_has (h : Alg ξ) (X s i j) :
    HasDerivAt (fun t : ℝ => ξ (matrixExpGL X t) i j) ((ξ (matrixExpGL X s) * dX ξ X) i j) s := by
  have e : (fun t : ℝ => ξ (matrixExpGL X t) i j) = fun t => ∑ a, ξ (matrixExpGL X s) i a * ξ (matrixExpGL X (t - s)) a j := funext fun t => by
    rw [← Matrix.mul_apply, ← map_mul, ← expG_add]; simp
  rw [e, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun a _ => (HasDerivAt.comp_sub_const (f := fun t : ℝ => ξ (matrixExpGL X t) a j) s s (by simpa using h.has X a j)).const_mul _
theorem ex_comm (A : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) : (matrixExpGL (-A) s).val * A = A * (matrixExpGL (-A) s).val := by
  open scoped Matrix.Norms.Operator in
  rw [expG_val]
  have c : Commute A ((s : ℂ) • (-A)) := ((Commute.refl A).neg_right).smul_right _
  exact c.exp_right.symm.eq
theorem Y_one (h : Alg ξ) (X t) : ξ (matrixExpGL X t) * (matrixExpGL (-dX ξ X) t).val = 1 := by
  set A := dX ξ X with hA
  have d : ∀ s i j, HasDerivAt (fun t : ℝ => (ξ (matrixExpGL X t) * (matrixExpGL (-A) t).val) i j) 0 s := fun s i j => by
    simp only [Matrix.mul_apply]
    refine (HasDerivAt.fun_sum fun k _ => (shift_has h X s i k).mul (exp_deriv (-A) s k j)).congr_deriv ?_
    simp only [Finset.sum_add_distrib]
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_neg (matrixExpGL (-A) s).val, ex_comm,
      Matrix.mul_neg, ← Matrix.mul_assoc]
    simp
  ext i j
  have c := is_const_of_deriv_eq_zero (f := fun t : ℝ => (ξ (matrixExpGL X t) * (matrixExpGL (-A) t).val) i j)
    (fun s => (d s i j).differentiableAt) (fun s => (d s i j).deriv) t 0
  simpa [expG_zero] using c
theorem ex_mul (A : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) : (matrixExpGL (-A) t).val * (matrixExpGL A t).val = 1 := by
  rw [expG_val, expG_val, ← Matrix.exp_add_of_commute _ _ ((((Commute.refl A).neg_left).smul_left _).smul_right _)]
  simp
theorem xi_exp (h : Alg ξ) (X t) : ξ (matrixExpGL X t) = (matrixExpGL (dX ξ X) t).val := by
  calc ξ (matrixExpGL X t) = ξ (matrixExpGL X t) * ((matrixExpGL (-dX ξ X) t).val * (matrixExpGL (dX ξ X) t).val) := by rw [ex_mul, mul_one]
    _ = _ := by rw [← mul_assoc, Y_one h, one_mul]
theorem exp_stab {A : Matrix (Fin d) (Fin d) ℂ} (S : Submodule ℂ (Fin d → ℂ)) (hS : ∀ u ∈ S, A *ᵥ u ∈ S) {u} (hu : u ∈ S) :
    NormedSpace.exp A *ᵥ u ∈ S := by
  open scoped Matrix.Norms.Operator in
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have t := hs.tendsto_sum_nat
  have c : Continuous fun M : Matrix (Fin d) (Fin d) ℂ => M *ᵥ u := Continuous.matrix_mulVec continuous_id continuous_const
  have t2 := (c.tendsto _).comp t
  refine S.closed_of_finiteDimensional.mem_of_tendsto t2 (.of_forall fun m => ?_)
  have pw : ∀ k, A ^ k *ᵥ u ∈ S := fun k => by
    induction k with
    | zero => simpa using hu
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hS _ ih
  simp only [Function.comp, Matrix.sum_mulVec]
  refine S.sum_mem fun k _ => ?_
  have : ((k.factorial : ℝ)⁻¹ • A ^ k) *ᵥ u = ((k.factorial : ℂ)⁻¹) • (A ^ k *ᵥ u) := by
    ext i; simp [Matrix.smul_mulVec, Complex.real_smul]
  rw [this]
  exact S.smul_mem _ (pw k)
theorem exp_sq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [Algebra ℚ A] {X : A} (h : X * X = 0) :
    NormedSpace.exp X = 1 + X := by
  have h2 : ∀ n, 2 ≤ n → X ^ n = 0 := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_two, h, zero_mul]
  have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have h3 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n)
      (∑ n ∈ Finset.range 2, ((n.factorial : ℝ)⁻¹) • X ^ n) := hasSum_sum_of_ne_finset_zero
    fun n hn => by
      have : 2 ≤ n := by
        simp only [Finset.mem_range, not_lt] at hn; exact hn
      simp [h2 n this]
  rw [this.unique h3]
  simp [Finset.sum_range_succ]
theorem stab (h : Alg ξ) (S : Submodule ℂ (Fin d → ℂ)) (hS : ∀ a b, ∀ u ∈ S, MatrixUnitDerivativeMatrix ξ a b *ᵥ u ∈ S)
    (hD : ∀ (g : GL (Fin n) ℂ) (y : Fin n → ℂ), g.val = diagonal y → ∀ u ∈ S, ξ g *ᵥ u ∈ S) (g : GL (Fin n) ℂ) :
    ∀ u ∈ S, ξ g *ᵥ u ∈ S := by
  have key := Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ g : GL (Fin n) ℂ, g.val = M → ∀ u ∈ S, ξ g *ᵥ u ∈ S) g.val
    (by simpa using (Matrix.GeneralLinearGroup.det g).ne_zero) (fun D _ g e => hD g D e) ?_ ?_
  · exact key g rfl
  · intro t g e u hu
    set X : Matrix (Fin n) (Fin n) ℂ := single t.i t.j t.c with hX
    have XX : X * X = 0 := by
      rw [hX, Matrix.single_mul_single_of_ne _ _ _ _ t.hij.symm]
    have ge : g = matrixExpGL X 1 := Units.ext (by
      rw [e, expG_val]
      open scoped Matrix.Norms.Operator in
      have := exp_sq (A := Matrix (Fin n) (Fin n) ℂ) (X := X) XX
      simp only [RCLike.ofReal_one, one_smul]
      exact Eq.trans rfl this.symm)
    rw [ge, xi_exp h, expG_val]
    simp only [RCLike.ofReal_one, one_smul]
    refine exp_stab S (fun w hw => ?_) hu
    have : dX ξ X = t.c • MatrixUnitDerivativeMatrix ξ t.i t.j := by
      have : X = t.c • single t.i t.j (1 : ℂ) := by rw [hX, Matrix.smul_single, smul_eq_mul, mul_one]
      obtain ⟨L, hL⟩ := h.lin
      rw [this, ← hL, map_smul, hL]; simp [MatrixUnitDerivativeMatrix]
    rw [this, Matrix.smul_mulVec]
    exact S.smul_mem _ (hS _ _ _ hw)
  · intro A B hA hB pA pB g e u hu
    have : g = GeneralLinearGroup.mkOfDetNeZero A hA * GeneralLinearGroup.mkOfDetNeZero B hB := Units.ext (by simpa [GeneralLinearGroup.mkOfDetNeZero] using e)
    rw [this, map_mul, ← mulVec_mulVec]
    exact pA _ rfl _ (pB _ rfl _ hu)
end UnitaryTraceFormula.WeylCharacterFormula₂
end
end
section
open Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.WeylCharacterFormula₂
open UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {v : Fin d → ℂ} {l : Fin n → ℤ}
def pr (x f : Fin n → ℤ) : ℤ := ∑ i, x i * f i
theorem pr_add_single_sub_single (x f : Fin n → ℤ) (a b : Fin n) : pr (x + Pi.single a 1 - Pi.single b 1) f = pr x f + f a - f b := by
  simp [pr, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply]
inductive Gen (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (v : Fin d → ℂ) (l : Fin n → ℤ) : (Fin d → ℂ) → (Fin n → ℤ) → Prop
  | base : Gen ξ v l v l
  | step {u x} (a b : Fin n) (hab : b < a) (hu : Gen ξ v l u x) :
      Gen ξ v l (MatrixUnitDerivativeMatrix ξ a b *ᵥ u) (x + Pi.single a 1 - Pi.single b 1)
abbrev IsBorelHighestWeightVector (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (v : Fin d → ℂ) (l : Fin n → ℤ) : Prop :=
  ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ l i) • v
theorem Gen.dg (h : Alg ξ) (hv : IsBorelHighestWeightVector ξ v l) {u x} (hg : Gen ξ v l u x) : ∀ c, MatrixUnitDerivativeMatrix ξ c c *ᵥ u = (x c : ℂ) • u := by
  induction hg with
  | base => exact fun c => Fm_diag_mulVec_highestWeightVector h hv c
  | @step u x a b hab hu ih =>
    intro c
    have g := satisfiesGlRelations_matrixUnitDerivativeMatrix h c c a b
    have ne : a ≠ b := hab.ne'
    have e : MatrixUnitDerivativeMatrix ξ c c * MatrixUnitDerivativeMatrix ξ a b = MatrixUnitDerivativeMatrix ξ a b * MatrixUnitDerivativeMatrix ξ c c + (((if c = a then 1 else 0) - (if c = b then 1 else 0) : ℂ)) • MatrixUnitDerivativeMatrix ξ a b := by
      rw [← sub_eq_iff_eq_add', g]
      by_cases f : c = a
      · subst f; simp [ne]
      · by_cases f' : c = b
        · subst f'; simp [f]
        · simp [f, f']
    rw [mulVec_mulVec, e, add_mulVec, ← mulVec_mulVec, ih, mulVec_smul, smul_mulVec, ← add_smul]
    congr 1
    simp [Pi.single_apply]
    ring
theorem inv_diag {g : GL (Fin n) ℂ} {y : Fin n → ℂ} (e : g.val = diagonal y) :
    (∀ i, y i ≠ 0) ∧ (g⁻¹).val = diagonal fun i => (y i)⁻¹ := by
  have hd : g.val.det ≠ 0 := by simpa using (Matrix.GeneralLinearGroup.det g).ne_zero
  have hy : ∀ i, y i ≠ 0 := fun i => by
    rw [e, det_diagonal] at hd
    exact (Finset.prod_ne_zero_iff.1 hd) i (Finset.mem_univ i)
  refine ⟨hy, ?_⟩
  have m : g.val * diagonal (fun i => (y i)⁻¹) = 1 := by
    rw [e, diagonal_mul_diagonal]
    simp [hy]
  calc (g⁻¹).val = (g⁻¹).val * (g.val * diagonal fun i => (y i)⁻¹) := by rw [m, mul_one]
    _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
theorem char_single (y : Fin n → ℂ) (a : Fin n) : ∏ i, y i ^ (Pi.single a (1 : ℤ) : Fin n → ℤ) i = y a := by
  rw [Finset.prod_eq_single a (fun i _ hi => by simp [hi]) (by simp)]; simp
theorem tor_F (h : Alg ξ) {g : GL (Fin n) ℂ} {y : Fin n → ℂ} (e : g.val = diagonal y) (a b : Fin n) :
    ξ g * MatrixUnitDerivativeMatrix ξ a b = (y a * (y b)⁻¹) • (MatrixUnitDerivativeMatrix ξ a b * ξ g) := by
  have c := F_conj h g a b
  obtain ⟨hy, ei⟩ := inv_diag e
  have s : ∑ c, ∑ f, (g.val c a * (g⁻¹).val b f) • MatrixUnitDerivativeMatrix ξ c f = (y a * (y b)⁻¹) • MatrixUnitDerivativeMatrix ξ a b := by
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp [e, ei]
    · intro f _ hf; simp [ei, diagonal_apply_ne _ hf.symm]
    · simp
    · intro f _ hf; simp [e, diagonal_apply_ne _ hf]
    · simp
  rw [s] at c
  have : ξ g⁻¹ * ξ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  calc ξ g * MatrixUnitDerivativeMatrix ξ a b = ξ g * MatrixUnitDerivativeMatrix ξ a b * (ξ g⁻¹ * ξ g) := by rw [this, mul_one]
    _ = _ := by rw [← mul_assoc, c, smul_mul_assoc]
theorem Gen.tor (h : Alg ξ) (hv : IsBorelHighestWeightVector ξ v l) {u x} (hg : Gen ξ v l u x) :
    ∀ (g : GL (Fin n) ℂ) (y : Fin n → ℂ), g.val = diagonal y → ξ g *ᵥ u = (∏ i, y i ^ x i) • u := by
  induction hg with
  | base =>
    intro g y e
    have := hv g (by rw [e]; exact blockTriangular_diagonal _)
    simpa [e] using this
  | @step u x a b hab hu ih =>
    intro g y e
    obtain ⟨hy, -⟩ := inv_diag e
    rw [mulVec_mulVec, tor_F h e, smul_mulVec, ← mulVec_mulVec, ih g y e, mulVec_smul, smul_smul]
    congr 1
    have : ∀ i, y i ^ ((x + Pi.single a 1 - Pi.single b 1 : Fin n → ℤ) i) =
        y i ^ x i * y i ^ (Pi.single a (1 : ℤ) : Fin n → ℤ) i * (y i ^ (Pi.single b (1 : ℤ) : Fin n → ℤ) i)⁻¹ := fun i => by
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [zpow_sub₀ (hy i), zpow_add₀ (hy i), div_eq_mul_inv]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_inv_distrib, char_single]
    ring
theorem Gen.dom {u x} (hg : Gen ξ v l u x) :
    (∀ f : Fin n → ℤ, Antitone f → pr x f ≤ pr l f) ∧ ((u = v ∧ x = l) ∨ ∀ f : Fin n → ℤ, StrictAnti f → pr x f < pr l f) := by
  induction hg with
  | base => exact ⟨fun _ _ => le_rfl, .inl ⟨rfl, rfl⟩⟩
  | @step u x a b hab hu ih =>
    refine ⟨fun f hf => ?_, .inr fun f hf => ?_⟩
    · have := hf hab.le
      have := ih.1 f hf
      rw [pr_add_single_sub_single]; omega
    · have := hf hab
      have := ih.1 f hf.antitone
      rw [pr_add_single_sub_single]; omega
def LoweringWordSpan (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (v : Fin d → ℂ) (l : Fin n → ℤ) : Submodule ℂ (Fin d → ℂ) :=
  Submodule.span ℂ {u | ∃ x, Gen ξ v l u x}
theorem mem_generated_span_of_gen {u x} (hg : Gen ξ v l u x) : u ∈ LoweringWordSpan ξ v l := Submodule.subset_span ⟨x, hg⟩
theorem mulVec_mem_GS (A : Matrix (Fin d) (Fin d) ℂ) (hA : ∀ u x, Gen ξ v l u x → A *ᵥ u ∈ LoweringWordSpan ξ v l) :
    ∀ w ∈ LoweringWordSpan ξ v l, A *ᵥ w ∈ LoweringWordSpan ξ v l := fun w hw => by
  induction hw using Submodule.span_induction with
  | mem u hu => obtain ⟨x, hx⟩ := hu; exact hA u x hx
  | zero => simp
  | add a b _ _ ha hb => rw [mulVec_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mulVec_smul]; exact Submodule.smul_mem _ _ ha
theorem Gen.all (h : Alg ξ) (hv : IsBorelHighestWeightVector ξ v l) {u x} (hg : Gen ξ v l u x) : ∀ a b, MatrixUnitDerivativeMatrix ξ a b *ᵥ u ∈ LoweringWordSpan ξ v l := by
  induction hg with
  | base =>
    intro a b
    rcases lt_trichotomy a b with e | e | e
    · rw [matrixUnitDerivativeMatrix_mulVec_eq_zero_of_lt h hv e]; exact zero_mem _
    · subst e; rw [Fm_diag_mulVec_highestWeightVector h hv a]; exact Submodule.smul_mem _ _ (mem_generated_span_of_gen .base)
    · exact mem_generated_span_of_gen (.step a b e .base)
  | @step u x c e hce hu ih =>
    intro a b
    have g := satisfiesGlRelations_matrixUnitDerivativeMatrix h a b c e
    have k : MatrixUnitDerivativeMatrix ξ a b * MatrixUnitDerivativeMatrix ξ c e = MatrixUnitDerivativeMatrix ξ c e * MatrixUnitDerivativeMatrix ξ a b + ((if b = c then MatrixUnitDerivativeMatrix ξ a e else 0) - (if a = e then MatrixUnitDerivativeMatrix ξ c b else 0)) := by
      rw [← g]; abel
    rw [mulVec_mulVec, k, add_mulVec, sub_mulVec, ← mulVec_mulVec]
    refine add_mem (mulVec_mem_GS _ (fun w z hw => mem_generated_span_of_gen (.step c e hce hw)) _ (ih a b)) (sub_mem ?_ ?_)
    · split_ifs
      · exact ih _ _
      · simp
    · split_ifs
      · exact ih _ _
      · simp
theorem GS_eq_top (h : DefiniteUnitaryGroup.IsHighestWeightRep l ξ) (hv : IsBorelHighestWeightVector ξ v l) (v0 : v ≠ 0) : LoweringWordSpan ξ v l = ⊤ := by
  have hA : Alg ξ := h.1
  refine (h.2.1.2 _ fun g => stab hA (LoweringWordSpan ξ v l) (fun a b => mulVec_mem_GS _ fun u x hx => hx.all hA hv a b) (fun g y e => ?_) g).resolve_left ?_
  · exact mulVec_mem_GS _ fun u x hx => by
      rw [hx.tor hA hv g y e]; exact Submodule.smul_mem _ _ (mem_generated_span_of_gen hx)
  · intro z
    have : v ∈ LoweringWordSpan ξ v l := mem_generated_span_of_gen .base
    rw [z] at this
    exact v0 ((Submodule.mem_bot ℂ).1 this)
theorem basis_ex (h : DefiniteUnitaryGroup.IsHighestWeightRep l ξ) : ∃ (P P' : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → Fin n → ℤ) (k0 : Fin d),
    P * P' = 1 ∧ P' * P = 1 ∧ x k0 = l ∧ (∀ k, ∀ f : Fin n → ℤ, Antitone f → pr (x k) f ≤ pr l f) ∧
    (∀ k, k ≠ k0 → ∀ f : Fin n → ℤ, StrictAnti f → pr (x k) f < pr l f) ∧
    (∀ c, MatrixUnitDerivativeMatrix ξ c c * P = P * diagonal fun k => (x k c : ℂ)) ∧
    ∀ (g : GL (Fin n) ℂ) (y : Fin n → ℂ), g.val = diagonal y → ξ g * P = P * diagonal fun k => ∏ i, y i ^ x k i := by
  have h0 := h
  obtain ⟨hA', hI, v, v0, hv⟩ := h
  have hA : Alg ξ := hA'
  have top := GS_eq_top h0 hv v0
  set T : Set (Fin d → ℂ) := {u | u ≠ 0 ∧ ∃ x, Gen ξ v l u x} with hT
  have hsp : LoweringWordSpan ξ v l ≤ Submodule.span ℂ T := Submodule.span_le.2 fun u ⟨x, hx⟩ => by
    by_cases e : u = 0
    · subst e; exact zero_mem _
    · exact Submodule.subset_span ⟨e, x, hx⟩
  have s0 : LinearIndepOn ℂ id ({v} : Set (Fin d → ℂ)) := (linearIndepOn_singleton_iff ℂ).2 v0
  obtain ⟨B, hBT, hvB, hTB, hli⟩ := exists_linearIndepOn_id_extension (t := T) s0 (by
    rintro _ rfl; exact ⟨v0, l, .base⟩)
  have hsB : ⊤ ≤ Submodule.span ℂ (Set.range fun i : B => id i.1) := by
    rw [← top]
    refine hsp.trans (Submodule.span_le.2 fun u hu => ?_)
    have := hTB hu
    simpa using this
  let b0 : Basis B ℂ (Fin d → ℂ) := Basis.mk hli hsB
  let e : B ≃ Fin d := b0.indexEquiv (Pi.basisFun ℂ (Fin d))
  let b : Basis (Fin d) ℂ (Fin d → ℂ) := b0.reindex e
  have hb : ∀ k, b k = (e.symm k).1 := fun k => by simp [b, b0, Basis.reindex_apply, Basis.mk_apply]
  have hg : ∀ k, ∃ x, Gen ξ v l (b k) x := fun k => by
    rw [hb]; exact (hBT (e.symm k).2).2
  choose x hx using hg
  let k0 := e ⟨v, hvB rfl⟩
  have hk0 : b k0 = v := by rw [hb]; simp [k0]
  let P := (Pi.basisFun ℂ (Fin d)).toMatrix b
  let P' := b.toMatrix (Pi.basisFun ℂ (Fin d))
  have hP : ∀ i k, P i k = b k i := fun i k => by simp [P, Basis.toMatrix_apply]
  have col : ∀ (M : Matrix (Fin d) (Fin d) ℂ) i k, (M * P) i k = (M *ᵥ b k) i := fun M i k => by
    simp [Matrix.mul_apply, mulVec, dotProduct, hP]
  refine ⟨P, P', x, k0, Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _, ?_, fun k => (hx k).dom.1, ?_, ?_, ?_⟩
  · have d1 := fun c => (hx k0).dg hA hv c
    funext c
    have d2 := Fm_diag_mulVec_highestWeightVector hA hv c
    rw [hk0] at d1
    have := (d1 c).symm.trans d2
    have z : (((x k0 c : ℂ) - (l c : ℂ))) • v = 0 := by rw [sub_smul, this, sub_self]
    have := (smul_eq_zero.1 z).resolve_right v0
    exact_mod_cast sub_eq_zero.1 this
  · intro k hk f hf
    rcases (hx k).dom.2 with ⟨a, -⟩ | a
    · exact absurd (b.injective (a.trans hk0.symm)) hk
    · exact a f hf
  · intro c
    ext i k
    rw [col, (hx k).dg hA hv c, mul_diagonal, hP]; simp [mul_comm]
  · intro g y eg
    ext i k
    rw [col, (hx k).tor hA hv g y eg, mul_diagonal, hP]; simp [mul_comm]
end UnitaryTraceFormula.WeylCharacterFormula₂
end
end
section
open Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.WeylCharacterFormula₂
variable {n : ℕ}
abbrev R (n : ℕ) := AddMonoidAlgebra ℂ (Fin n → ℤ)
def mon (μ : Fin n → ℤ) : R n := AddMonoidAlgebra.single μ 1
theorem mon_mul (μ ν : Fin n → ℤ) : mon μ * mon ν = mon (μ + ν) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]
theorem mon_zero : mon (0 : Fin n → ℤ) = 1 := rfl
theorem mon_prod {α : Type} (S : Finset α) (f : α → Fin n → ℤ) : ∏ p ∈ S, mon (f p) = mon (∑ p ∈ S, f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mon_zero]
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, mon_mul]
theorem mon_pow (μ : Fin n → ℤ) (k : ℕ) : mon μ ^ k = mon (k • μ) := by
  induction k with
  | zero => simp [mon_zero]
  | succ k ih => rw [pow_succ, ih, mon_mul, succ_nsmul]
def mult (φ : (Fin n → ℤ) → ℂ) : R n →ₗ[ℂ] R n :=
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap ∘ₗ (Finsupp.lsum ℂ fun μ => φ μ • Finsupp.lsingle μ) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
theorem mult_single (φ : (Fin n → ℤ) → ℂ) (μ c) : mult φ (AddMonoidAlgebra.single μ c) = φ μ • AddMonoidAlgebra.single μ c := by
  ext ν
  simp [mult, Finsupp.single_apply]
theorem coeff_mult (φ : (Fin n → ℤ) → ℂ) (f : R n) (μ) : (mult φ f).coeff μ = φ μ * f.coeff μ := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, mul_add]
  | single ν c =>
    rw [mult_single]
    by_cases e : ν = μ
    · subst e; simp
    · simp [e]
def D (i : Fin n) : R n →ₗ[ℂ] R n := mult fun μ => (μ i : ℂ)
theorem D_mon (i : Fin n) (μ) : D i (mon μ) = (μ i : ℂ) • mon μ := mult_single _ _ _
theorem D_mul (i : Fin n) (f g : R n) : D i (f * g) = D i f * g + f * D i g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]; ring
  | single μ a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]; ring
    | single ν b =>
      simp only [D, mult_single, AddMonoidAlgebra.single_mul_single, smul_mul_assoc, mul_smul_comm, ← add_smul]
      congr 1
      simp
theorem D_prod {α : Type} [DecidableEq α] (i : Fin n) (S : Finset α) (f : α → R n) :
    D i (∏ p ∈ S, f p) = ∑ p ∈ S, D i (f p) * ∏ q ∈ S.erase p, f q := by
  induction S using Finset.induction_on with
  | empty => simp [← mon_zero, D_mon]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, D_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, add_comm,
      add_comm (D i (f a) * _)]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have : a ≠ p := fun e => ha (e ▸ hp)
    rw [Finset.erase_insert_of_ne this, Finset.prod_insert (fun m => ha (Finset.mem_of_mem_erase m))]
    ring
def Q : R n →ₗ[ℂ] R n := ∑ i, D i ∘ₗ D i
theorem Q_ap (f : R n) : Q f = ∑ i, D i (D i f) := by simp [Q]
theorem coeff_Q (f : R n) (μ) : (Q f).coeff μ = (∑ i, (μ i : ℂ) ^ 2) * f.coeff μ := by
  have : ∀ g : R n, (∑ i, D i (D i g)).coeff μ = ∑ i, (D i (D i g)).coeff μ := fun g => by
    exact map_sum (Finsupp.applyAddHom μ |>.comp (AddMonoidAlgebra.coeffAddEquiv (R := ℂ) (M := Fin n → ℤ)).toAddMonoidHom) _ _
  rw [Q_ap, this, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [D, coeff_mult]; ring
theorem Q_mul (f g : R n) : Q (f * g) = Q f * g + (2 : R n) * ∑ i, D i f * D i g + f * Q g := by
  simp only [Q_ap, D_mul, map_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
def weylAlternant (L : Fin n → ℤ) : R n := ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) • mon (L ∘ σ)
theorem weylAlternant_comp_perm (L : Fin n → ℤ) (τ : Equiv.Perm (Fin n)) : weylAlternant (L ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) • weylAlternant L := by
  simp only [weylAlternant, Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have : ((Equiv.Perm.sign σ : ℤ) : ℂ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) := by
    rw [Equiv.Perm.sign_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with e | e <;> simp [e]
  simp only [Equiv.coe_mulLeft, this, Function.comp_assoc, Equiv.Perm.coe_mul]
theorem Q_mon (μ : Fin n → ℤ) : Q (mon μ) = (∑ i, (μ i : ℂ) ^ 2) • mon μ := by
  simp only [Q_ap, D_mon, map_smul, smul_smul, ← Finset.sum_smul, sq]
theorem laplacian_weylAlternant (L : Fin n → ℤ) : Q (weylAlternant L) = (∑ i, (L i : ℂ) ^ 2) • weylAlternant L := by
  simp only [weylAlternant, map_sum, map_smul, Q_mon, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_comm, show (∑ i, (((L ∘ σ) i : ℤ) : ℂ) ^ 2) = ∑ i, (L i : ℂ) ^ 2 from Equiv.sum_comp σ fun i => (L i : ℂ) ^ 2]
def ee (a : Fin n) : R n := mon (Pi.single a 1)
def IncreasingPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
def VandermondeProduct (n : ℕ) : R n := ∏ p ∈ IncreasingPairs n, (ee p.1 - ee p.2)
def rh (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - (i : ℕ)
theorem alt_val : weylAlternant (fun i : Fin n => ((i : ℕ) : ℤ)) = (vandermonde (ee (n := n))).det := by
  rw [← det_transpose, det_apply']
  simp only [weylAlternant, transpose_apply, vandermonde_apply, ee, mon_pow, mon_prod]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have : (fun i : Fin n => ((i : ℕ) : ℤ)) ∘ σ = ∑ i, ((σ i : Fin n) : ℕ) • (Pi.single i 1 : Fin n → ℤ) := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this, Int.cast_smul_eq_zsmul ℂ, zsmul_eq_mul]
theorem alt_prod : ∃ ε : ℂ, ε ≠ 0 ∧ weylAlternant (rh n) = ε • VandermondeProduct n := by
  have e : rh n = (fun i : Fin n => ((i : ℕ) : ℤ)) ∘ Fin.revPerm := funext fun i => by
    have := i.2
    simp only [rh, Function.comp, Fin.revPerm_apply, Fin.val_rev]
    omega
  have e2 : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((ee j : R n) - ee i) = (-1) ^ (IncreasingPairs n).card * VandermondeProduct n := by
    have h1 : ∀ i : Fin n, Finset.Ioi i = Finset.univ.filter fun j => i < j := fun i => by ext; simp
    have h2 : (-1 : R n) ^ (IncreasingPairs n).card * VandermondeProduct n = ∏ p ∈ IncreasingPairs n, ((ee p.2 : R n) - ee p.1) := by
      rw [VandermondeProduct, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ => by ring
    rw [h2, IncreasingPairs, Finset.prod_filter, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => by rw [h1, Finset.prod_filter]
  refine ⟨((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : ℂ) * (-1) ^ (IncreasingPairs n).card, ?_, ?_⟩
  · refine mul_ne_zero ?_ (pow_ne_zero _ (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with e | e <;> simp [e]
  · rw [e, weylAlternant_comp_perm, alt_val, det_vandermonde, e2, mul_smul]
    congr 1
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
theorem sum_split {M : Type} [AddCommMonoid M] (F : Fin n → Fin n → M) :
    ∑ a, ∑ b, F a b = ∑ a, F a a + ∑ p ∈ IncreasingPairs n, (F p.1 p.2 + F p.2 p.1) := by
  have h1 : ∀ a b, F a b = (if a = b then F a a else 0) + (if a < b then F a b else 0) + (if b < a then F a b else 0) := fun a b => by
    rcases lt_trichotomy a b with e | e | e
    · simp [e, e.ne, e.not_gt]
    · subst e; simp
    · simp [e, e.ne', e.not_gt]
  have h2 : ∀ G : Fin n × Fin n → M, ∑ p ∈ IncreasingPairs n, G p = ∑ a, ∑ b, if a < b then G (a, b) else 0 := fun G => by
    rw [IncreasingPairs, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_add_distrib, h2, h2, Finset.sum_comm (f := fun a b => if a < b then F b a else 0)]
  calc ∑ a, ∑ b, F a b = ∑ a, ∑ b, ((if a = b then F a a else 0) + (if a < b then F a b else 0) + (if b < a then F a b else 0)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [add_assoc]
end UnitaryTraceFormula.WeylCharacterFormula₂
end
end
section
open Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.WeylCharacterFormula₂
open UnitaryBaseChange.Wt
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix (Fin n) (Fin n) (Matrix ι ι ℂ)} {x : ι → Fin n → ℤ}
def tau (x : ι → Fin n → ℤ) : Matrix ι ι ℂ →ₗ[ℂ] R n where
  toFun M := ∑ k, M k k • mon (x k)
  map_add' M N := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c M := by simp [mul_smul, Finset.smul_sum]
theorem tau_ap (M : Matrix ι ι ℂ) : tau x M = ∑ k, M k k • mon (x k) := rfl
theorem supp (hE : SatisfiesGlRelations E) (hd : ∀ c, E c c = diagonal fun k => (x k c : ℂ)) (a b k l) (h : E a b k l ≠ 0) :
    x k + Pi.single b 1 = x l + Pi.single a 1 := by
  funext c
  have e1 : (E c c * E a b) k l = x k c * E a b k l := by rw [hd c, diagonal_mul]
  have e2 : (E a b * E c c) k l = E a b k l * x l c := by rw [hd c, mul_diagonal]
  have g : (E c c * E a b - E a b * E c c) k l = ((if c = a then E c b else 0) - (if c = b then E a c else 0)) k l := by
    rw [hE c c a b]
  have s : ∀ (p : Prop) [Decidable p] (A : Matrix ι ι ℂ), (if p then A else 0) k l = if p then A k l else 0 := by
    intro p _ A; split_ifs <;> simp
  rw [Matrix.sub_apply, Matrix.sub_apply, e1, e2, s, s] at g
  have key : ((x k c : ℂ) - (x l c : ℂ) - ((if c = a then (1 : ℂ) else 0) - (if c = b then (1 : ℂ) else 0))) * E a b k l = 0 := by
    by_cases f : c = a
    · subst f
      by_cases f' : c = b
      · subst f'; simp only [if_true] at g ⊢; linear_combination g
      · simp only [if_true, if_neg f'] at g ⊢; linear_combination g
    · by_cases f' : c = b
      · subst f'; simp only [if_true, if_neg f] at g ⊢; linear_combination g
      · simp only [if_neg f, if_neg f'] at g ⊢; linear_combination g
  have k2 := (mul_eq_zero.1 key).resolve_right h
  simp only [Pi.add_apply, Pi.single_apply]
  have : (((x k c + if c = b then 1 else 0 : ℤ) : ℂ)) = ((x l c + if c = a then 1 else 0 : ℤ) : ℂ) := by
    push_cast; linear_combination k2
  exact_mod_cast this
theorem cyc (hE : SatisfiesGlRelations E) (hd : ∀ c, E c c = diagonal fun k => (x k c : ℂ)) (a b) (M : Matrix ι ι ℂ) :
    ee b * tau x (E a b * M) = ee a * tau x (M * E a b) := by
  simp only [tau_ap, Finset.mul_sum, mul_smul_comm, Matrix.mul_apply, ee, mon_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases z : E a b k l = 0
  · simp [z]
  · rw [add_comm (Pi.single b 1), add_comm (Pi.single a 1), supp hE hd a b k l z, mul_comm]
theorem D_tau (hd : ∀ c, E c c = diagonal fun k => (x k c : ℂ)) (i) (M : Matrix ι ι ℂ) : D i (tau x M) = tau x (E i i * M) := by
  simp only [tau_ap, map_sum, map_smul, D_mon, hd i, diagonal_mul, smul_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]
theorem deriv_coordinate_monomial (a b : Fin n) : D a (ee b) = (if a = b then (1 : ℂ) else 0) • ee b := by
  rw [ee, D_mon]
  congr 1
  by_cases e : a = b
  · subst e; simp
  · simp [Pi.single_apply, e]
theorem sum_deriv_coordinate_monomial_mul (g : Fin n → R n) (b : Fin n) : ∑ a, D a (ee b) * g a = ee b * g b := by
  simp only [deriv_coordinate_monomial, ite_smul, one_smul, zero_smul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem vandermonde_mul_character_eigen (hE : SatisfiesGlRelations E) (hd : ∀ c, E c c = diagonal fun k => (x k c : ℂ)) (cc s κ : ℂ)
    (hC : ∑ a, ∑ b, E a b * E b a = cc • 1) (hS : ∑ a, E a a = s • 1) (hΔ : Q (VandermondeProduct n) = κ • VandermondeProduct n) :
    Q (VandermondeProduct n * tau x 1) = (κ + cc + ((n : ℂ) - 1) * s) • (VandermondeProduct n * tau x 1) := by
  set χ := tau x 1 with hχ
  set g : Fin n → R n := fun a => D a χ with hgd
  have hg : ∀ a, g a = tau x (E a a) := fun a => by rw [hgd]; simp only [hχ, D_tau hd, mul_one]
  set X : Fin n → Fin n → R n := fun a b => tau x (E a b * E b a) with hXd
  have hQ : Q χ = ∑ a, X a a := by
    rw [Q_ap]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hg a
    rw [hgd] at this
    simp only [] at this
    rw [this, D_tau hd]
  have hX : ∀ a b, X a b - X b a = g a - g b := fun a b => by
    have := hE a b b a
    simp only [if_true] at this
    simp only [hXd, hg, ← map_sub, this]
  have hc : ∀ a b, ee b * X a b = ee a * X b a := fun a b => cyc hE hd a b (E b a)
  have hCχ : cc • χ = ∑ a, X a a + ∑ p ∈ IncreasingPairs n, (X p.1 p.2 + X p.2 p.1) := by
    rw [← sum_split X, hχ, ← map_smul, ← hC]
    simp only [hXd, map_sum]
  have hsum : ∑ a, g a = s • χ := by
    simp only [hg, hχ, ← map_sum, hS, map_smul]
  have hp : ∑ p ∈ IncreasingPairs n, (g p.1 + g p.2) = ((n : ℂ) - 1) • ∑ a, g a := by
    have := sum_split fun a _ : Fin n => g a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at this
    rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ] at this
    rw [sub_smul, one_smul, this]; abel
  set Pp : Fin n × Fin n → R n := fun p => ∏ q ∈ (IncreasingPairs n).erase p, ((ee q.1 : R n) - ee q.2) with hPd
  have hPp : ∀ p ∈ IncreasingPairs n, ((ee p.1 : R n) - ee p.2) * Pp p = VandermondeProduct n := fun p hp =>
    Finset.mul_prod_erase _ (fun q : Fin n × Fin n => (ee q.1 : R n) - ee q.2) hp
  have T1 : ∑ a, D a (VandermondeProduct n) * g a = ∑ p ∈ IncreasingPairs n, Pp p * (ee p.1 * g p.1 - ee p.2 * g p.2) := by
    simp only [VandermondeProduct, D_prod, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← sum_deriv_coordinate_monomial_mul g p.1, ← sum_deriv_coordinate_monomial_mul g p.2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sub]; ring
  have T2 : VandermondeProduct n * ∑ p ∈ IncreasingPairs n, (X p.1 p.2 + X p.2 p.1) = ∑ p ∈ IncreasingPairs n, Pp p * ((ee p.1 + ee p.2) * (g p.1 - g p.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← hPp p hp]
    linear_combination Pp p * ((-2) * hc p.1 p.2 + (ee p.1 + ee p.2) * hX p.1 p.2)
  have T3 : ∑ p ∈ IncreasingPairs n, Pp p * (((ee p.1 : R n) - ee p.2) * (g p.1 + g p.2)) = VandermondeProduct n * ∑ p ∈ IncreasingPairs n, (g p.1 + g p.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← hPp p hp]; ring
  have T4 : (2 : R n) * ∑ a, D a (VandermondeProduct n) * g a - VandermondeProduct n * ∑ p ∈ IncreasingPairs n, (X p.1 p.2 + X p.2 p.1) = VandermondeProduct n * ∑ p ∈ IncreasingPairs n, (g p.1 + g p.2) := by
    rw [T1, T2, ← T3, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hp' : VandermondeProduct n * ∑ p ∈ IncreasingPairs n, (g p.1 + g p.2) = (((n : ℂ) - 1) * s) • (VandermondeProduct n * χ) := by
    rw [hp, hsum, smul_smul, mul_smul_comm]
  have hQ' : Q χ = cc • χ - ∑ p ∈ IncreasingPairs n, (X p.1 p.2 + X p.2 p.1) := by rw [hQ, hCχ]; abel
  rw [Q_mul, hΔ, hQ']
  simp only [add_smul, smul_mul_assoc, mul_sub, mul_smul_comm]
  linear_combination T4 + hp'
end UnitaryTraceFormula.WeylCharacterFormula₂
end
end
section
open Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.WeylCharacterFormula₂
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → Fin n → ℤ} {l : Fin n → ℤ} {k0 : ι}
theorem coeff_sum {α : Type} (S : Finset α) (f : α → R n) (ν) : (∑ a ∈ S, f a).coeff ν = ∑ a ∈ S, (f a).coeff ν :=
  map_sum (Finsupp.applyAddHom ν |>.comp (AddMonoidAlgebra.coeffAddEquiv (R := ℂ) (M := Fin n → ℤ)).toAddMonoidHom) _ _
theorem coeff_mon (μ ν : Fin n → ℤ) : (mon μ).coeff ν = if μ = ν then 1 else 0 := by
  simp [mon, Finsupp.single_apply]
abbrev sg (σ : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
theorem perm_sign_ne_zero (σ : Equiv.Perm (Fin n)) : sg σ ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [sg, e]
theorem perm_sign_map_mul (σ τ : Equiv.Perm (Fin n)) : sg (σ * τ) = sg σ * sg τ := by simp [sg, Equiv.Perm.sign_mul]
theorem sign_mul_self_eq_one₂ (σ : Equiv.Perm (Fin n)) : sg σ * sg σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [sg, e]
def pe (τ : Equiv.Perm (Fin n)) : (Fin n → ℤ) ≃+ (Fin n → ℤ) where
  toFun μ := μ ∘ τ
  invFun μ := μ ∘ τ.symm
  left_inv μ := by funext i; simp
  right_inv μ := by funext i; simp
  map_add' _ _ := rfl
def act (τ : Equiv.Perm (Fin n)) : R n ≃ₐ[ℂ] R n := AddMonoidAlgebra.domCongr ℂ ℂ (pe τ)
theorem coeff_act (τ : Equiv.Perm (Fin n)) (f : R n) (ν) : (act τ f).coeff ν = f.coeff (ν ∘ τ.symm) :=
  AddMonoidAlgebra.coeff_domCongr _ _ ν
theorem act_mon (τ : Equiv.Perm (Fin n)) (μ) : act τ (mon μ) = mon (μ ∘ τ) := by
  ext ν
  rw [coeff_act, coeff_mon, coeff_mon]
  have : μ = ν ∘ τ.symm ↔ μ ∘ τ = ν := ⟨fun e => by funext i; simp [e], fun e => by funext i; simp [← e]⟩
  simp only [this]
theorem perm_act_weylAlternant (τ : Equiv.Perm (Fin n)) (L : Fin n → ℤ) : act τ (weylAlternant L) = sg τ • weylAlternant L := by
  simp only [weylAlternant, map_sum, map_smul, act_mon, Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  have : sg σ = sg τ * sg (σ * τ) := by rw [perm_sign_map_mul, mul_comm (sg σ), ← mul_assoc, sign_mul_self_eq_one₂, one_mul]
  simp only [Equiv.coe_mulRight, Function.comp_assoc, Equiv.Perm.coe_mul]
  rw [show ((Equiv.Perm.sign σ : ℤ) : ℂ) = _ from this]
def chi (x : ι → Fin n → ℤ) : R n := ∑ k, mon (x k)
structure IsWeightSystem (x : ι → Fin n → ℤ) (l : Fin n → ℤ) (k0 : ι) : Prop where
  inv : ∀ τ : Equiv.Perm (Fin n), act τ (chi x) = chi x
  top : x k0 = l
  dom : ∀ k, ∀ f : Fin n → ℤ, Antitone f → pr (x k) f ≤ pr l f
  str : ∀ k, k ≠ k0 → ∀ f : Fin n → ℤ, StrictAnti f → pr (x k) f < pr l f
theorem pairing_add_left₄ (a b f : Fin n → ℤ) : pr (a + b) f = pr a f + pr b f := by
  simp [pr, add_mul, Finset.sum_add_distrib]
theorem pairing_sub_left₂ (a b f : Fin n → ℤ) : pr (a - b) f = pr a f - pr b f := by
  simp [pr, sub_mul, Finset.sum_sub_distrib]
theorem pairing_sub_right₂ (a f g : Fin n → ℤ) : pr a (f - g) = pr a f - pr a g := by
  simp [pr, mul_sub, Finset.sum_sub_distrib]
theorem pr_comp_perm_le_of_antitone {L f : Fin n → ℤ} (hL : Antitone L) (hf : Antitone f) (σ : Equiv.Perm (Fin n)) : pr (L ∘ σ) f ≤ pr L f :=
  (hL.monovary hf).sum_comp_perm_mul_le_sum_mul
theorem pairing_comp_perm (L f : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : pr (L ∘ σ) (f ∘ σ) = pr L f :=
  Equiv.sum_comp σ fun i => L i * f i
theorem strictAnti_rh : StrictAnti (rh n) := fun i j h => by
  have : (i : ℕ) < j := h
  simp only [rh]; omega
theorem rho_injective : Function.Injective (rh n) := strictAnti_rh.injective
theorem l_anti (W : IsWeightSystem x l k0) : Antitone l := by
  refine antitone_iff_forall_lt.2 fun i j hij => ?_
  set τ := Equiv.swap i j with hτ
  have c1 : (act τ (chi x)).coeff (l ∘ τ) ≠ 0 := by
    simp only [chi, map_sum, act_mon, coeff_sum, coeff_mon]
    rw [Finset.sum_boole]
    have : k0 ∈ Finset.univ.filter fun k => x k ∘ τ = l ∘ τ := by simp [W.top]
    exact_mod_cast (Finset.card_pos.2 ⟨k0, this⟩).ne'
  rw [W.inv, chi, coeff_sum] at c1
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero c1
  have hk' : x k = l ∘ τ := by
    rw [coeff_mon] at hk
    by_contra e
    simp [e] at hk
  have d := W.dom k (fun c => if c ≤ i then 1 else 0) (fun a b hab => by
    by_cases h2 : b ≤ i
    · simp [h2, hab.trans h2]
    · simp only [if_neg h2]; split_ifs <;> simp)
  rw [hk', ← sub_nonneg, ← pairing_sub_left₂, pr, Finset.sum_eq_single i] at d
  · simp [hτ] at d
    omega
  · intro c _ hc
    by_cases e : c ≤ i
    · have : c ≠ j := fun f => absurd (f ▸ e) (not_le.2 hij)
      simp [hτ, Equiv.swap_apply_of_ne_of_ne hc this]
    · simp [e]
  · simp
theorem uniq {L M : Fin n → ℤ} (hL : StrictAnti L) (hM : StrictAnti M) (hd : ∀ f, Antitone f → pr M f ≤ pr L f)
    (hn : ∑ i, M i ^ 2 = ∑ i, L i ^ 2) : M = L := by
  have key : ∀ g : Fin n → ℤ, Antitone g → (∀ i j, g i - g j ≤ 2) → pr (L - M) g = 0 := fun g hg h2 => by
    have a := hd g hg
    have an : Antitone ((L + M) - g) := antitone_iff_forall_lt.2 fun i j hij => by
      have := hL hij
      have := hM hij
      have := h2 i j
      simp only [Pi.sub_apply, Pi.add_apply]; omega
    have b := hd _ an
    rw [pairing_sub_right₂, pairing_sub_right₂] at b
    have c : pr (L - M) (L + M) = 0 := by
      have : ∀ i, (L - M) i * (L + M) i = L i ^ 2 - M i ^ 2 := fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring
      simp only [pr, this, Finset.sum_sub_distrib, hn, sub_self]
    rw [pairing_sub_left₂] at c
    rw [pairing_sub_left₂]
    omega
  funext i
  have s1 := key (fun c => if c ≤ i then 1 else 0) (fun a b hab => by
    by_cases h2 : b ≤ i
    · simp [h2, hab.trans h2]
    · simp only [if_neg h2]; split_ifs <;> simp) (fun a b => by split_ifs <;> simp)
  have s2 := key (fun c => if c < i then 1 else 0) (fun a b hab => by
    by_cases h2 : b < i
    · simp [h2, hab.trans_lt h2]
    · simp only [if_neg h2]; split_ifs <;> simp) (fun a b => by split_ifs <;> simp)
  have s3 := pairing_sub_right₂ (L - M) (fun c => if c ≤ i then 1 else 0) (fun c => if c < i then 1 else 0)
  rw [s1, s2, pr, Finset.sum_eq_single i] at s3
  · simp at s3; omega
  · intro c _ hc
    simp only [Pi.sub_apply]
    rcases lt_or_gt_of_ne hc with e | e
    · simp [e, e.le]
    · simp [e.not_gt, e.not_ge]
  · simp
def DenominatorMulCharacter (x : ι → Fin n → ℤ) : R n := weylAlternant (rh n) * chi x
theorem coeff_YY_eq_sum (x : ι → Fin n → ℤ) (ν) : (DenominatorMulCharacter x).coeff ν = ∑ σ : Equiv.Perm (Fin n), ∑ k, if rh n ∘ σ + x k = ν then sg σ else 0 := by
  rw [DenominatorMulCharacter, weylAlternant, chi, Finset.sum_mul]
  simp only [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum, mon_mul, coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_mon]
  simp
theorem coeff_YY_comp_perm (W : IsWeightSystem x l k0) (τ : Equiv.Perm (Fin n)) (ν) : (DenominatorMulCharacter x).coeff (ν ∘ τ.symm) = sg τ * (DenominatorMulCharacter x).coeff ν := by
  rw [← coeff_act, DenominatorMulCharacter, map_mul, perm_act_weylAlternant, W.inv, smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
theorem pr_le_of_coeff_YY_ne_zero (W : IsWeightSystem x l k0) {ν} (h : (DenominatorMulCharacter x).coeff ν ≠ 0) (f : Fin n → ℤ) (hf : Antitone f) : pr ν f ≤ pr (rh n + l) f := by
  rw [coeff_YY_eq_sum] at h
  obtain ⟨σ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have e : rh n ∘ σ + x k = ν := by
    by_contra e
    simp [e] at h
  rw [← e, pairing_add_left₄, pairing_add_left₄]
  have := pr_comp_perm_le_of_antitone (strictAnti_rh (n := n)).antitone hf σ
  have := W.dom k f hf
  omega
theorem coeff_YY_rh_add_eq_one (W : IsWeightSystem x l k0) : (DenominatorMulCharacter x).coeff (rh n + l) = 1 := by
  rw [coeff_YY_eq_sum, Finset.sum_eq_single 1, Finset.sum_eq_single k0]
  · simp [W.top, sg]
  · intro k _ hk
    rw [if_neg]
    intro e
    have a := congrArg (fun z => pr z (rh n)) e
    simp only [pairing_add_left₄] at a
    have := pr_comp_perm_le_of_antitone (strictAnti_rh (n := n)).antitone (strictAnti_rh (n := n)).antitone 1
    have := W.str k hk _ (strictAnti_rh (n := n))
    omega
  · simp
  · intro σ _ hσ
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    intro e
    have a := congrArg (fun z => pr z (rh n)) e
    simp only [pairing_add_left₄] at a
    have b := pr_comp_perm_le_of_antitone (strictAnti_rh (n := n)).antitone (strictAnti_rh (n := n)).antitone σ
    have c := W.dom k _ (strictAnti_rh (n := n)).antitone
    have k0e : k = k0 := by
      by_contra f
      have := W.str k f _ (strictAnti_rh (n := n))
      omega
    subst k0e
    rw [W.top] at e
    have e2 : rh n ∘ σ = rh n := add_right_cancel e
    exact hσ (Equiv.ext fun i => rho_injective (congrFun e2 i))
  · simp
end UnitaryTraceFormula.WeylCharacterFormula₂
end
end
section
open Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.WeylCharacterFormula₂
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → Fin n → ℤ} {l : Fin n → ℤ} {k0 : ι}
theorem coeff_weylAlternant (L : Fin n → ℤ) (ν) : (weylAlternant L).coeff ν = ∑ σ : Equiv.Perm (Fin n), if L ∘ σ = ν then sg σ else 0 := by
  rw [weylAlternant, coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_mon]
  simp
theorem sort_ex {ν : Fin n → ℤ} (h : Function.Injective ν) : ∃ τ : Equiv.Perm (Fin n), StrictAnti (ν ∘ τ) := by
  refine ⟨Tuple.sort (-ν), ?_⟩
  have m := Tuple.monotone_sort (-ν)
  have : Antitone (ν ∘ Tuple.sort (-ν)) := fun a b hab => by
    have := m hab
    simpa using this
  exact this.strictAnti_of_injective (h.comp (Equiv.injective _))
theorem denominatorMulCharacter_eq_weylAlternant (W : IsWeightSystem x l k0) (κ : ℂ) (hQ : Q (DenominatorMulCharacter x) = κ • DenominatorMulCharacter x) : DenominatorMulCharacter x = weylAlternant (rh n + l) := by
  set Λ := rh n + l with hΛ
  have hLa : StrictAnti Λ := fun i j h => by
    have := strictAnti_rh h
    have := l_anti W h.le
    simp only [hΛ, Pi.add_apply]; omega
  have eig : ∀ ν, (∑ i, (ν i : ℂ) ^ 2) * (DenominatorMulCharacter x).coeff ν = κ * (DenominatorMulCharacter x).coeff ν := fun ν => by
    rw [← coeff_Q, hQ, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  have top : (DenominatorMulCharacter x).coeff Λ = 1 := coeff_YY_rh_add_eq_one W
  have hκ : κ = ∑ i, (Λ i : ℂ) ^ 2 := by
    have := eig Λ
    rw [top, mul_one, mul_one] at this
    exact this.symm
  have hsupp : ∀ ν, (DenominatorMulCharacter x).coeff ν ≠ 0 → ∃ σ : Equiv.Perm (Fin n), ν = Λ ∘ σ := fun ν h => by
    have hin : Function.Injective ν := by
      intro i j e
      by_contra f
      have a := coeff_YY_comp_perm W (Equiv.swap i j) ν
      have : ν ∘ (Equiv.swap i j).symm = ν := by
        funext c
        simp only [Function.comp, Equiv.symm_swap]
        by_cases c1 : c = i
        · subst c1; simp [e]
        · by_cases c2 : c = j
          · subst c2; simp [e]
          · rw [Equiv.swap_apply_of_ne_of_ne c1 c2]
      rw [this, sg, Equiv.Perm.sign_swap f] at a
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at a
      exact h (self_eq_neg.1 a)
    obtain ⟨τ, hτ⟩ := sort_ex hin
    have hc : (DenominatorMulCharacter x).coeff (ν ∘ τ) ≠ 0 := by
      have a := coeff_YY_comp_perm W τ.symm ν
      rw [Equiv.symm_symm] at a
      rw [a]
      exact mul_ne_zero (perm_sign_ne_zero _) h
    have hn : ∑ i, (ν ∘ τ) i ^ 2 = ∑ i, Λ i ^ 2 := by
      have a := eig (ν ∘ τ)
      have b : (∑ i, (((ν ∘ τ) i : ℤ) : ℂ) ^ 2) = ∑ i, (Λ i : ℂ) ^ 2 := by
        rw [← hκ]; exact mul_right_cancel₀ hc a
      exact_mod_cast b
    have := uniq hLa hτ (pr_le_of_coeff_YY_ne_zero W hc) hn
    refine ⟨τ.symm, ?_⟩
    rw [← this]
    funext i; simp
  have hval : ∀ σ : Equiv.Perm (Fin n), (DenominatorMulCharacter x).coeff (Λ ∘ σ) = sg σ := fun σ => by
    have a := coeff_YY_comp_perm W σ.symm Λ
    rw [Equiv.symm_symm, top, mul_one] at a
    rw [a]
    simp [sg, Equiv.Perm.sign_symm]
  ext ν
  by_cases e : ∃ σ : Equiv.Perm (Fin n), ν = Λ ∘ σ
  · obtain ⟨σ, rfl⟩ := e
    rw [hval, coeff_weylAlternant, Finset.sum_eq_single σ]
    · simp
    · intro ρ _ hρ
      rw [if_neg]
      intro f
      exact hρ (Equiv.ext fun i => hLa.injective (congrFun f i))
    · simp
  · have a : (DenominatorMulCharacter x).coeff ν = 0 := by
      by_contra f
      exact e (hsupp ν f)
    rw [a, coeff_weylAlternant, Finset.sum_eq_zero]
    intro ρ _
    rw [if_neg]
    exact fun f => e ⟨ρ, f.symm⟩
def chr (y : Fin n → ℂˣ) : Multiplicative (Fin n → ℤ) →* ℂ where
  toFun μ := ∏ i, (y i : ℂ) ^ (Multiplicative.toAdd μ i)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (y i).ne_zero _ _
def ev (y : Fin n → ℂˣ) : R n →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) (chr y)
theorem ev_mon (y : Fin n → ℂˣ) (μ : Fin n → ℤ) : ev y (mon μ) = ∏ i, (y i : ℂ) ^ μ i := by
  simp [ev, mon, AddMonoidAlgebra.lift_single, chr]
theorem eval_weylAlternant_eq_det (y : Fin n → ℂˣ) (L : Fin n → ℤ) : ev y (weylAlternant L) = (Matrix.of fun i j : Fin n => (y j : ℂ) ^ L i).det := by
  rw [det_apply']
  simp only [weylAlternant, map_sum, map_smul, ev_mon, smul_eq_mul, Function.comp, of_apply]
theorem ev_act (y : Fin n → ℂˣ) (τ : Equiv.Perm (Fin n)) (f : R n) : ev y (act τ f) = ev (y ∘ τ.symm) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single μ c =>
    have : (AddMonoidAlgebra.single μ c : R n) = c • mon μ := by simp [mon, AddMonoidAlgebra.smul_single]
    rw [this, map_smul, map_smul, map_smul, act_mon, ev_mon, ev_mon]
    congr 1
    rw [← Equiv.prod_comp τ fun i => (((y ∘ τ.symm) i : ℂˣ) : ℂ) ^ μ i]
    simp
theorem chr_inj : Function.Injective fun (μ : Fin n → ℤ) => (fun y : Fin n → ℂˣ => chr y (Multiplicative.ofAdd μ)) := by
  intro μ ν e
  funext i
  have a := congrFun e (Function.update 1 i (Units.mk0 2 two_ne_zero))
  have s : ∀ w : Fin n → ℤ, chr (Function.update (1 : Fin n → ℂˣ) i (Units.mk0 2 two_ne_zero)) (Multiplicative.ofAdd w) = (2 : ℂ) ^ w i := fun w => by
    simp only [chr, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [Function.update_of_ne hj]
    · simp
  simp only [s] at a
  have b := congrArg norm a
  simp only [norm_zpow, Complex.norm_ofNat] at b
  exact zpow_right_injective₀ (by norm_num) (by norm_num) b
theorem ev_inj (f : R n) (h : ∀ y, ev y f = 0) : f = 0 := by
  have li := (linearIndependent_monoidHom (Fin n → ℂˣ) ℂ)
  let c : (Fin n → ℤ) → ((Fin n → ℂˣ) →* ℂ) := fun μ =>
    { toFun := fun y => chr y (Multiplicative.ofAdd μ)
      map_one' := by simp [chr]
      map_mul' := fun a b => by
        simp only [chr, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, Units.val_mul, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => mul_zpow _ _ _ }
  have ci : Function.Injective c := fun μ ν e => chr_inj (by
    funext y
    exact DFunLike.congr_fun e y)
  have l2 := li.comp c ci
  have z := linearIndependent_iff'.1 l2 f.coeff.support (fun μ => f.coeff μ) (by
    funext y
    have := h y
    rw [ev, AddMonoidAlgebra.lift_apply, Finsupp.sum] at this
    simpa [c, Finset.sum_apply] using this)
  ext μ
  by_cases m : μ ∈ f.coeff.support
  · simpa using z μ m
  · simpa using m
end UnitaryTraceFormula.WeylCharacterFormula₂
end
end
section
open Matrix Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.WeylCharacterFormula₂
open UnitaryBaseChange.Wt
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {l : Fin n → ℤ}
def pm (τ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = τ j then 1 else 0
theorem permMatrix_mul_permMatrix (σ τ : Equiv.Perm (Fin n)) : pm σ * pm τ = pm (σ * τ) := by
  ext i j
  simp only [pm, Matrix.mul_apply, of_apply, Equiv.Perm.coe_mul, Function.comp]
  rw [Finset.sum_eq_single (τ j)]
  · simp only [if_true, mul_one]; congr
  · intro k _ hk; simp [hk]
  · simp
theorem pm_one : pm (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j
  simp only [pm, of_apply, Equiv.Perm.coe_one, id, Matrix.one_apply]
  congr
def pg (τ : Equiv.Perm (Fin n)) : GL (Fin n) ℂ :=
  ⟨pm τ, pm τ⁻¹, by rw [permMatrix_mul_permMatrix, mul_inv_cancel, pm_one], by rw [permMatrix_mul_permMatrix, inv_mul_cancel, pm_one]⟩
theorem permMatrix_mul_diagonal₂ (τ : Equiv.Perm (Fin n)) (z : Fin n → ℂ) : pm τ * diagonal (z ∘ τ) = diagonal z * pm τ := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [pm, of_apply, Function.comp]
  by_cases e : i = τ j
  · subst e; simp
  · simp [e]
def dg (y : Fin n → ℂˣ) : GL (Fin n) ℂ :=
  ⟨diagonal fun i => (y i : ℂ), diagonal fun i => ((y i)⁻¹ : ℂˣ), by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩
theorem tr_perm (y : Fin n → ℂˣ) (τ : Equiv.Perm (Fin n)) : (ξ (dg (y ∘ τ))).trace = (ξ (dg y)).trace := by
  have e : pg τ * dg (y ∘ τ) = dg y * pg τ := Units.ext (permMatrix_mul_diagonal₂ τ fun i => (y i : ℂ))
  have e2 : dg (y ∘ τ) = (pg τ)⁻¹ * dg y * pg τ := by rw [mul_assoc, ← e]; group
  have m : ξ (pg τ) * ξ (pg τ)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [e2, map_mul, map_mul, Matrix.trace_mul_cycle, m, one_mul]
theorem main_det (h : DefiniteUnitaryGroup.IsHighestWeightRep l ξ) (g : GL (Fin n) ℂ) (y : Fin n → ℂ) (eg : g.val = diagonal y) :
    (ξ g).trace * (Matrix.of fun i j : Fin n => y j ^ rh n i).det = (Matrix.of fun i j : Fin n => y j ^ (rh n + l) i).det := by
  obtain ⟨P, P', x, k0, h1, h2, htop, hdom, hstr, hdg, hto⟩ := basis_ex h
  have hA : Alg ξ := h.1
  have tr : ∀ u : Fin n → ℂˣ, (ξ (dg u)).trace = ev u (chi x) := fun u => by
    have a := hto (dg u) (fun i => (u i : ℂ)) rfl
    calc (ξ (dg u)).trace = (ξ (dg u) * (P * P')).trace := by rw [h1, mul_one]
      _ = ((P * diagonal fun k => ∏ i, (u i : ℂ) ^ x k i) * P').trace := by rw [← mul_assoc, a]
      _ = (P' * P * diagonal fun k => ∏ i, (u i : ℂ) ^ x k i).trace := by
        rw [Matrix.trace_mul_comm, mul_assoc]
      _ = ev u (chi x) := by
        rw [h2, one_mul, Matrix.trace_diagonal]
        simp only [chi, map_sum, ev_mon]
  have W : IsWeightSystem x l k0 := by
    refine ⟨fun τ => ?_, htop, hdom, hstr⟩
    refine sub_eq_zero.1 (ev_inj _ fun u => ?_)
    rw [map_sub, ev_act, ← tr, ← tr, tr_perm, sub_self]
  let E : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ) := Matrix.of fun a b => P' * MatrixUnitDerivativeMatrix ξ a b * P
  have hmul : ∀ A B : Matrix (Fin d) (Fin d) ℂ, (P' * A * P) * (P' * B * P) = P' * (A * B) * P := fun A B => by
    calc (P' * A * P) * (P' * B * P) = P' * A * (P * P') * B * P := by simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one]; simp only [mul_assoc]
  have hE : SatisfiesGlRelations E := fun a b c e => by
    simp only [E, of_apply, hmul]
    rw [← sub_mul, ← mul_sub, satisfiesGlRelations_matrixUnitDerivativeMatrix hA a b c e]
    split_ifs <;> simp [mul_sub, sub_mul]
  have hd : ∀ c, E c c = diagonal fun k => (x k c : ℂ) := fun c => by
    simp only [E, of_apply]
    rw [mul_assoc, hdg c, ← mul_assoc, h2, one_mul]
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, ∑ a, ∑ b, MatrixUnitDerivativeMatrix ξ a b * MatrixUnitDerivativeMatrix ξ b a = cc • 1 := ⟨_, by
    have := val_self h 2
    simpa [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply] using this⟩
  obtain ⟨s, hs⟩ : ∃ s : ℂ, ∑ a, MatrixUnitDerivativeMatrix ξ a a = s • 1 := ⟨_, by
    have := val_self h 1
    simpa [Matrix.trace, Matrix.diag] using this⟩
  have hC : ∑ a, ∑ b, E a b * E b a = cc • 1 := by
    simp only [E, of_apply, hmul, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hcc, mul_smul_comm, smul_mul_assoc, mul_one, h2]
  have hS : ∑ a, E a a = s • 1 := by
    simp only [E, of_apply, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hs, mul_smul_comm, smul_mul_assoc, mul_one, h2]
  obtain ⟨ε, ε0, hε⟩ := alt_prod (n := n)
  have hΔ : Q (VandermondeProduct n) = (∑ i, (rh n i : ℂ) ^ 2) • VandermondeProduct n := by
    have := laplacian_weylAlternant (rh n)
    rw [hε, map_smul, smul_comm] at this
    exact smul_right_injective _ ε0 this
  have e0 := vandermonde_mul_character_eigen hE hd cc s _ hC hS hΔ
  have ct : tau x 1 = chi x := by simp [tau_ap, chi]
  rw [ct] at e0
  have hY : DenominatorMulCharacter x = ε • (VandermondeProduct n * chi x) := by rw [DenominatorMulCharacter, hε, smul_mul_assoc]
  have hQ : Q (DenominatorMulCharacter x) = ((∑ i, (rh n i : ℂ) ^ 2) + cc + ((n : ℂ) - 1) * s) • DenominatorMulCharacter x := by
    rw [hY, map_smul, e0, smul_comm]
  have key := denominatorMulCharacter_eq_weylAlternant W _ hQ
  obtain ⟨hy, -⟩ := inv_diag eg
  let u : Fin n → ℂˣ := fun i => Units.mk0 (y i) (hy i)
  have hu : dg u = g := Units.ext (by rw [eg]; rfl)
  have := congrArg (ev u) key
  rw [DenominatorMulCharacter, map_mul, eval_weylAlternant_eq_det, eval_weylAlternant_eq_det, ← tr, hu] at this
  rw [mul_comm]
  exact this
end UnitaryTraceFormula.WeylCharacterFormula₂
end
end
