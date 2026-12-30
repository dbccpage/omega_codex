import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.BranchTransfer.BranchModule

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Tb
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {i : ℕ} {D₀ : NodeJetData Φ K s.z} (𝒥 : BranchDataOverField r i D₀)
  {ι κ M : ExponentialSizeIndexSets c.b} (p : BoxSides c.b Ax) (o : BoxSides c.b (Fin n)) (a : BoxSides c.b Ax) {e e' : BoxSides c.b c.V}
theorem eval_monomial_eq_prod_point_pow {j} (D : c.NodeFrameData j K) (s m) : D.ev s (.monomial m 1) = m.prod fun u i => D.pt s u ^ i := by simp [NodeFrameData.ev]
theorem ev_thin {j} (t) (x : ExponentBox₅ (e.e j)) (h : ∀ u, e.e j (.inr u) = 1) : (𝒥.D j).ev t (.monomial (mon x) 1) = .C (𝒥.J.ev j (.monomial (mon x) 1)) := by
  have z : ∀ u, mon x (.inr u) = 0 := fun u => Nat.lt_one_iff.1 ((x _).2.trans_eq (h u))
  rw [Cx.ev_mon (𝒥.J.ev j) (mon x) (fun i => .C (s.y i) + .X i) (fun i => mon x (.inl i)) (fun i => toC_inj (by
    rw [(𝒥.J.ev_eq j).2, ← s.eq.1]; simp)) (fun _ => rfl) z, eval_monomial_eq_prod_point_pow, Finsupp.prod_fintype _ _ fun _ => pow_zero _, prod_V]
  simp only [z, pow_zero, Finset.prod_const_one, mul_one, map_prod, map_pow, ← (𝒥.is j).2.2.1]; rfl
theorem branchMatrix_apply_eq_sum (j σ x) : (𝒥.D j).U (𝒥.ι j σ) x = ∑ σ', 𝒥.J.Λ j (c.cov.fr j x) σ σ' * 𝒥.ω j (𝒥.ι j σ') := by
  have a := congrFun ((𝒥.is j).2.2.2.2.1.fr.2 0 x trivial) (𝒥.ι j σ)
  have f : c.cov.fr j x = c.em j (c.frS j x) := (fr_eq x).trans (c.em_eq j _).symm
  have b := (𝒥.on j).2.1 0 (c.frS j x)
  rw [← f] at b
  refine MvPolynomial.C_injective Ax _ (a.symm.trans ?_)
  rw [map_sum]
  refine (Fintype.sum_of_injective _ (𝒥.ι j).injective _ _ (fun y m => ?_) fun σ' => ?_).symm
  · exact mul_eq_zero_of_left ((𝒥.is j).2.2.2.2.1.blk _ _ _ _ fun e => m (((𝒥.on j).1 _).1 (e.1 (((𝒥.on j).1 _).2 ⟨σ, rfl⟩)))) _
  · rw [map_mul]; exact congrArg (· * _) (congrFun₂ b σ σ').symm
abbrev asM (ι ν μ : ExponentialSizeIndexSets c.b) : Mat (fun _ => K) (ι.mul (ν.mul μ)) ((ι.mul ν).mul μ) := fun _ => mx _ (Equiv.prodAssoc _ _ _)
variable (ι e) in
def tb' (t : BoxSides c.b c.V) : Mat (fun _ => K) ((ι.mul (c.Gx.mul o.ix)).mul (p.ix.mul a.ix)) (((ι.mul c.β).mul e.ix).mul t.ix) := fun j y x => if y.1.1 = x.1.1.1 then
  jetMatrixRepresentation _ _ (.C ((𝒥.D j).U (𝒥.ι j y.1.2.1) x.1.1.2) * ∏ u, (𝒥.D j).pt (y.2.2 ·) u ^ (x.1.2 u + e.e j u * x.2 u : ℕ)) (y.2.1, y.1.2.2) (z0 p o j) else 0
theorem thinMap_entry {j} (h : ∀ u, e.e j (.inr u) = 1) (t) (d : c.V → ℕ) (b) (x : ExponentBox₅ (e.e j)) (q) (y : (c.Gx.mul o.ix).ι j) (z) :
    (via (jH (o.e j)) (𝒥.J.Λ j (c.cov.fr j b * c.cov.y j (.monomial (mon x) 1))) *ᵥ fun y => jetMatrixRepresentation (p.e j) _ (.C (𝒥.ω j (𝒥.ι j y.1)) * ∏ u, (𝒥.D j).pt t u ^ d u) (q, y.2) z) y =
      jetMatrixRepresentation _ _ (.C ((𝒥.D j).U (𝒥.ι j y.1) b) * ∏ u, (𝒥.D j).pt t u ^ (x u + d u : ℕ)) (q, y.2) z := by
  have f := ev_thin 𝒥 t x h
  rw [eval_monomial_eq_prod_point_pow, Finsupp.prod_fintype _ _ fun _ => pow_zero _] at f
  simp only [pow_add, Finset.prod_mul_distrib]
  rw [show ∏ u, (𝒥.D j).pt t u ^ (x u : ℕ) = _ from f, branchMatrix_apply_eq_sum, map_sum, Finset.sum_mul, map_sum, Matrix.sum_apply, map_mul, 𝒥.J.Λ_y, Matrix.mul_smul, mul_one,
    mulVec, dotProduct, sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul MvPolynomial.C, mul_mul_mul_comm, ← map_mul MvPolynomial.C, map_mul (jetMatrixRepresentation _ _) (MvPolynomial.C (_ * _)), mul_apply, sum_prod_type]
  simp only [jetRepresentation_C, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, via, Matrix.smul_apply, smul_eq_mul, mul_comm (𝒥.J.ev j _)]
  rfl
theorem le_thinMap (t : BoxSides c.b c.V) (h : ∀ᶠ j in c.UU, ∀ u, e.e j (.inr u) = 1) {x z} (v : c.bk.Val (ι := ι) (e := e) (𝒥.J.mo o) x z) :
    c.S.MatrixCarriesInto (tb' 𝒥 ι p o a e t) (c.S.cp 1 x) (c.S.cp 1 z) := by
  refine UltrafilterModuleSystem.MatrixCarriesInto.tn (c.bk.into _ _ _ v).2.1 (h.mono fun j h q' q => Submodule.subset_span
    ⟨fun y => jetMatrixRepresentation _ _ (.C (𝒥.ω j (𝒥.ι j y.1)) * ∏ u, (𝒥.D j).pt (q'.2 ·) u ^ (e.e j u * q u : ℕ)) (q'.1, y.2) (z0 p o j), funext₂ fun y x => ?_⟩)
  rw [of_apply, tb']
  beta_reduce
  split_ifs; exacts [thinMap_entry 𝒥 p o h (q'.2 ·) (fun u => e.e j u * q u) x.1.2 x.2 q'.1 y.2 (z0 p o j), rfl]
variable {p o a}
theorem le_br (q : c.S.AsymptoticMatrixCondition (xi 𝒥.D p o a ι e')) (h : ∀ᶠ j in c.UU, ∀ u, e.e j (.inr u) = 1) {x₀ x z} (u : E.Cx.Up (ι := ι) (e := e) x₀ x) (v : c.bk.Val (𝒥.J.mo o) x₀ z) :
    c.S.MatrixCarriesInto (fun j => (mx K (eb 𝒥 p o a ι j))ᵀ) (c.S.op (xi 𝒥.D p o a ι e') x) (c.S.op (asM _ _ _) (c.S.cp 1 z)) := by
  obtain ⟨-, t, q', rfl⟩ := u
  let D : Mat (fun _ => K) (((ι.mul c.β).mul e.ix).mul t.ix) (((ι.mul c.β).mul e.ix).mul t.ix) := fun j => diagonal fun x => if ∀ u, x.1.2 u + e.e j u * x.2 u < e'.e j u then 1 else 0
  have d : ∀ j, upM (ι.mul c.β) e' e (blk (fun _ => K) e t) j = upM (ι.mul c.β) e' e (blk (fun _ => K) e t) j * D j := fun j => Matrix.ext fun y x => by
    rw [mul_diagonal, upMatrix_block_apply]
    split_ifs with b b'
    exacts [(mul_one _).symm, (b' fun u => b.2 u ▸ (y.2 u).2).elim, (zero_mul _).symm, (zero_mul _).symm]
  have b := qC q' (.of_forall d)
  have qD := (b.1.of_mul (.refl _)).2
  have fD : c.S.op D (c.S.cp 1 x₀) = c.S.cp 1 x₀ := inj q' (by rw [← lw.op_mul _ _ q' qD, b.2])
  have qa : c.S.AsymptoticMatrixCondition (asM ι (c.Gx.mul o.ix) (p.ix.mul a.ix)) := quasiInvertible_of_equiv _
  have m : SmallnessTransfers₂ (((ι.mul c.β).mul e.ix).mul t.ix) (ι.mul (BranchIndex p o a)) := fun f z => cm_Nu p o a f (SmallnessTransfers₂.sim (q.mul q').sim.symm f z)
  rw [← lw.op_mul _ _ q q']
  refine Lf.canR (q.mul q') m ((((UltrafilterModuleSystem.MatrixCarriesInto.op qa _).mul (le_thinMap 𝒥 p o a t h v) (.sim qa.sim.symm)).mul (fD ▸ UltrafilterModuleSystem.MatrixCarriesInto.op qD _ :) m).congr (.of_forall fun j => ?_))
  refine Matrix.ext fun y x => ?_
  rw [mul_diagonal, permMatrix_mul_eq_submatrix, ← transpose_apply (_ * _), transpose_mul, transpose_transpose, Vl.mul_functionMatrix, transpose_apply, mul_apply]
  simp only [upMatrix_block_apply]
  split_ifs with w
  · rw [Finset.sum_eq_single (x.1.1, fun u => ⟨_, w u⟩) (fun z _ n => mul_eq_zero_of_right _ (if_neg fun k => n (Prod.ext k.1 (funext fun u => Fin.ext (k.2 u))))) (by simp),
      if_pos ⟨rfl, fun _ => rfl⟩, xi, eval_monomial_eq_prod_point_pow, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl
  · rw [mul_zero]; exact Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ (if_neg fun k => w fun u => (And.right k u).symm.trans_lt (z.2 u).2)
theorem is_eq {τ t} (h : s.IsSheetwiseShift o (true, i, 1) (M := M) τ t) : ∀ᶠ j in c.UU, IsUnit (t j) ∧ ∀ y x, t j y x =
    jm (o.e j) ((𝒥.D j).e ((c.eF j x.1.1)⁻¹ * c.eF j y.1.1) (𝒥.ι j y.2.1) (𝒥.ι j x.2.1) * τ j y.1.2 x.1.2) y.2.2 x.2.2 := h.mono fun j h => ⟨h.1, fun y x => by
  have u : IsUnit ((1 : Matrix ((c.Fx.mul M).ι j) ((c.Fx.mul M).ι j) ℂ) ⊗ₖ Sh s.z o (1 : (c.X j).S)) := isUnit_one.kronecker (sh_one o j ▸ via_unit _ (𝒥.J.unit j))
  let E := fun y x : (c.Fx.mul M).ι j => via (jH (o.e j)) ((τ j y.2 x.2 • ((𝒥.D j).e ((c.eF j x.1)⁻¹ * c.eF j y.1)).submatrix (𝒥.ι j) (𝒥.ι j)).map toC)
  have := u.mul_left_cancel (h.2.trans (one_kronecker_mul_comm_of_blocks (t := fun y x => E y.1 x.1 y.2 x.2) E (fun y x => via (jH (o.e j)) (toC (τ j y.2 x.2) •
    diagonal fun σ => if PeriodBoundGradedLattices.unitOrOne₂ (s.tr (true, i, 1) j σ) = (c.eF j x.1)⁻¹ * c.eF j y.1 then 1 else 0)) (fun _ _ => rfl) (fun y x => ?_) fun y x => ?_).symm)
  · refine (algebraMap K ℂ).injective ((congrFun₂ this y x).trans ?_)
    rw [mul_comm _ (τ j _ _)]; exact (congrFun₂ (jetMatrix_map₂ (algebraMap K ℂ) _ _) _ _).symm
  · have b : ((jm (o.e j) (τ j y.1.2 x.1.2) y.2.2 x.2.2 : K) : ℂ) = jH (o.e j) (toC (τ j y.1.2 x.1.2)) y.2.2 x.2.2 := congrFun₂ (jetMatrix_map₂ (algebraMap K ℂ) _ _) _ _
    rw [of_apply, b, via, Matrix.smul_apply, diagonal_apply, pm, mx]
    simp only [Equiv.eq_symm_apply, eq_inv_mul_iff_mul_eq, @eq_comm _ (c.eF j y.1.1)]
    split_ifs <;> simp
  · rw [sh_one, ← via_mul, ← via_mul, Matrix.smul_mul, ← (𝒥.on j).2.2, ← Matrix.mul_smul]
    congr 2; ext1; simp⟩
theorem sigmaMatrix_off_branch (τ j) (x y : ((c.Fx.mul M).mul (BranchTransferAuxiliary p o a)).ι j) (h : ¬br x.2.1 ∨ ¬br y.2.1) : sM 𝒥.D p o a (M := M) τ j x y = if x = y then 1 else 0 := by
    rw [sM, bk', ((𝒥.is j).2.2.2.2.1.idm.2 _).2.2 _ _ h]
    obtain ⟨⟨x₁, x₂⟩, x₃, x₄, x₅⟩ := x
    obtain ⟨⟨y₁, y₂⟩, y₃, y₄, y₅⟩ := y
    by_cases b : x₃ = y₃
    · subst b
      have : ¬br x₃ := h.elim id id
      by_cases d : x₁ = y₁ <;> by_cases d' : x₂ = y₂ <;> by_cases d'' : x₅ = y₅ <;> simp [one_apply, this, d, d', d'', inv_mul_eq_one, eq_comm (a := y₁)]
    · simp [b]
theorem sigmaMatrix_on_branch (τ : Mat (fun _ => PS n K) M M) (j) (y x : (((c.Fx.mul M).mul (c.Gx.mul o.ix)).mul (p.ix.mul a.ix)).ι j) :
    sM 𝒥.D p o a (M := M) (fun j _ => (τ j).map MvPolynomial.C) j (y.1.1, 𝒥.ι j y.1.2.1, (y.2.1, y.1.2.2), y.2.2) (x.1.1, 𝒥.ι j x.1.2.1, (x.2.1, x.1.2.2), x.2.2) = if y.2 = x.2 then
      jm (o.e j) ((𝒥.D j).e ((c.eF j x.1.1.1)⁻¹ * c.eF j y.1.1.1) (𝒥.ι j y.1.2.1) (𝒥.ι j x.1.2.1) * τ j y.1.1.2 x.1.1.2) y.1.2.2 x.1.2.2 else 0 := by
  rw [sM, bk', if_pos (((𝒥.on j).1 _).2 ⟨_, rfl⟩), map_apply, ← map_mul MvPolynomial.C, jetRepresentation_C]
  by_cases d : y.2.1 = x.2.1 <;> by_cases d' : y.2.2 = x.2.2 <;> simp [d, d', Prod.ext_iff]
theorem two' (T : MoveTrivialOffSmallPart) {μ ν : ExponentialSizeIndexSets c.b} (ε : ∀ j, κ.ι j ↪ ι.ι j) (E : ∀ j, (μ.mul ν).ι j ≃ κ.ι j) (B : ∀ j, ι.ι j → Prop) (hB : ∀ j x, x ∈ Set.range (ε j) ↔ B j x)
    {θ : Mat (fun _ => K) ι ι} {t : Mat (fun _ => K) μ μ} {Z z} (h : ∀ᶠ j in c.UU, card (ι.ι j) = c.d₀ * card (κ.ι j) ∧ IsUnit (t j) ∧
      (∀ y x, θ j (ε j (E j y)) (ε j (E j x)) = if y.2 = x.2 then t j y.1 x.1 else 0) ∧ ∀ x y, ¬B j x ∨ ¬B j y → θ j x y = if x = y then 1 else 0)
    (P : c.S.gr (fun j y => if B j y then 1 else 0) 1 Z = Z) {w} (e : w = c.S.op (fun j => mx K (E j)) (c.S.cp 1 z)) (L' : c.S.MatrixCarriesInto (fun j => mx K (ε j)) w Z)
    (L : c.S.MatrixCarriesInto (fun j => (mx K (ε j))ᵀ) Z w) : dist (c.S.op θ Z) Z ≤ dist (c.S.op t z) z := by
  have qa : c.S.AsymptoticMatrixCondition fun j => mx K (E j) := quasiInvertible_of_equiv E
  have qt : c.S.AsymptoticMatrixCondition t := qU (h.mono fun _ b => b.2.1)
  have d : ∀ᶠ j in c.UU, (θ j).submatrix (ε j) (ε j) = (t j ⊗ₖ (1 : Matrix (ν.ι j) _ K)).submatrix (E j).symm (E j).symm := h.mono fun j b => Matrix.ext fun y x => by
    obtain ⟨y, rfl⟩ := (E j).surjective y
    obtain ⟨x, rfl⟩ := (E j).surjective x
    simp [b.2.2.1, one_apply]
  have un : ∀ᶠ j in c.UU, IsUnit ((θ j).submatrix (ε j) (ε j)) := (d.and h).mono fun j w => w.1 ▸ (isUnit_submatrix_equiv _ _).2 (w.2.2.1.kronecker isUnit_one)
  have ib : ∀ j y, B j (ε j y) := fun j y => (hB j _).1 ⟨_, rfl⟩
  have := T _ _ _ c.S _ _ ε c.d₀ θ _ 1 Z w (fun _ _ _ _ => rfl) ((un.and h).mono fun j ⟨un, h⟩ =>
    have f := fun x (m : x ∉ Set.range (ε j)) y => And.intro (h.2.2.2 x y (.inl (mt (hB j x).2 m))) (h.2.2.2 y x (.inr (mt (hB j x).2 m)))
    ⟨h.1, unit_sub f un, fun x m => ⟨rfl, fun y => by rw [if_pos (ib j y), if_neg (mt (hB j x).2 m)]; exact one_ne_zero, f x m⟩⟩) P L' L
  rw [P, lw.gr_congr _ 0 (fun j => (1 : RenamingFamily ι) j ∘ ε j) 1 (.of_forall fun j => ⟨fun y y' => by simp [ib], rfl⟩) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl), lw.gr_zero, e,
    De.sq (qU un) qa qa (Lf.qi1 qt _) (nrE (d.mono fun j w => by rw [w, mul_functionMatrix, permMatrix_mul_eq_submatrix]; simp)), Lf.cp1 qt, (lw.op_iso _ qa).1.dist_eq, (lw.cp_iso 1).dist_eq] at this
  rw [← this]
  exact le_mul_of_one_le_left dist_nonneg (Real.one_le_sqrt.2 (Nat.one_le_cast.2 (Nat.cast_pos.1 c.d_pos)))
theorem thin (T : MoveTrivialOffSmallPart) (q : ∀ ι, c.S.AsymptoticMatrixCondition (xi 𝒥.D p o a ι e')) (h : ∀ᶠ j in c.UU, ∀ u, e.e j (.inr u) = 1) {x₀ x z τ t}
    (u : E.Cx.Up (ι := c.Fx.mul M) (e := e) x₀ x) (v : c.bk.Val (𝒥.J.mo o) x₀ z) (b : s.IsSheetwiseShift o (true, i, 1) (M := M) τ t) (f : Fam e' x) {Z} (hZ : Z = c.S.op (xi 𝒥.D p o a _ e') x) :
    dist (c.S.op (sM 𝒥.D p o a (M := M) fun j _ => (τ j).map MvPolynomial.C) Z) Z ≤ dist (c.S.op t z) z := by
  subst hZ
  have L := le_br 𝒥 (q _) h u v
  obtain ⟨P, P'⟩ := part 𝒥 ((val_xi 𝒥 q).2 x f)
  have qa : c.S.AsymptoticMatrixCondition (asM (c.Fx.mul M) (c.Gx.mul o.ix) (p.ix.mul a.ix)) := quasiInvertible_of_equiv _
  have L' := P' _ (by
    obtain ⟨-, t, q', rfl⟩ := u
    rw [(lw.law (ν := M) _ 1 1 0 1 _).1 qa, (lw.law (ν := M) _ 1 1 0 1 _).1 q', (lw.law (κ := M) 0 1 1 0 1 _).2.2.1, (lw.law (κ := M) 0 1 1 0 1 _).2.2.1, (c.bk.into _ _ _ v).2.2]) L
  refine two' T (μ := JetIndexSet M o) (ν := p.ix.mul a.ix) (eb 𝒥 p o a (c.Fx.mul M)) (fun _ => Equiv.prodAssoc _ _ _) (fun _ y => br y.2.1) (fun j x => ?_) ?_ P rfl L' L
  · exact ⟨fun ⟨y, e⟩ => (mem_εb 𝒥 p o a j _).1 ⟨y.2, congrArg Prod.snd e⟩, fun k => let ⟨y, e⟩ := (mem_εb 𝒥 p o a j _).2 k; ⟨(x.1, y), Prod.ext rfl e⟩⟩
  · refine (is_eq 𝒥 b).mono fun j b => ⟨card_Nu' p o a _ j, b.1, fun y x => (sigmaMatrix_on_branch 𝒥 τ j y x).trans ?_, fun x y m => (sigmaMatrix_off_branch 𝒥 _ j x y m).trans ?_⟩
    · rw [b.2]
    · split_ifs <;> rfl

end TranscendenceDegreeOne.E.Tb
