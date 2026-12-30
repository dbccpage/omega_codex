import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.ActionOnCochains
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.NelsonBoundAbstract
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
section
open Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.NelsonBound
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates Sum
variable {N : ℕ} (π : UnitaryContinuousRep (GC N))
def toLieAlgebraElement (W : Matrix (Fin N) (Fin N) ℂ) : (SymmetricComplexGL N).g := ⟨W, Submodule.mem_top⟩
theorem D_gen (Z Z' : (SymmetricComplexGL N).g) : D (SymmetricComplexGL N) π Z * D (SymmetricComplexGL N) π Z' - D (SymmetricComplexGL N) π Z' * D (SymmetricComplexGL N) π Z =
    D (SymmetricComplexGL N) π (toLieAlgebraElement (Z.1 * Z'.1 - Z'.1 * Z.1)) := LinearMap.ext fun v => Subtype.ext (by
  obtain ⟨D', B, h1, h2, h3⟩ := jet v.2
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, D_coe, h3]
  rw [h1 Z'.1, add_sub_add_left_eq_sub, ← map_sub]
  exact (h2 (toLieAlgebraElement _)).symm)
def rc (W : Matrix (Fin N) (Fin N) ℂ) : Sy.ιP N ⊕ Sy.ιK N → ℝ :=
  Sum.elim ((SymmetricComplexGL N).span W Submodule.mem_top).choose ((SymmetricComplexGL N).span W Submodule.mem_top).choose_spec.choose
theorem rc_spec (W : Matrix (Fin N) (Fin N) ℂ) : W = ∑ b, rc W b • (bZ b).1 := by
  rw [Fintype.sum_sum_type]
  exact ((SymmetricComplexGL N).span W Submodule.mem_top).choose_spec.choose_spec
theorem D_lin (W : Matrix (Fin N) (Fin N) ℂ) : D (SymmetricComplexGL N) π (toLieAlgebraElement W) = ∑ b, (rc W b : ℂ) • D (SymmetricComplexGL N) π (bZ b) :=
  LinearMap.ext fun v => Subtype.ext (by
    obtain ⟨D', B, h1, h2, h3⟩ := jet v.2
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, D_coe, h2]
    show D' W = _
    conv_lhs => rw [rc_spec W]
    simp [map_sum])
def fS (a : Sy.ιK N) (b b' : Sy.ιP N ⊕ Sy.ιK N) : ℂ := rc ((bZ (inr a)).1 * (bZ b).1 - (bZ b).1 * (bZ (inr a)).1) b'
theorem Cas_comm (Z : (SymmetricComplexGL N).g) : D (SymmetricComplexGL N) π Z * CasimirOnSmoothVectors (SymmetricComplexGL N) π = CasimirOnSmoothVectors (SymmetricComplexGL N) π * D (SymmetricComplexGL N) π Z := by
  have key : ∀ Y : (SymmetricComplexGL N).g, D (SymmetricComplexGL N) π Z * (D (SymmetricComplexGL N) π Y * D (SymmetricComplexGL N) π Y) - (D (SymmetricComplexGL N) π Y * D (SymmetricComplexGL N) π Y) * D (SymmetricComplexGL N) π Z =
      D (SymmetricComplexGL N) π (toLieAlgebraElement (Z.1 * Y.1 - Y.1 * Z.1)) * D (SymmetricComplexGL N) π Y + D (SymmetricComplexGL N) π Y * D (SymmetricComplexGL N) π (toLieAlgebraElement (Z.1 * Y.1 - Y.1 * Z.1)) := fun Y => by
    rw [← D_gen]; simp only [sub_mul, mul_sub, mul_assoc]; abel
  have e : D (SymmetricComplexGL N) π Z * CasimirOnSmoothVectors (SymmetricComplexGL N) π - CasimirOnSmoothVectors (SymmetricComplexGL N) π * D (SymmetricComplexGL N) π Z =
      ∑ i, (D (SymmetricComplexGL N) π (toLieAlgebraElement (Z.1 * ((SymmetricComplexGL N).Y i).1 - ((SymmetricComplexGL N).Y i).1 * Z.1)) * D (SymmetricComplexGL N) π ((SymmetricComplexGL N).Y i) +
        D (SymmetricComplexGL N) π ((SymmetricComplexGL N).Y i) * D (SymmetricComplexGL N) π (toLieAlgebraElement (Z.1 * ((SymmetricComplexGL N).Y i).1 - ((SymmetricComplexGL N).Y i).1 * Z.1))) -
      ∑ a, (D (SymmetricComplexGL N) π (toLieAlgebraElement (Z.1 * ((SymmetricComplexGL N).X a).1 - ((SymmetricComplexGL N).X a).1 * Z.1)) * D (SymmetricComplexGL N) π ((SymmetricComplexGL N).X a) +
        D (SymmetricComplexGL N) π ((SymmetricComplexGL N).X a) * D (SymmetricComplexGL N) π (toLieAlgebraElement (Z.1 * ((SymmetricComplexGL N).X a).1 - ((SymmetricComplexGL N).X a).1 * Z.1))) := by
    simp only [← key, CasimirOnSmoothVectors, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    abel
  refine sub_eq_zero.1 (e.trans (LinearMap.ext fun v => Subtype.ext ?_))
  obtain ⟨D', B, h1, h2, h3⟩ := jet v.2
  set E : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ →L[ℝ] π.E :=
    B + (ContinuousLinearMap.compL ℝ _ _ π.E D').comp (ContinuousLinearMap.mul ℝ _) with hE
  have hz : ∀ Z Z' : (SymmetricComplexGL N).g, (SymmetricComplexGL N).DL π Z ((SymmetricComplexGL N).DL π Z' v) = E Z.1 Z'.1 := fun Z Z' => by
    rw [h3]; rfl
  have := cT_commutator_eq_zero (SymmetricComplexGL N) E Z
  simp only [UnitaryBaseChange.SmoothVectorEstimates.cT] at this
  have ng : ∀ u : Matrix (Fin N) (Fin N) ℂ, Z.1 * u - u * Z.1 = -(u * Z.1 - Z.1 * u) := fun u => by abel
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_sub,
    Submodule.coe_sum, Submodule.coe_add, D_coe, hz, LinearMap.zero_apply, Submodule.coe_zero]
  simp only [toLieAlgebraElement, ng, map_neg, ContinuousLinearMap.neg_apply, ← neg_add, Finset.sum_neg_distrib]
  rw [neg_sub_neg, ← neg_sub]
  exact neg_eq_zero.2 this
def SmoothVectorOperators (τ : ℂ) : Op (fS (N := N)) τ (SmoothVectors₄ (SymmetricComplexGL N) π) where
  Z b := D (SymmetricComplexGL N) π (bZ b)
  T := τ • 1 - CasimirOnSmoothVectors (SymmetricComplexGL N) π
  skew i u v := skew _ u v
  br a b u := by
    have := congrArg (fun T => T u) (D_gen π (bZ (inr a)) (bZ b))
    rw [D_lin] at this
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply] at this
    exact eq_add_of_sub_eq' this
  comm b u := by
    have := congrArg (fun T => T u) (Cas_comm π (bZ b))
    simp only [Module.End.mul_apply] at this
    simp [this]
  cas u := by simp [CasimirOnSmoothVectors, LinearMap.sum_apply, bZ]
theorem wd_snoc {ι κ : Type} [Fintype ι] [Fintype κ] {f : κ → ι ⊕ κ → ι ⊕ κ → ℂ} {τ : ℂ} {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (O : Op f τ U) (l v) : wd O (l ++ [v]) = (∑ b, v b • O.Z b) * wd O l := by
  induction l with
  | nil => simp [wd]
  | cons u l ih => simp only [List.cons_append, wd, ih, mul_assoc]
def vc (h : Bool) (a b : Fin N) (b' : Sy.ιP N ⊕ Sy.ιK N) : ℂ :=
  (1 / 2 : ℂ) * ((rc (Eab a b) b' : ℂ) + (if h then -Complex.I else Complex.I) * (rc (Complex.I • Eab a b) b' : ℂ))
theorem hp_eq (τ : ℂ) (h : Bool) (a b : Fin N) (x : SmoothVectors₄ (SymmetricComplexGL N) π) :
    hp (DLp π) h a b x.1 = ((∑ b', vc h a b b' • (SmoothVectorOperators π τ).Z b') x).1 := by
  have e : ∀ W, DLp π W x.1 = (D (SymmetricComplexGL N) π (toLieAlgebraElement W) x).1 := fun W => rfl
  simp only [hp, e, D_lin, vc]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, SmoothVectorOperators, Finset.smul_sum,
    ← Finset.sum_add_distrib, smul_smul, ← add_smul, mul_add]
theorem fold_eq (τ : ℂ) (h : Bool) (L : List (Fin N × Fin N)) (x : SmoothVectors₄ (SymmetricComplexGL N) π) :
    L.foldr (fun p u => hp (DLp π) h p.1 p.2 u) x.1 = (wd (SmoothVectorOperators π τ) (L.reverse.map fun p => vc h p.1 p.2) x).1 := by
  induction L with
  | nil => simp [wd]
  | cons p L ih =>
    simp only [List.foldr_cons, ih, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, wd_snoc,
      Module.End.mul_apply]
    exact hp_eq π τ h _ _ _
end TwistedTraceFormula.NelsonBound
end
end
section
open Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.NelsonBound
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates Sum
section gen
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem kuga' {x} (hx : x ∈ SmoothInvariantCochains π w) :
    dd π w (ds π w x) + ds π w (dd π w x) = (w.cas : ℂ) • x - PP _ _ (CasimirOnSmoothVectors S π) x := by
  have ba : ∀ Z Z', bb π w Z * aa π w Z' = WW _ _ (w.dW Z * w.dW Z') - PP _ _ (D S π Z * D S π Z') +
      (WW _ _ (w.dW Z) * PP _ _ (D S π Z') - WW _ _ (w.dW Z') * PP _ _ (D S π Z)) := fun Z Z' => by
    simp only [aa, bb, mul_add, sub_mul, diagonalOperator_comm_rightKronecker, rightKroneckerOperator_mul, diagonalOperator_mul]; abel
  have := kuga_ring (fun i => LeftKroneckerOperator δ (SmoothVectors₄ S π) (eps ℂ i)) (fun i => LeftKroneckerOperator δ _ (eps ℂ i)ᵀ) (fun i => aa π w (S.Y i))
    (fun i => bb π w (S.Y i)) (fun a => bb π w (S.X a)) (fun a i j => S.c a i j) (fun _ _ => aE w _ _) (fun _ _ => bE w _ _)
    (fun i j => by rw [leftKroneckerOperator_mul, leftKroneckerOperator_mul, ← map_add, eps_iota]; split_ifs <;> simp [leftKroneckerOperator_one]) (fun i j => by
      simp only [bb, smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, ← dW_Y_commutator, ← D_Y_commutator]
      simp only [aa, mul_add, sub_mul, add_mul, mul_sub, diagonalOperator_comm_rightKronecker, rightKroneckerOperator_mul, diagonalOperator_mul, map_sub]; abel)
    fun _ _ _ => by rw [leftKroneckerOperator_mul, bE]
  have e : ∀ a, ∑ i, ∑ j, (S.c a i j : ℂ) • (LeftKroneckerOperator δ (SmoothVectors₄ S π) (eps ℂ i) * LeftKroneckerOperator δ _ (eps ℂ j)ᵀ) =
      LeftKroneckerOperator _ _ (dLam ((S.c a).map Complex.ofReal)) := fun a => by simp only [dLam, leftKroneckerOperator_mul, map_sum, map_smul, map_apply]
  have h := congrArg (fun T => T x) (show dd π w * ds π w + ds π w * dd π w = _ from this)
  simp only [e, LinearMap.add_apply, LinearMap.sum_apply _ _ x, Module.End.mul_apply _ _ x, X_id w hx, map_neg] at h
  refine h.trans ?_
  have : ∑ i, bb π w (S.Y i) * aa π w (S.Y i) - ∑ a, bb π w (S.X a) * aa π w (S.X a) = (w.cas : ℂ) • 1 - PP _ _ (CasimirOnSmoothVectors S π) := by
    simp only [ba, sub_self, add_zero, Finset.sum_sub_distrib, ← map_sum]
    rw [sub_sub_sub_comm, ← map_sub, ← map_sub, w.casimirEq, ← CasimirOnSmoothVectors]
    simp only [map_smul, WW_map_one₂]
  simpa [sub_eq_add_neg] using congrArg (fun T => T x) this
theorem energy {x} (hx : x ∈ SmoothInvariantCochains π w) : ((∑ p, ‖ds π w x p‖ ^ 2 + ∑ p, ‖dd π w x p‖ ^ 2 : ℝ) : ℂ) =
    ip x ((w.cas : ℂ) • x - PP _ _ (CasimirOnSmoothVectors S π) x) := by
  have := congrArg (ip x) (kuga' w hx)
  rw [map_add, ip_dd_eq_ip_ds, ip_conj_symm₂ (ds π w (dd π w x)) x, ← ip_dd_eq_ip_ds w (dd π w x), ← ip_conj_symm₂] at this
  simp only [ip_self_eq_sum_norm_sq] at this
  rw [← this]; push_cast; rfl
theorem Cs_T (τ : ℂ) {x} (hx : x ∈ SmoothInvariantCochains π w) : τ • x - PP _ _ (CasimirOnSmoothVectors S π) x ∈ SmoothInvariantCochains π w := by
  have hr : ∀ (k) (v : SmoothVectors₄ S π), CasimirOnSmoothVectors S π (smoothVectorAction S π k v) = smoothVectorAction S π k (CasimirOnSmoothVectors S π v) := fun k v =>
    Subtype.ext (Cas_rho v k)
  have hc : ∀ k, SmoothCochainAction π w k (PP _ _ (CasimirOnSmoothVectors S π) x) = PP _ _ (CasimirOnSmoothVectors S π) (SmoothCochainAction π w k x) := fun k => by
    funext p
    simp only [SmoothCochainAction, matrixTensorOperator_apply, PP_apply₂, map_sum, map_smul, hr]
  refine (mem_Cs w).2 fun k hk => ?_
  rw [map_sub, map_smul, hc, (mem_Cs w).1 hx k hk]
end gen
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
def AA (a : Sy.ιK N) : Matrix (CochainIndex N δ) (CochainIndex N δ) ℂ :=
  -(dLam (((SymmetricComplexGL N).c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ) + (1 : Matrix _ _ ℂ) ⊗ₖ w.dW ((SymmetricComplexGL N).X a))
variable {π : UnitaryContinuousRep (GC N)}
theorem Cl_Cs (τ : ℂ) {x} (hx : x ∈ SmoothInvariantCochains π w) : Cl (SmoothVectorOperators π τ) (AA w) x := fun a p => by
  have := congrFun (X_id w hx a) p
  simp only [aa, LinearMap.add_apply, leftKroneckerOperator_eq, rightKroneckerOperator_eq, PP_apply₂, matrixTensorOperator_apply, Pi.add_apply, Pi.neg_apply, Module.End.one_apply] at this
  show D (SymmetricComplexGL N) π ((SymmetricComplexGL N).X a) (x p) = _
  simp only [AA, Matrix.neg_apply, Matrix.add_apply, neg_smul, add_smul, Finset.sum_neg_distrib, Finset.sum_add_distrib, this]
  abel
theorem T_ap (τ : ℂ) (u : SmoothVectors₄ (SymmetricComplexGL N) π) : (SmoothVectorOperators π τ).T u = τ • u - CasimirOnSmoothVectors (SymmetricComplexGL N) π u := rfl
theorem pos {x} (hx : x ∈ SmoothInvariantCochains π w) (c t : CH π δ) (hc : ∀ p, c p = x p)
    (ht : ∀ p, t p = ((SmoothVectorOperators π (1 + (w.cas : ℂ))).T (x p)).1) : ‖c‖ ≤ ‖t‖ := by
  have e1 := energy w hx
  have e2 : ⟪c, t⟫_ℂ = ip x x + ip x ((w.cas : ℂ) • x - PP _ _ (CasimirOnSmoothVectors (SymmetricComplexGL N) π) x) := by
    rw [← map_add, PiLp.inner_apply, ip_eq_sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hc, ht, T_ap]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, PP_apply₂, add_smul, one_smul]
    rw [add_sub_assoc]; rfl
  have e3 : ‖c‖ ^ 2 = ∑ p, ‖x p‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun p _ => by rw [hc]; rfl
  have e4 : ‖c‖ ^ 2 ≤ (⟪c, t⟫_ℂ).re := by
    rw [e2, ← e1, ip_self_eq_sum_norm_sq, ← Complex.ofReal_add, Complex.ofReal_re, e3]
    have : 0 ≤ ∑ p, ‖ds π w x p‖ ^ 2 + ∑ p, ‖dd π w x p‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have e5 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) c t)
  by_contra hlt
  replace hlt := not_le.1 hlt
  have := norm_nonneg t
  nlinarith
end TwistedTraceFormula.NelsonBound
end
end
section
open Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.NelsonBound
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates Sum
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {π : UnitaryContinuousRep (GC N)}
theorem norm_le_sum (y : CH π δ) : ‖y‖ ≤ ∑ p, ‖y p‖ := by
  have h0 : 0 ≤ ∑ p, ‖y p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, sq (∑ p, ‖y p‖)]
  calc ∑ p, ‖y p‖ ^ 2 ≤ ∑ p, ‖y p‖ * ∑ p, ‖y p‖ := Finset.sum_le_sum fun p _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun p => ‖y p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p)) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]
theorem T_step (x : CochainIndex N δ → SmoothVectors₄ (SymmetricComplexGL N) π) (c : CH π δ) (hc : ∀ p, c p = x p) (p) :
    (c + Lap w π c) p = ((SmoothVectorOperators π (1 + (w.cas : ℂ))).T (x p)).1 := by
  rw [T_ap]
  show c p + ((w.cas : ℂ) • c p - (∑ i, (SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) ((SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) (c p)) -
    ∑ a, (SymmetricComplexGL N).DL π ((SymmetricComplexGL N).X a) ((SymmetricComplexGL N).DL π ((SymmetricComplexGL N).X a) (c p)))) = _
  rw [hc, Submodule.coe_sub, Cas_coe, Submodule.coe_smul, add_smul, one_smul, add_sub_assoc]
theorem T_iter (x : CochainIndex N δ → SmoothVectors₄ (SymmetricComplexGL N) π) (c : CH π δ) (hc : ∀ p, c p = x p) (j : ℕ) (p) :
    ((fun y => y + Lap w π y)^[j] c) p = (((SmoothVectorOperators π (1 + (w.cas : ℂ))).T ^ j) (x p)).1 := by
  induction j generalizing p with
  | zero => simpa using hc p
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply]
    exact T_step w (fun p => ((SmoothVectorOperators π (1 + (w.cas : ℂ))).T ^ j) (x p)) _ ih p
theorem smoothVectorOperators_T_pow_mem_Cs {x : CochainIndex N δ → SmoothVectors₄ (SymmetricComplexGL N) π} (hx : x ∈ SmoothInvariantCochains π w) (τ : ℂ) (j : ℕ) :
    (fun p => ((SmoothVectorOperators π τ).T ^ j) (x p)) ∈ SmoothInvariantCochains π w := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have := Cs_T w τ ih
    convert this using 1
    funext p
    simp only [pow_succ', Module.End.mul_apply, T_ap, Pi.sub_apply, Pi.smul_apply, PP_apply₂]
theorem iter_mono {x : CochainIndex N δ → SmoothVectors₄ (SymmetricComplexGL N) π} (hx : x ∈ SmoothInvariantCochains π w) (c : CH π δ) (hc : ∀ p, c p = x p) :
    Monotone fun j => ‖(fun y => y + Lap w π y)^[j] c‖ :=
  monotone_nat_of_le_succ fun j => by
    refine pos w (smoothVectorOperators_T_pow_mem_Cs w hx _ j) _ _ (T_iter w x c hc j) fun p => ?_
    have := T_iter w x c hc (j + 1) p
    simpa only [pow_succ', Module.End.mul_apply] using this
end TwistedTraceFormula.NelsonBound
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates Sum NelsonBound
theorem nelsonCochainBound_holds : ∀ N, TwistedTraceFormula.NelsonCochainBound (N := N) := by
  intro N δ _ _ w h r k
  set τ : ℂ := 1 + (w.cas : ℂ) with hτ
  set Λ : ℝ := ∑ a : Fin N, ∑ b : Fin N, ∑ b', ‖vc h a b b'‖ with hΛd
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hv : ∀ a b b', ‖vc h a b b'‖ ≤ Λ := fun a b b' =>
    ((Finset.single_le_sum (f := fun b' => ‖vc h a b b'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b')).trans
      (Finset.single_le_sum (f := fun b => ∑ b', ‖vc h a b b'‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ b))).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ∑ b', ‖vc h a b b'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
  obtain ⟨C, hC0, H⟩ := main (fS (N := N)) τ Λ hΛ k (CochainIndex N δ) (AA w)
  set n : ℝ := Nat.cast (Fintype.card (CochainIndex N δ)) with hn
  set M : ℝ := Nat.cast (Fintype.card (Fin k → Fin N)) with hM
  refine ⟨n * (M * (C * (((k : ℝ) + 1) * n))), k, fun π c hc hs => ?_⟩
  have h0 : SmC π c := hs 0 (Nat.zero_le _)
  set x : CochainIndex N δ → SmoothVectors₄ (SymmetricComplexGL N) π := fun p => ⟨c p, h0 p⟩ with hx
  have hcx : ∀ p, c p = x p := fun _ => rfl
  have hCs : x ∈ SmoothInvariantCochains π w := (mem_Co w).2 fun g hg => funext fun p => hc g hg p
  have hmono := iter_mono w hCs c hcx
  set cm := (fun y => y + Lap w π y)^[k] c with hcm
  have hSq : PowerNormSum (SmoothVectorOperators π τ) x k ≤ ((k : ℝ) + 1) * (n * ‖cm‖) := by
    have : ∀ j ∈ Finset.range (k + 1), (q fun p => ((SmoothVectorOperators π τ).T ^ j) (x p)) ≤ n * ‖cm‖ := fun j hj => by
      have h1 : ∀ p, ‖((SmoothVectorOperators π τ).T ^ j) (x p)‖ ≤ ‖cm‖ := fun p => by
        have e := T_iter w x c hcx j p
        have e2 : ‖((SmoothVectorOperators π τ).T ^ j) (x p)‖ = ‖((fun y => y + Lap w π y)^[j] c) p‖ := by rw [e]; rfl
        rw [e2]
        exact (PiLp.norm_apply_le _ p).trans (hmono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
      simpa [q, hn] using Finset.sum_le_sum (s := Finset.univ) fun p _ => h1 p
    simpa [PowerNormSum] using Finset.sum_le_sum this
  have hL : ∀ (L : List (Fin N × Fin N)), L.length = k → ∀ p,
      ‖L.foldr (fun p u => hp (DLp π) h p.1 p.2 u) (c p)‖ ≤ C * (((k : ℝ) + 1) * (n * ‖cm‖)) := fun L hl p => by
    have e := fold_eq π τ h L (x p)
    have e2 : ‖L.foldr (fun p u => hp (DLp π) h p.1 p.2 u) (c p)‖ = ‖wd (SmoothVectorOperators π τ) (L.reverse.map fun p => vc h p.1 p.2) (x p)‖ := by
      rw [show c p = (x p).1 from rfl, e]; rfl
    rw [e2]
    refine (H _ (SmoothVectorOperators π τ) x (Cl_Cs w τ hCs) _ (by simpa using hl) ?_ p).trans (mul_le_mul_of_nonneg_left hSq hC0)
    intro v hv' b
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv'
    exact hv _ _ _
  have hg : ∀ p, ‖zC π h r k c p‖ ≤ M * (C * (((k : ℝ) + 1) * (n * ‖cm‖))) := fun p => by
    show ‖gelfandInvariant₂ (DLp π) h r k (c p)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin k → Fin N) _ => hL (List.ofFn fun j : Fin k =>
      if r then (i (finRotate k j), i j) else (i j, i (finRotate k j))) (by simp) p
    simpa [hM] using this
  refine (norm_le_sum _).trans ?_
  have := Finset.sum_le_sum (s := Finset.univ) fun p _ => hg p
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  refine this.trans (le_of_eq ?_)
  rw [hn]; ring
end TwistedTraceFormula
end
end
