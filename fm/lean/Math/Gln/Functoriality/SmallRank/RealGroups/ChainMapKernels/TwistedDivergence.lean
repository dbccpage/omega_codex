import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.VectorField
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Gln.Functoriality.SmallRank.RealGroups.PrincipalSeries.FiniteVectors
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {N : ℕ}
namespace ChainKernelIdentities
theorem smooth_wordRightDeriv {φ : GC N → ℂ} (h : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (l : List (Sy.ιP N ⊕ Sy.ιK N)) : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (dRw l φ) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih.smooth_rightLieDerivative _
theorem cs_dRw {φ : GC N → ℂ} (c : HasCompactSupport φ) (l : List (Sy.ιP N ⊕ Sy.ιK N)) : HasCompactSupport (dRw l φ) := by
  induction l with
  | nil => exact c
  | cons a l ih => exact cs_R ih _
theorem norm_wordRightDeriv_le_derivativeSupNorm {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) {r : ℕ} {l : List (Sy.ιP N ⊕ Sy.ιK N)}
    (hl : l.length ≤ r) (x : GC N) : ‖dRw l φ x‖ ≤ DerivativeSupNorm r φ := by
  let v : List (Sy.ιP N ⊕ Sy.ιK N) → ℝ := fun l => ⨆ x, ‖dRw l φ x‖
  let u : List (Sy.ιP N ⊕ Sy.ιK N) → ℝ := fun l => ⨆ (_ : l.length ≤ r), v l
  have b1 : BddAbove (Set.range fun x => ‖dRw l φ x‖) := by
    obtain ⟨C, hC⟩ := (cs_dRw hc l).exists_bound_of_continuous (smooth_wordRightDeriv hs l).cont
    exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  have s1 : ‖dRw l φ x‖ ≤ v l := le_ciSup b1 x
  have s2 : v l ≤ u l := le_ciSup (f := fun _ : l.length ≤ r => v l) (Set.finite_range _).bddAbove hl
  have b3 : BddAbove (Set.range u) := by
    have fin := (List.finite_length_le (Sy.ιP N ⊕ Sy.ιK N) r).image v
    refine ((fin.insert 0).bddAbove).mono ?_
    rintro _ ⟨l', rfl⟩
    by_cases h : l'.length ≤ r
    · exact Or.inr ⟨l', h, (ciSup_pos (f := fun _ => v l') h).symm⟩
    · have : IsEmpty (l'.length ≤ r) := ⟨h⟩
      exact Or.inl (Real.iSup_of_isEmpty _)
  exact s1.trans (s2.trans (le_ciSup b3 l))
theorem derivativeSupNorm_entry_le {X Y : Type} [Fintype X] [Fintype Y] (r : ℕ) (k : GC N → Matrix X Y ℂ) (P : X) (Q : Y) :
    DerivativeSupNorm r (fun x => k x P Q) ≤ CnK r k :=
  (le_ciSup (f := fun Q => DerivativeSupNorm r fun x => k x P Q) (Set.finite_range _).bddAbove Q).trans
    (le_ciSup (f := fun P => ⨆ Q, DerivativeSupNorm r fun x => k x P Q) (Set.finite_range _).bddAbove P)
theorem derivativeSupNorm_nonneg (r : ℕ) (φ : GC N → ℂ) : 0 ≤ DerivativeSupNorm r φ :=
  Real.iSup_nonneg fun l => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun x => norm_nonneg _
theorem kernelDerivativeSupNorm_nonneg {X Y : Type} (r : ℕ) (k : GC N → Matrix X Y ℂ) : 0 ≤ CnK r k :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => derivativeSupNorm_nonneg r _
theorem Cn_le_of_norm_dRw_le {φ : GC N → ℂ} {r : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ l : List (Sy.ιP N ⊕ Sy.ιK N), l.length ≤ r → ∀ x, ‖dRw l φ x‖ ≤ B) :
    DerivativeSupNorm r φ ≤ B := Real.iSup_le (fun l => Real.iSup_le (fun hl => Real.iSup_le (h l hl) hB) hB) hB
theorem dRw_lin {T : Type} [Fintype T] (c : T → ℂ) {f : T → GC N → ℂ} (hf : ∀ t, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (f t)) (g : GC N)
    (l : List (Sy.ιP N ⊕ Sy.ιK N)) : dRw l (fun y => ∑ t, c t * f t (g * y)) = fun x => ∑ t, c t * dRw l (f t) (g * x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext x
    show rightLieDerivative₂ (SymmetricComplexGL N).toLG (bZ a) (dRw l _) x = ∑ t, c t * rightLieDerivative₂ (SymmetricComplexGL N).toLG (bZ a) (dRw l (f t)) (g * x)
    rw [ih]
    have : ∀ t, HasDerivAt (fun s => dRw l (f t) (g * (x * (SymmetricComplexGL N).ex (bZ a) s))) (rightLieDerivative₂ (SymmetricComplexGL N).toLG (bZ a) (dRw l (f t)) (g * x)) 0 :=
      fun t => by simpa [mul_assoc] using (smooth_wordRightDeriv (hf t) l).hR (bZ a) (g * x)
    exact (HasDerivAt.fun_sum fun t _ => (this t).const_mul (c t)).deriv
theorem ball_J {R : ℝ} {y : GC N} (h : memExpEntryBall R (AntidiagonalPermGL N * y)) : memExpEntryBall R y := fun a b => by
  constructor
  · have := (h (Fin.revPerm a) b).1
    rw [Units.val_mul, J_mul] at this
    simpa using this
  · have := (h a (Fin.revPerm b)).2
    rw [_root_.mul_inv_rev, twistElement_inv, Units.val_mul, mul_J] at this
    simpa using this
theorem ball_mono {R R' : ℝ} (h : R ≤ R') {y : GC N} (b : memExpEntryBall R y) : memExpEntryBall R' y := fun a c =>
  ⟨(b a c).1.trans (Real.exp_le_exp.2 h), (b a c).2.trans (Real.exp_le_exp.2 h)⟩
variable {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem psi_ne {h : GC N → CochainMatrix N δ} {y : GC N} (hp : psi w h y ≠ 0) : h (AntidiagonalPermGL N * y) ≠ 0 := fun h0 => hp (by simp [psi, cj, h0])
theorem vectorFieldComponent_eq_sum (h : GC N → CochainMatrix N δ) (j : Sy.ιP N) (x : GC N) :
    cj w h j x = ∑ p : CochainIndex N δ × CochainIndex N δ, (sI w * e1 j : CochainMatrix N δ) p.2 p.1 * h x p.1 p.2 := by
  rw [cj, ← mul_assoc, Fintype.sum_prod_type_right]
  simp only [trace, diag, mul_apply]
def co (P Q : Fin N) (p : CochainIndex N δ × CochainIndex N δ) : ℂ := -∑ j, ((SymmetricComplexGL N).Y j).1 P Q * (sI w * e1 j : CochainMatrix N δ) p.2 p.1
theorem psi_lc (h : GC N → CochainMatrix N δ) (y : GC N) (P Q : Fin N) :
    psi w h y P Q = ∑ p, co w P Q p * h (AntidiagonalPermGL N * y) p.1 p.2 := by
  simp only [co, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm, psi, Matrix.neg_apply, Matrix.sum_apply]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  simp only [Matrix.smul_apply, smul_eq_mul, vectorFieldComponent_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
theorem smooth_kernelVectorField {h : GC N → CochainMatrix N δ} (hk : SmK h) : SmK (psi w h) := fun P Q => by
  have : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun y => psi w h y P Q := by
    simp only [psi_lc]
    exact IsLocallySmoothRestriction.sum _ fun p => (smooth_const_lieGroup _).mul ((smE hk p.1 p.2).shL _)
  exact this
theorem psi_bd {h : GC N → CochainMatrix N δ} (hk : Ker w h) {r : ℕ} {l : List (Sy.ιP N ⊕ Sy.ιK N)} (hl : l.length ≤ r) (P Q : Fin N) (x : GC N) :
    ‖dRw l (fun y => psi w h y P Q) x‖ ≤ (∑ p, ‖co w P Q p‖) * CnK r h := by
  simp only [psi_lc]
  rw [dRw_lin (fun p => co w P Q p) (f := fun p y => h y p.1 p.2) (fun p => smE hk.sm p.1 p.2), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (norm_wordRightDeriv_le_derivativeSupNorm (smE hk.sm p.1 p.2) (hk.cs.comp_left (g := fun m : CochainMatrix N δ => m p.1 p.2) rfl) hl _).trans (derivativeSupNorm_entry_le r h p.1 p.2)
end ChainKernelIdentities
open ChainKernelIdentities
theorem nullHomotopicDivergenceLocalForm_holds : NullHomotopicDivergenceLocalForm (N := N) := by
  intro δ _ _ w r
  obtain ⟨C0, hC0, hle⟩ : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ P Q, ∑ p, ‖co w P Q p‖ ≤ C0 :=
    ⟨∑ P, ∑ Q, ∑ p, ‖co w P Q p‖, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun P Q =>
      (Finset.single_le_sum (f := fun Q => ∑ p, ‖co w P Q p‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ Q)).trans
        (Finset.single_le_sum (f := fun P => ∑ Q, ∑ p, ‖co w P Q p‖) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ P))⟩
  refine ⟨1 + C0, fun R h hR hk hd hb => ⟨psi w h, ⟨smooth_kernelVectorField w hk.sm, psi_val w h, fun g hg _ y => psi_eqv w hk hg y,
    fun y _ hy => ?_, ?_⟩, main_eq w hk hd⟩⟩
  · exact ball_mono (by nlinarith) (ball_J (hb _ (psi_ne w hy)))
  · have hK := kernelDerivativeSupNorm_nonneg r h
    have hB : 0 ≤ (1 + C0) * Real.exp ((1 + C0) * R) * CnK r h := by positivity
    have hB' : C0 * CnK r h ≤ (1 + C0) * Real.exp ((1 + C0) * R) * CnK r h := by
      have e1 : 1 ≤ Real.exp ((1 + C0) * R) := Real.one_le_exp (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ hK
      nlinarith
    refine Real.iSup_le (fun P => Real.iSup_le (fun Q => Cn_le_of_norm_dRw_le hB fun l hl x => ?_) hB) hB
    exact (psi_bd w hk hl P Q x).trans ((mul_le_mul_of_nonneg_right (hle P Q) hK).trans hB')
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ComplexConstantTerm
open UnitaryBaseChange
variable {N : ℕ}
abbrev Mx (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
def StrictBlockUpperMatrix (I : Finset ℕ) (u : Pn N I → ℂ) : Mx N := of fun a b => if h : bk I a < bk I b then u ⟨(a, b), h⟩ else 0
theorem radicalUnipotent_eq_one_add (I : Finset ℕ) (u : Pn N I → ℂ) : nU I u = 1 + StrictBlockUpperMatrix I u := rfl
def co (I : Finset ℕ) (X : Mx N) : Pn N I → ℂ := fun p => X p.1.1 p.1.2
def SU (I : Finset ℕ) (X : Mx N) : Prop := ∀ a b, ¬ bk I a < bk I b → X a b = 0
theorem SU_Bm_holds (I : Finset ℕ) (u : Pn N I → ℂ) : SU I (StrictBlockUpperMatrix I u) := fun a b h => by simp [StrictBlockUpperMatrix, h]
theorem coord_strictBlockUpperMatrix (I : Finset ℕ) (u : Pn N I → ℂ) : co I (StrictBlockUpperMatrix I u) = u := by
  funext p; obtain ⟨⟨a, b⟩, h⟩ := p
  have h' : bk I a < bk I b := h
  simp [co, StrictBlockUpperMatrix, h']
theorem Bm_co_eq_self {I : Finset ℕ} {X : Mx N} (h : SU I X) : StrictBlockUpperMatrix I (co I X) = X := by
  ext a b
  by_cases c : bk I a < bk I b
  · simp [co, StrictBlockUpperMatrix, c]
  · simp [StrictBlockUpperMatrix, c, h a b c]
theorem strictBlockUpperMatrix_add (I : Finset ℕ) (u v : Pn N I → ℂ) : StrictBlockUpperMatrix I (u + v) = StrictBlockUpperMatrix I u + StrictBlockUpperMatrix I v := by
  ext a b; by_cases c : bk I a < bk I b <;> simp [StrictBlockUpperMatrix, c]
theorem Bm_real_smul (I : Finset ℕ) (t : ℝ) (u : Pn N I → ℂ) : StrictBlockUpperMatrix I (t • u) = t • StrictBlockUpperMatrix I u := by
  ext a b; by_cases c : bk I a < bk I b <;> simp [StrictBlockUpperMatrix, c]
theorem blockIndex_mono (I : Finset ℕ) {a b : Fin N} (h : a ≤ b) : bk I a ≤ bk I b :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans (by exact_mod_cast h)⟩
theorem mem_blockParabolic_of_mem_blockLevi {I : Finset ℕ} {x : Mx N} (h : inM I x) : inQ I x := fun a b c => h a b c.ne'
theorem one_mem_blockParabolic (I : Finset ℕ) : inQ I (1 : Mx N) := fun a b c => by
  rw [Matrix.one_apply_ne]; rintro rfl; exact lt_irrefl _ c
theorem one_mem_blockLevi (I : Finset ℕ) : inM I (1 : Mx N) := fun a b c => by
  rw [Matrix.one_apply_ne]; rintro rfl; exact c rfl
theorem mem_blockParabolic_of_strictBlockUpper {I : Finset ℕ} {x : Mx N} (h : SU I x) : inQ I x := fun a b c => h a b (by
  intro d; exact lt_asymm c d)
theorem SU_mul_mul_of_inQ {I : Finset ℕ} {P X Q : Mx N} (hP : inQ I P) (hX : SU I X) (hQ : inQ I Q) : SU I (P * X * Q) := fun a b h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h1 : bk I c < bk I a
  · simp [hP a c h1]
  by_cases h2 : bk I c < bk I d
  · by_cases h3 : bk I b < bk I d
    · simp [hQ d b h3]
    · exact absurd (by omega) h
  · simp [hX c d h2]
theorem mul_mem_blockParabolic {I : Finset ℕ} {P Q : Mx N} (hP : inQ I P) (hQ : inQ I Q) : inQ I (P * Q) := fun a b h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h1 : bk I c < bk I a
  · simp [hP a c h1]
  · simp [hQ c b (by omega)]
theorem mul_mem_blockLevi {I : Finset ℕ} {P Q : Mx N} (hP : inM I P) (hQ : inM I Q) : inM I (P * Q) := fun a b h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h1 : bk I a = bk I c
  · simp [hQ c b (by omega)]
  · simp [hP a c h1]
theorem inv_mem_blockParabolic {I : Finset ℕ} {g : GC N} (h : inQ I g.val) : inQ I (g⁻¹ : GC N).val := by
  let _ := g.invertible
  have := Matrix.blockTriangular_inv_of_blockTriangular (M := g.val) (b := bk I) (fun a b c => h a b c)
  rw [Matrix.coe_units_inv]
  exact fun a b c => this c
theorem inv_mem_blockLevi {I : Finset ℕ} {g : GC N} (h : inM I g.val) : inM I (g⁻¹ : GC N).val := by
  let _ := g.invertible
  have := Matrix.blockTriangular_inv_of_blockTriangular (M := g.val) (b := fun a => OrderDual.toDual (bk I a))
    (fun a b c => h a b (show bk I a < bk I b from c).ne)
  have q := inv_mem_blockParabolic (mem_blockParabolic_of_mem_blockLevi h)
  intro a b c
  rcases lt_or_gt_of_ne c with d | d
  · rw [Matrix.coe_units_inv]; exact this (show OrderDual.toDual (bk I b) < OrderDual.toDual (bk I a) from d)
  · exact q a b d
def Lm (I : Finset ℕ) (P Q : Mx N) : (Pn N I → ℂ) →ₗ[ℝ] (Pn N I → ℂ) where
  toFun u := co I (P * StrictBlockUpperMatrix I u * Q)
  map_add' u v := by
    rw [strictBlockUpperMatrix_add, Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' t u := by
    rw [Bm_real_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem Bm_Lm_eq_mul_mul {I : Finset ℕ} {P Q : Mx N} (hP : inQ I P) (hQ : inQ I Q) (u : Pn N I → ℂ) :
    StrictBlockUpperMatrix I (Lm I P Q u) = P * StrictBlockUpperMatrix I u * Q := Bm_co_eq_self (SU_mul_mul_of_inQ hP (SU_Bm_holds I u) hQ)
theorem Lm_comp {I : Finset ℕ} {P Q P' Q' : Mx N} (hP' : inQ I P') (hQ' : inQ I Q') :
    Lm I P Q ∘ₗ Lm I P' Q' = Lm I (P * P') (Q' * Q) := by
  refine LinearMap.ext fun u => ?_
  show co I (P * StrictBlockUpperMatrix I (Lm I P' Q' u) * Q) = co I (P * P' * StrictBlockUpperMatrix I u * (Q' * Q))
  rw [Bm_Lm_eq_mul_mul hP' hQ']
  simp only [Matrix.mul_assoc]
theorem Lm_one (I : Finset ℕ) : Lm I (1 : Mx N) 1 = LinearMap.id := by
  refine LinearMap.ext fun u => ?_
  show co I (1 * StrictBlockUpperMatrix I u * 1) = u
  simp [coord_strictBlockUpperMatrix]
theorem det_radicalUnipotent (I : Finset ℕ) (u : Pn N I → ℂ) : (nU I u).det = 1 := by
  have : (nU I u).BlockTriangular id := fun a b h => by
    have h' : b < a := h
    rw [radicalUnipotent_eq_one_add, Matrix.add_apply, Matrix.one_apply_ne h'.ne', SU_Bm_holds I u a b (by have := blockIndex_mono I h'.le; omega), add_zero]
  rw [Matrix.det_of_isUpperTriangular this]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [radicalUnipotent_eq_one_add, Matrix.add_apply, Matrix.one_apply_eq, SU_Bm_holds I u a a (lt_irrefl _), add_zero]
def nG (I : Finset ℕ) (u : Pn N I → ℂ) : GC N := GeneralLinearGroup.mkOfDetNeZero (nU I u) (by rw [det_radicalUnipotent]; exact one_ne_zero)
@[simp] theorem radicalElement_val₂ (I : Finset ℕ) (u : Pn N I → ℂ) : (nG I u).val = nU I u := rfl
theorem fM_eq_of_eq_val (f : GC N → ℂ) (x : GC N) {X : Mx N} (h : X = x.val) : fM f X = f x := by
  subst h
  have : (x.val).det ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 x.isUnit
    exact this.ne_zero
  rw [fM, dif_pos this]
  exact congrArg f (Units.ext rfl)
theorem constantTerm_eq_integral (I : Finset ℕ) (f : GC N → ℂ) (m : GC N) : cT I f m = ∫ u, f (m * nG I u) :=
  integral_congr_ae (.of_forall fun u => fM_eq_of_eq_val f _ rfl)
theorem levi_mul_radicalUnipotent_apply {I : Finset ℕ} {m : Mx N} (hm : inM I m) (u : Pn N I → ℂ) {a b : Fin N} (h : bk I a = bk I b) :
    (m * nU I u) a b = m a b := by
  have := SU_mul_mul_of_inQ (mem_blockParabolic_of_mem_blockLevi hm) (SU_Bm_holds I u) (one_mem_blockParabolic I) a b (by omega)
  rw [Matrix.mul_one] at this
  rw [radicalUnipotent_eq_one_add, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, this, add_zero]
theorem exists_inv_radicalElement_eq_one_add (I : Finset ℕ) (u : Pn N I → ℂ) : ∃ X : Mx N, SU I X ∧ ((nG I u)⁻¹ : GC N).val = 1 + X := by
  have q : inQ I (nG I u).val := by
    rw [radicalElement_val₂, radicalUnipotent_eq_one_add]
    intro a b c
    rw [Matrix.add_apply, one_mem_blockParabolic I a b c, mem_blockParabolic_of_strictBlockUpper (SU_Bm_holds I u) a b c, add_zero]
  have q' := inv_mem_blockParabolic q
  refine ⟨-(StrictBlockUpperMatrix I u * ((nG I u)⁻¹ : GC N).val), ?_, ?_⟩
  · intro a b c
    have := SU_mul_mul_of_inQ (one_mem_blockParabolic I) (SU_Bm_holds I u) q' a b c
    rw [Matrix.one_mul] at this
    rw [Matrix.neg_apply, this, neg_zero]
  · have e : (nG I u).val * ((nG I u)⁻¹ : GC N).val = 1 := by rw [← Units.val_mul]; simp
    rw [radicalElement_val₂, radicalUnipotent_eq_one_add, Matrix.add_mul, Matrix.one_mul] at e
    exact eq_add_neg_of_add_eq e
theorem ball_m {I : Finset ℕ} {m : GC N} (hm : inM I m.val) {R : ℝ} {u : Pn N I → ℂ} (h : memExpEntryBall R (m * nG I u)) :
    memExpEntryBall R m ∧ ‖u‖ ≤ N * (Real.exp R * Real.exp R) := by
  obtain ⟨X, hX, e⟩ := exists_inv_radicalElement_eq_one_add I u
  have hi := inv_mem_blockLevi hm
  have b1 : ∀ a b, ‖m.val a b‖ ≤ Real.exp R := fun a b => by
    by_cases c : bk I a = bk I b
    · have := (h a b).1
      rwa [Units.val_mul, radicalElement_val₂, levi_mul_radicalUnipotent_apply hm u c] at this
    · rw [hm a b c, norm_zero]; exact (Real.exp_pos _).le
  have b2 : ∀ a b, ‖(m⁻¹ : GC N).val a b‖ ≤ Real.exp R := fun a b => by
    by_cases c : bk I a = bk I b
    · have := (h a b).2
      rw [_root_.mul_inv_rev, Units.val_mul, e, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply] at this
      have z := SU_mul_mul_of_inQ (one_mem_blockParabolic I) hX (mem_blockParabolic_of_mem_blockLevi hi) a b (by omega)
      rw [Matrix.one_mul] at z
      rwa [z, add_zero] at this
    · rw [hi a b c, norm_zero]; exact (Real.exp_pos _).le
  refine ⟨fun a b => ⟨b1 a b, b2 a b⟩, ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  obtain ⟨⟨a, b⟩, hp⟩ := p
  have hp' : bk I a < bk I b := hp
  have e2 : (nG I u).val = (m⁻¹ : GC N).val * (m * nG I u).val := by rw [← Units.val_mul]; simp
  have e3 : u ⟨(a, b), hp⟩ = (nG I u).val a b := by
    have ne : a ≠ b := by rintro rfl; exact lt_irrefl _ hp'
    rw [radicalElement_val₂, radicalUnipotent_eq_one_add, Matrix.add_apply, Matrix.one_apply_ne ne, zero_add]
    simp [StrictBlockUpperMatrix, hp']
  rw [e3, e2, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ c ∈ Finset.univ, ‖(m⁻¹ : GC N).val a c * (m * nG I u).val c b‖ ≤ Real.exp R * Real.exp R := fun c _ => by
    rw [norm_mul]
    exact mul_le_mul (b2 a c) (h c b).1 (norm_nonneg _) (Real.exp_pos _).le
  simpa using Finset.sum_le_card_nsmul _ _ _ this
end ComplexConstantTerm
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology Module
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ComplexConstantTerm
open UnitaryBaseChange
variable {N : ℕ}
section abs
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem det_le (L : V →ₗ[ℝ] V) {c : ℝ} (hc : 0 ≤ c) (h : ∀ u, ‖L u‖ ≤ c * ‖u‖) : |LinearMap.det L| ≤ c ^ finrank ℝ V := by
  let μ : Measure V := Measure.addHaar
  have s : L '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 c := by
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff] at hu ⊢
    exact (h u).trans (by nlinarith)
  have e := measure_mono (μ := μ) s
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_closedBall' μ 0 hc] at e
  have p : μ (Metric.closedBall 0 1) ≠ 0 := (Metric.measure_closedBall_pos μ 0 one_pos).ne'
  have t : μ (Metric.closedBall 0 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have := (ENNReal.mul_le_mul_iff_left p t).1 e
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
end abs
theorem int_lin {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [(volume : Measure V).IsAddHaarMeasure] (L : V →ₗ[ℝ] V) (hL : LinearMap.det L ≠ 0) (g : V → ℂ) :
    ∫ u, g (L u) = |LinearMap.det L|⁻¹ • ∫ u, g u := by
  let e := (L.equivOfDetNeZero hL).toContinuousLinearEquiv
  have me : MeasurableEmbedding L := e.toHomeomorph.measurableEmbedding
  rw [← me.integral_map, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]
theorem add_lin (a : ℝ → ℝ) (ha : ∀ s t, a (s + t) = a s + a t) {C : ℝ} (hb : ∀ t, |t| ≤ 1 → |a t| ≤ C) (t : ℝ) :
    a t = t * a 1 := by
  let f : ℝ →+ ℝ := AddMonoidHom.mk' a ha
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 (by simp))
  have c : Continuous f := continuous_of_continuousAt_zero f <| Metric.continuousAt_iff.2 fun ε he => by
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ε + 1)
    have n1 : (1 : ℝ) ≤ n := by
      have : 0 ≤ C / ε := by positivity
      linarith
    have n0 : (0 : ℝ) < n := by linarith
    refine ⟨1 / n, by positivity, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    have e : f ((n : ℕ) • x) = (n : ℕ) • f x := map_nsmul f n x
    have b := hb ((n : ℕ) • x) (by
      rw [nsmul_eq_mul, abs_mul, Nat.abs_cast]
      have := mul_lt_mul_of_pos_left hx n0
      rw [mul_one_div_cancel n0.ne'] at this
      exact this.le)
    have e' : a ((n : ℕ) • x) = (n : ℕ) • a x := e
    rw [e', nsmul_eq_mul, abs_mul, Nat.abs_cast] at b
    have f0 : f 0 = 0 := map_zero f
    rw [Real.dist_eq, f0, sub_zero]
    have : |f x| * n < ε * n := by
      have h1 : C < ε * n := by
        have := (div_lt_iff₀ he).1 (show C / ε < n by linarith)
        linarith
      have h2 : |f x| * n = n * |a x| := mul_comm _ _
      linarith
    exact lt_of_mul_lt_mul_right this n0.le
  have := map_real_smul f c t 1
  simpa [f] using this
def Aj (I : Finset ℕ) (h : GC N) := Lm I h.val (h⁻¹ : GC N).val
def ch (I : Finset ℕ) (h : GC N) : ℝ := |LinearMap.det (Aj I h)|
theorem Aj_map_mul {I : Finset ℕ} {g h : GC N} (hg : inM I g.val) (hh : inM I h.val) : Aj I (g * h) = Aj I g ∘ₗ Aj I h := by
  rw [Aj, Aj, Aj, Lm_comp (mem_blockParabolic_of_mem_blockLevi hh) (mem_blockParabolic_of_mem_blockLevi (inv_mem_blockLevi hh)), _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
theorem Aj_map_one (I : Finset ℕ) : Aj I (1 : GC N) = LinearMap.id := by
  rw [Aj, inv_one, Units.val_one, Lm_one]
theorem leviCharacter_mul {I : Finset ℕ} {g h : GC N} (hg : inM I g.val) (hh : inM I h.val) : ch I (g * h) = ch I g * ch I h := by
  rw [ch, Aj_map_mul hg hh, LinearMap.det_comp, abs_mul]; rfl
theorem auxFunction_apply_one (I : Finset ℕ) : ch I (1 : GC N) = 1 := by simp [ch, Aj_map_one]
theorem ch_mul_ch_inv {I : Finset ℕ} {g : GC N} (hg : inM I g.val) : ch I g * ch I g⁻¹ = 1 := by
  rw [← leviCharacter_mul hg (inv_mem_blockLevi hg), mul_inv_cancel, auxFunction_apply_one]
theorem ch_pos_of_inM {I : Finset ℕ} {g : GC N} (hg : inM I g.val) : 0 < ch I g := by
  have := ch_mul_ch_inv hg
  have a : 0 ≤ ch I g := abs_nonneg _
  rcases a.lt_or_eq with h | h
  · exact h
  · rw [← h] at this; simp at this
theorem det_ne {I : Finset ℕ} {g : GC N} (hg : inM I g.val) : LinearMap.det (Aj I g) ≠ 0 :=
  abs_pos.1 (ch_pos_of_inM hg)
theorem norm_Bm_apply_le (I : Finset ℕ) (u : Pn N I → ℂ) (a b : Fin N) : ‖StrictBlockUpperMatrix I u a b‖ ≤ ‖u‖ := by
  by_cases c : bk I a < bk I b
  · simpa [StrictBlockUpperMatrix, c] using norm_le_pi_norm u ⟨(a, b), c⟩
  · simp [StrictBlockUpperMatrix, c]
theorem Lm_le (I : Finset ℕ) {P Q : Mx N} {c : ℝ} (hc : 0 ≤ c) (hP : ∀ a b, ‖P a b‖ ≤ c) (hQ : ∀ a b, ‖Q a b‖ ≤ c)
    (u : Pn N I → ℂ) : ‖Lm I P Q u‖ ≤ (N * c * N * c) * ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  show ‖(P * StrictBlockUpperMatrix I u * Q) p.1.1 p.1.2‖ ≤ _
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ a d, ‖(P * StrictBlockUpperMatrix I u) a d‖ ≤ N * c * ‖u‖ := fun a d => by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ e ∈ Finset.univ, ‖P a e * StrictBlockUpperMatrix I u e d‖ ≤ c * ‖u‖ := fun e _ => by
      rw [norm_mul]; exact mul_le_mul (hP _ _) (norm_Bm_apply_le I u _ _) (norm_nonneg _) hc
    simpa [mul_assoc] using Finset.sum_le_card_nsmul _ _ _ this
  have : ∀ d ∈ Finset.univ, ‖(P * StrictBlockUpperMatrix I u) p.1.1 d * Q d p.1.2‖ ≤ (N * c * ‖u‖) * c := fun d _ => by
    rw [norm_mul]; exact mul_le_mul (h2 _ _) (hQ _ _) (norm_nonneg _) (by positivity)
  refine (by simpa using Finset.sum_le_card_nsmul _ _ _ this : _ ≤ (N : ℝ) * ((N * c * ‖u‖) * c)).trans (le_of_eq (by ring))
theorem ch_le_pow_finrank (I : Finset ℕ) {g : GC N} {c : ℝ} (hc : 0 ≤ c) (h1 : ∀ a b, ‖g.val a b‖ ≤ c)
    (h2 : ∀ a b, ‖(g⁻¹ : GC N).val a b‖ ≤ c) : ch I g ≤ (N * c * N * c) ^ finrank ℝ (Pn N I → ℂ) :=
  det_le _ (by positivity) (Lm_le I hc h1 h2)
theorem T_sh {I : Finset ℕ} {h : GC N} (hh : inM I h.val) (φ : GC N → ℂ) (m : GC N) :
    ∫ u, φ (m * h * nG I u) = (ch I h)⁻¹ • ∫ u, φ (m * nG I u * h) := by
  rw [ch, ← int_lin (Aj I h) (det_ne hh) fun u => φ (m * nG I u * h)]
  refine integral_congr_ae (.of_forall fun u => congrArg φ (Units.ext ?_))
  have e : (h⁻¹ : GC N).val * h.val = 1 := by rw [← Units.val_mul]; simp
  simp only [Units.val_mul, radicalElement_val₂, radicalUnipotent_eq_one_add, Aj]
  rw [Bm_Lm_eq_mul_mul (mem_blockParabolic_of_mem_blockLevi hh) (mem_blockParabolic_of_mem_blockLevi (inv_mem_blockLevi hh))]
  simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, e]
theorem entry_le (A : Mx N) (a b : Fin N) : ‖A a b‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A a b‖₊ ≤ ∑ j, ‖A a j‖₊ := Finset.single_le_sum (f := fun j => ‖A a j‖₊) (fun _ _ => by positivity) (Finset.mem_univ b)
  have h2 : ∑ j, ‖A a j‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ :=
    Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ a)
  exact_mod_cast h1.trans h2
theorem norm_unit {Z : Mx N} (h : ∀ a b, ‖Z a b‖ ≤ 1) : ‖Z‖ ≤ N := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖Z i j‖₊) ≤ (N : NNReal) := Finset.sup_le fun i _ => by
    have : ∀ j ∈ Finset.univ, ‖Z i j‖₊ ≤ 1 := fun j _ => by exact_mod_cast h i j
    simpa using Finset.sum_le_card_nsmul _ _ _ this
  exact_mod_cast this
theorem ex_val (Z : (SymmetricComplexGL N).g) (t : ℝ) : ((SymmetricComplexGL N).ex Z t).val = NormedSpace.exp (t • Z.1) := (SymmetricComplexGL N).r_ex Z t
theorem ex_M {I : Finset ℕ} {Z : (SymmetricComplexGL N).g} (hZ : inM I Z.1) (t : ℝ) : inM I ((SymmetricComplexGL N).ex Z t).val := fun a b c => by
  rw [ex_val]
  have s := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Z.1)
  have hp : ∀ n : ℕ, inM I ((t • Z.1) ^ n) := fun n => by
    induction n with
    | zero => simpa using one_mem_blockLevi I
    | succ n ih =>
      rw [pow_succ]
      exact mul_mem_blockLevi ih fun a b c => by simp [hZ a b c]
  let E : Mx N →L[ℝ] ℂ := ⟨⟨⟨fun X => X a b, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by
    exact (continuous_apply b).comp (continuous_apply a)⟩
  have s2 := s.mapL E
  have z : (fun n : ℕ => E (((Nat.factorial n : ℝ)⁻¹) • (t • Z.1) ^ n)) = fun _ => 0 := by
    funext n
    show (((Nat.factorial n : ℝ)⁻¹) • (t • Z.1) ^ n) a b = 0
    simp [hp n a b c]
  have := s2
  rw [z] at this
  exact this.unique hasSum_zero
theorem ex_bd : ∃ E : ℝ, 0 ≤ E ∧ ∀ Z : (SymmetricComplexGL N).g, (∀ a b, ‖Z.1 a b‖ ≤ 1) → ∀ t, |t| ≤ 1 → ∀ a b, ‖((SymmetricComplexGL N).ex Z t).val a b‖ ≤ E := by
  haveI : ProperSpace (Mx N) := FiniteDimensional.proper ℝ _
  obtain ⟨E, hE⟩ := (isCompact_closedBall (0 : Mx N) N).exists_bound_of_continuousOn
    (f := NormedSpace.exp) NormedSpace.exp_continuous.continuousOn
  refine ⟨|E|, abs_nonneg _, fun Z hu t ht a b => (entry_le _ a b).trans ?_⟩
  rw [ex_val]
  refine (hE _ ?_).trans (le_abs_self _)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
  have := norm_unit hu
  have p := norm_nonneg Z.1
  nlinarith [abs_nonneg t]
theorem exists_ch_ex_eq_exp (I : Finset ℕ) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ Z : (SymmetricComplexGL N).g, inM I Z.1 → (∀ a b, ‖Z.1 a b‖ ≤ 1) →
    ∃ c, |c| ≤ C0 ∧ ∀ t, ch I ((SymmetricComplexGL N).ex Z t) = Real.exp (c * t) := by
  obtain ⟨E, hE, hb⟩ := ex_bd (N := N)
  set Kb : ℝ := ((N : ℝ) * E * N * E) ^ finrank ℝ (Pn N I → ℂ) with hK
  have K0 : 0 ≤ Kb := by positivity
  refine ⟨Real.log (Kb + 1), Real.log_nonneg (by linarith), fun Z hZ hu => ?_⟩
  have up : ∀ t, |t| ≤ 1 → Real.log (ch I ((SymmetricComplexGL N).ex Z t)) ≤ Real.log (Kb + 1) := fun t ht => by
    refine Real.log_le_log (ch_pos_of_inM (ex_M hZ t)) ?_
    have := ch_le_pow_finrank I hE (hb Z hu t ht) (fun a b => by
      rw [ex_neg' (L := (SymmetricComplexGL N).toLG) Z t]
      exact hb Z hu (-t) (by simpa using ht) a b)
    linarith
  let a : ℝ → ℝ := fun t => Real.log (ch I ((SymmetricComplexGL N).ex Z t))
  have ha : ∀ s t, a (s + t) = a s + a t := fun s t => by
    show Real.log (ch I ((SymmetricComplexGL N).ex Z (s + t))) = _
    rw [(SymmetricComplexGL N).toLG.ex_add, leviCharacter_mul (ex_M hZ s) (ex_M hZ t),
      Real.log_mul (ch_pos_of_inM (ex_M hZ s)).ne' (ch_pos_of_inM (ex_M hZ t)).ne']
  have a0 : a 0 = 0 := by have := ha 0 0; simp at this; exact this
  have hn : ∀ t, a (-t) = -a t := fun t => by
    have := ha t (-t); rw [add_neg_cancel, a0] at this; linarith
  have hb' : ∀ t, |t| ≤ 1 → |a t| ≤ Real.log (Kb + 1) := fun t ht => by
    refine abs_le.2 ⟨?_, up t ht⟩
    have := up (-t) (by simpa using ht)
    have e := hn t
    have : a (-t) ≤ Real.log (Kb + 1) := this
    linarith
  refine ⟨a 1, hb' 1 (by simp), fun t => ?_⟩
  rw [mul_comm, ← add_lin a ha hb' t]
  exact (Real.exp_log (ch_pos_of_inM (ex_M hZ t))).symm
theorem ch_eq_one_of_mem_K (I : Finset ℕ) {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) (hm : inM I g.val) : ch I g = 1 := by
  obtain ⟨c, hc⟩ := (SymmetricComplexGL N).cpt.exists_bound_of_continuousOn (f := fun g : GC N => g.val) Units.continuous_val.continuousOn
  have be : ∀ g ∈ (SymmetricComplexGL N).K, ∀ a b, ‖g.val a b‖ ≤ |c| := fun g hg a b =>
    (entry_le _ a b).trans ((hc g hg).trans (le_abs_self _))
  have key : ∀ g ∈ (SymmetricComplexGL N).K, inM I g.val → ch I g ≤ 1 := fun g hg hm => by
    by_contra h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((N : ℝ) * |c| * N * |c|) ^ finrank ℝ (Pn N I → ℂ)) (not_le.1 h)
    have p1 : ∀ n : ℕ, inM I (g ^ n).val ∧ ch I (g ^ n) = ch I g ^ n := fun n => by
      induction n with
      | zero => simpa using ⟨one_mem_blockLevi I, auxFunction_apply_one I⟩
      | succ n ih =>
        rw [pow_succ, pow_succ, leviCharacter_mul ih.1 hm, ih.2]
        exact ⟨by rw [Units.val_mul]; exact mul_mem_blockLevi ih.1 hm, rfl⟩
    have m1 : g ^ n ∈ (SymmetricComplexGL N).K := pow_mem hg n
    have := ch_le_pow_finrank I (abs_nonneg c) (be _ m1) (be _ (inv_mem m1))
    rw [(p1 n).2] at this
    linarith
  have h1 := key g hg hm
  have h2 := key g⁻¹ (inv_mem hg) (inv_mem_blockLevi hm)
  have h3 := ch_mul_ch_inv hm
  have p := ch_pos_of_inM hm
  have p' := ch_pos_of_inM (inv_mem_blockLevi hm)
  nlinarith
end ComplexConstantTerm
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology Module
open scoped Matrix.Norms.Operator ContDiff Convolution
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ComplexConstantTerm
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
variable {N : ℕ}
def StrictBlockUpperLinear (I : Finset ℕ) : (Pn N I → ℂ) →ₗ[ℝ] Mx N where
  toFun := StrictBlockUpperMatrix I
  map_add' := strictBlockUpperMatrix_add I
  map_smul' := Bm_real_smul I
theorem contDiff_nU (I : Finset ℕ) : ContDiff ℝ ∞ (nU I : (Pn N I → ℂ) → Mx N) :=
  contDiff_const.add (StrictBlockUpperLinear I).toContinuousLinearMap.contDiff
theorem continuous_nG (I : Finset ℕ) : Continuous (nG I : (Pn N I → ℂ) → GC N) :=
  Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2 (contDiff_nU I).continuous
theorem u_le {I : Finset ℕ} (u : Pn N I → ℂ) : ‖u‖ ≤ ‖nU I u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => ?_
  obtain ⟨⟨a, b⟩, hp⟩ := p
  have hp' : bk I a < bk I b := hp
  have ne : a ≠ b := by rintro rfl; exact lt_irrefl _ hp'
  have : nU I u a b = u ⟨(a, b), hp⟩ := by
    rw [radicalUnipotent_eq_one_add, Matrix.add_apply, Matrix.one_apply_ne ne, zero_add]
    simp [StrictBlockUpperMatrix, hp']
  rw [← this]; exact entry_le _ a b
theorem far_le {I : Finset ℕ} {g h s : GC N} {u : Pn N I → ℂ} (e : g * nG I u * h = s) :
    ‖u‖ ≤ ‖(g⁻¹ : GC N).val‖ * ‖s.val‖ * ‖(h⁻¹ : GC N).val‖ := by
  have : (nG I u).val = (g⁻¹ : GC N).val * s.val * (h⁻¹ : GC N).val := by
    rw [← e, ← Units.val_mul, ← Units.val_mul]; congr 1; group
  refine (u_le u).trans ?_
  rw [← radicalElement_val₂, this]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
theorem contDiff_fM {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) : ContDiff ℝ ∞ (fM φ) := by
  refine contDiff_iff_contDiffAt.2 fun X => ?_
  by_cases hX : X.det ≠ 0
  · let x : GC N := GeneralLinearGroup.mkOfDetNeZero X hX
    obtain ⟨F, h1, h2⟩ := hs x
    have : ∀ᶠ Y in 𝓝 x.val, fM φ Y = F Y := by
      have oe : IsOpenEmbedding (Units.val : GC N → Mx N) := Units.isOpenEmbedding_val
      rw [← oe.map_nhds_eq x, eventually_map]
      exact h2.mono fun y a => (fM_eq_of_eq_val φ y rfl).trans a
    exact h1.contDiffAt.congr_of_eventuallyEq this
  · have hX' : X.det = 0 := not_not.1 hX
    have cl : IsClosed ((fun g : GC N => g.val) '' tsupport φ) := (hc.isCompact.image Units.continuous_val).isClosed
    have nm : X ∉ (fun g : GC N => g.val) '' tsupport φ := by
      rintro ⟨g, -, rfl⟩
      exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero hX'
    have : ∀ᶠ Y in 𝓝 X, fM φ Y = 0 := by
      filter_upwards [cl.isOpen_compl.mem_nhds nm] with Y hY
      by_cases d : Y.det ≠ 0
      · have e : Y = (GeneralLinearGroup.mkOfDetNeZero Y d : GC N).val := rfl
        rw [fM_eq_of_eq_val φ _ e]
        by_contra h
        exact hY ⟨_, subset_tsupport _ h, rfl⟩
      · simp [fM, d]
    exact contDiffAt_const.congr_of_eventuallyEq this
theorem far {ψ : GC N → ℂ} (hc : HasCompactSupport ψ) (I : Finset ℕ) (m : GC N) {H : Set (GC N)} (hH : IsCompact H) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ᶠ y in 𝓝 m, ∀ h ∈ H, ∀ u : Pn N I → ℂ, ρ < ‖u‖ → ψ (y * nG I u * h) = 0 := by
  obtain ⟨D, hD⟩ := hc.isCompact.exists_bound_of_continuousOn (f := fun g : GC N => g.val) Units.continuous_val.continuousOn
  obtain ⟨E, hE⟩ := hH.exists_bound_of_continuousOn (f := fun g : GC N => (g⁻¹ : GC N).val) Units.continuous_coe_inv.continuousOn
  have cont : Continuous fun y : GC N => ‖(y⁻¹ : GC N).val‖ := Units.continuous_coe_inv.norm
  refine ⟨(‖(m⁻¹ : GC N).val‖ + 1) * |D| * |E|, by positivity, ?_⟩
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖(m⁻¹ : GC N).val‖))] with y hy h hh u hu
  by_contra hne
  have b := far_le (g := y) (h := h) (u := u) rfl
  have s1 := (hD _ (subset_tsupport _ hne)).trans (le_abs_self _)
  have s2 := (hE h hh).trans (le_abs_self _)
  have : ‖(y⁻¹ : GC N).val‖ * ‖(y * nG I u * h).val‖ * ‖(h⁻¹ : GC N).val‖ ≤ (‖(m⁻¹ : GC N).val‖ + 1) * |D| * |E| := by
    gcongr
  linarith
theorem smooth_cT {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) (I : Finset ℕ) :
    IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (cT I φ) := fun x => by
  obtain ⟨ρ, h0, hρ⟩ := far hc I x (H := {1}) isCompact_singleton
  let b : ContDiffBump (0 : Pn N I → ℂ) := ⟨ρ + 1, ρ + 2, by linarith, by linarith⟩
  let g : Mx N → (Pn N I → ℂ) → ℂ := fun X u => (b (-u) : ℂ) * fM φ (X * nU I (-u))
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    refine ((Complex.ofRealCLM.contDiff.comp (b.contDiff.comp contDiff_snd.neg))).mul ?_
    exact (contDiff_fM hs hc).comp (contDiff_fst.mul ((contDiff_nU I).comp contDiff_snd.neg))
  have hk : IsCompact (Metric.closedBall (0 : Pn N I → ℂ) (ρ + 2)) := isCompact_closedBall _ _
  have hz : ∀ p, ∀ u, p ∈ Set.univ → u ∉ Metric.closedBall (0 : Pn N I → ℂ) (ρ + 2) → g p u = 0 := fun p u _ hu => by
    have : b (-u) = 0 := b.zero_of_le_dist (by
      simpa [dist_eq_norm] using (not_le.1 fun h => hu (by simpa using h)).le)
    simp [g, this]
  have c1 := contDiffOn_convolution_right_with_param (μ := (volume : Measure (Pn N I → ℂ))) (𝕜 := ℝ) (n := (⊤ : ℕ∞))
    (f := fun _ => (1 : ℂ)) (ContinuousLinearMap.mul ℝ ℂ) isOpen_univ hk hz
    (locallyIntegrable_const _) hg.contDiffOn
  rw [Set.univ_prod_univ, contDiffOn_univ] at c1
  have c2 := c1.comp (show ContDiff ℝ (⊤ : ℕ∞) fun X : Mx N => (X, (0 : Pn N I → ℂ)) by fun_prop)
  refine ⟨_, c2, ?_⟩
  filter_upwards [hρ] with y hy
  show cT I φ y = ∫ t, ContinuousLinearMap.mul ℝ ℂ 1 (g y.val (0 - t))
  rw [constantTerm_eq_integral]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have e : fM φ (y.val * nU I u) = φ (y * nG I u) := fM_eq_of_eq_val φ _ rfl
  simp only [g, zero_sub, neg_neg, ContinuousLinearMap.mul_apply', one_mul, e]
  by_cases hu : ρ < ‖u‖
  · have := hy 1 rfl u hu
    rw [mul_one] at this
    simp [this]
  · have : b u = 1 := b.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, dist_zero_right]
      show ‖u‖ ≤ ρ + 1
      linarith [not_lt.1 hu])
    simp [this]
theorem cs_u {ψ : GC N → ℂ} (hc : HasCompactSupport ψ) (I : Finset ℕ) (m h : GC N) :
    HasCompactSupport fun u : Pn N I → ℂ => ψ (m * nG I u * h) := by
  obtain ⟨ρ, -, hρ⟩ := far hc I m (H := {h}) isCompact_singleton
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pn N I → ℂ) ρ) fun u hu => ?_
  exact hρ.self_of_nhds h rfl u (by simpa using hu)
theorem int_u {ψ : GC N → ℂ} (h1 : Continuous ψ) (hc : HasCompactSupport ψ) (I : Finset ℕ) (m h : GC N) :
    Integrable fun u : Pn N I → ℂ => ψ (m * nG I u * h) :=
  (h1.comp (((continuous_const.mul (continuous_nG I))).mul continuous_const)).integrable_of_hasCompactSupport (cs_u hc I m h)
theorem ex_cpt (Z : (SymmetricComplexGL N).g) : IsCompact ((fun t => (SymmetricComplexGL N).ex Z t) '' Set.Icc (-1 : ℝ) 1) := by
  refine isCompact_Icc.image ?_
  refine Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2 ?_
  have : (fun t => ((SymmetricComplexGL N).ex Z t).val) = fun t : ℝ => NormedSpace.exp (t • Z.1) := funext fun t => ex_val Z t
  show Continuous (fun t => ((SymmetricComplexGL N).ex Z t).val)
  rw [this]
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
theorem continuous_ex₂ (Z : (SymmetricComplexGL N).g) : Continuous fun t => (SymmetricComplexGL N).ex Z t := by
  refine Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2 ?_
  have : (fun t => ((SymmetricComplexGL N).ex Z t).val) = fun t : ℝ => NormedSpace.exp (t • Z.1) := funext fun t => ex_val Z t
  show Continuous (fun t => ((SymmetricComplexGL N).ex Z t).val)
  rw [this]
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
theorem hasDerivAt_integral_mul_nG_mul_ex {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) (I : Finset ℕ) (m : GC N) (Z : (SymmetricComplexGL N).g) :
    HasDerivAt (fun t => ∫ u, φ (m * nG I u * (SymmetricComplexGL N).ex Z t)) (∫ u, rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ (m * nG I u)) 0 := by
  have hD := hs.smooth_rightLieDerivative Z
  have cD := cs_R hc (L := (SymmetricComplexGL N).toLG) Z
  obtain ⟨ρ, -, hρ⟩ := far cD I m (ex_cpt Z)
  obtain ⟨C, hC⟩ := cD.exists_bound_of_continuous hD.cont
  have e0 : (SymmetricComplexGL N).ex Z 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero Z
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Pn N I → ℂ))) (𝕜 := ℝ)
    (F := fun t u => φ (m * nG I u * (SymmetricComplexGL N).ex Z t)) (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
    (bound := (Metric.closedBall (0 : Pn N I → ℂ) ρ).indicator fun _ => C)
    (F' := fun t u => rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ (m * nG I u * (SymmetricComplexGL N).ex Z t)) (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun t => (int_u hs.cont hc I m _).aestronglyMeasurable) (int_u hs.cont hc I m _)
    (int_u hD.cont cD I m _).aestronglyMeasurable ?_ ?_ ?_
  · simpa [e0] using this.2
  · refine .of_forall fun u t ht => ?_
    by_cases hu : u ∈ Metric.closedBall (0 : Pn N I → ℂ) ρ
    · rw [Set.indicator_of_mem hu]; exact hC _
    · rw [Set.indicator_of_notMem hu]
      have ht' : |t| ≤ 1 := by simpa using (Metric.mem_ball.1 ht).le
      rw [hρ.self_of_nhds _ ⟨t, abs_le.1 ht', rfl⟩ u (by simpa using hu), norm_zero]
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (by exact (isCompact_closedBall _ _).measure_lt_top.ne))
  · refine .of_forall fun u t _ => ?_
    set x := m * nG I u
    have h1 := hs.hR Z (x * (SymmetricComplexGL N).ex Z t)
    have h2 : HasDerivAt (fun s => φ (x * (SymmetricComplexGL N).ex Z t * (SymmetricComplexGL N).ex Z (s - t))) (rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ (x * (SymmetricComplexGL N).ex Z t)) t :=
      HasDerivAt.comp_sub_const t t (by simpa using h1)
    refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
    show φ (x * (SymmetricComplexGL N).ex Z s) = φ (x * (SymmetricComplexGL N).ex Z t * (SymmetricComplexGL N).ex Z (s - t))
    rw [mul_assoc x, ← (SymmetricComplexGL N).toLG.ex_add, add_sub_cancel]
theorem dR_cT {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) {I : Finset ℕ} (m : GC N) {Z : (SymmetricComplexGL N).g}
    (hZ : inM I Z.1) {c : ℝ} (h : ∀ t, ch I ((SymmetricComplexGL N).ex Z t) = Real.exp (c * t)) :
    rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (cT I φ) m = -(c : ℂ) * cT I φ m + cT I (rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ) m := by
  have e0 : (SymmetricComplexGL N).ex Z 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero Z
  have e : (fun t => cT I φ (m * (SymmetricComplexGL N).ex Z t)) = fun t => Real.exp (-c * t) • ∫ u, φ (m * nG I u * (SymmetricComplexGL N).ex Z t) := by
    funext t
    rw [constantTerm_eq_integral, T_sh (ex_M hZ t), h t, ← Real.exp_neg]
    congr 2; ring
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (-c) 0 := by
    have : HasDerivAt (fun t : ℝ => -c * t) (-c) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
    simpa using this.exp
  have := h1.fun_smul (hasDerivAt_integral_mul_nG_mul_ex hs hc I m Z)
  rw [rightLieDerivative₂, e, HasDerivAt.deriv this]
  simp only [mul_zero, Real.exp_zero, one_smul, e0, mul_one, constantTerm_eq_integral]
  rw [add_comm]
  congr 1
  simp [Complex.real_smul]
theorem T_le {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) {I : Finset ℕ} {m : GC N} (hm : inM I m.val) {R b : ℝ}
    (h1 : ∀ y, φ y ≠ 0 → memExpEntryBall R y) (hb : ∀ x, ‖φ x‖ ≤ b) :
    ‖cT I φ m‖ ≤ b * (volume : Measure (Pn N I → ℂ)).real (Metric.closedBall 0 (N * (Real.exp R * Real.exp R))) := by
  set S := Metric.closedBall (0 : Pn N I → ℂ) (N * (Real.exp R * Real.exp R))
  have i1 : Integrable (S.indicator fun _ => b) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (by exact (isCompact_closedBall _ _).measure_lt_top.ne))
  have := norm_integral_le_of_norm_le i1 (f := fun u => φ (m * nG I u)) (.of_forall fun u => ?_)
  · rw [constantTerm_eq_integral]
    refine this.trans (le_of_eq ?_)
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
  · by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]; exact hb _
    · rw [Set.indicator_of_notMem hu]
      have : φ (m * nG I u) = 0 := by
        by_contra hne
        exact hu (by simpa [S] using (ball_m hm (h1 _ hne)).2)
      rw [this, norm_zero]
theorem T_supp {φ : GC N → ℂ} {I : Finset ℕ} {m : GC N} (hm : inM I m.val) {R : ℝ}
    (h1 : ∀ y, φ y ≠ 0 → memExpEntryBall R y) (h : cT I φ m ≠ 0) : memExpEntryBall R m := by
  rw [constantTerm_eq_integral] at h
  by_contra hb
  refine h (integral_eq_zero_of_ae (.of_forall fun u => ?_))
  by_contra hne
  exact hb (ball_m hm (h1 _ hne)).1
end ComplexConstantTerm
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.SmoothKernelConvolution
open AutomorphicRepresentationsGL (matrixExpGL SmoothG)
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero expG_neg expG_val ent InvertibleMatrixSet ent_mem isOpen_invertibleMatrixSet exp_deriv continuous_expG)
variable {N : ℕ}
structure Sc (B : (Fin N → Fin N → ℂ) → ℂ) : Prop where
  sm : ContDiffOn ℝ ∞ B (InvertibleMatrixSet ℂ (Fin N))
  cs : ∃ C : Set (GC N), IsCompact C ∧ ∀ x, x ∉ C → B (ent x) = 0
theorem ent_cont : Continuous (ent : GC N → Fin N → Fin N → ℂ) :=
  continuous_pi fun a => continuous_pi fun b => (Units.continuous_val.matrix_elem a b)
variable {B : (Fin N → Fin N → ℂ) → ℂ}
theorem Sc.cont (h : Sc B) : Continuous fun x : GC N => B (ent x) :=
  h.sm.continuousOn.comp_continuous ent_cont ent_mem
theorem Sc.bd (h : Sc B) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : GC N, ‖B (ent x)‖ ≤ M := by
  obtain ⟨C, hC, h0⟩ := h.cs
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn h.cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ C
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [h0 x hx, norm_zero]; exact le_max_right _ _
variable {μ : Measure (GC N)} [μ.IsHaarMeasure] {f : GC N → ℂ}
theorem integ {h : GC N → ℂ} (hc : Continuous h) {K : Set (GC N)} (hK : IsCompact K) (h0 : ∀ x, x ∉ K → h x = 0) :
    Integrable h μ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
theorem Sc.cf (h : Sc B) (hf : Continuous f) (w : GC N) : Continuous fun y => B (ent (w⁻¹ * y)) * f y :=
  (h.cont.comp (continuous_const.mul continuous_id)).mul hf
theorem Sc.dom (h : Sc B) (hf : Continuous f) {W : Set (GC N)} (hW : IsCompact W) :
    ∃ bound : GC N → ℝ, Integrable bound μ ∧ ∀ w ∈ W, ∀ y, ‖B (ent (w⁻¹ * y)) * f y‖ ≤ bound y := by
  obtain ⟨C, hC, h0⟩ := h.cs
  obtain ⟨M, M0, hM⟩ := h.bd
  have hK : IsCompact (W * C) := hW.mul hC
  refine ⟨(W * C).indicator fun y => M * ‖f y‖, ?_, fun w hw y => ?_⟩
  · rw [integrable_indicator_iff hK.measurableSet]
    exact (continuous_const.mul hf.norm).continuousOn.integrableOn_compact hK
  · by_cases hy : y ∈ W * C
    · rw [Set.indicator_of_mem hy, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hy]
      have : w⁻¹ * y ∉ C := fun hc => hy ⟨w, hw, _, hc, by simp⟩
      rw [h0 _ this, zero_mul, norm_zero]
theorem Sc.int (h : Sc B) (hf : Continuous f) (w : GC N) : Integrable (fun y => B (ent (w⁻¹ * y)) * f y) μ := by
  obtain ⟨b, hb, hd⟩ := h.dom (μ := μ) hf (isCompact_singleton (x := w))
  exact hb.mono' (h.cf hf w).aestronglyMeasurable (Eventually.of_forall fun y => hd w rfl y)
def cv (μ : Measure (GC N)) (f : GC N → ℂ) (B : (Fin N → Fin N → ℂ) → ℂ) (g : GC N) : ℂ :=
  ∫ y, B (ent (g⁻¹ * y)) * f y ∂μ
theorem Sc.continuous_cv₂ (h : Sc B) (hf : Continuous f) : Continuous (cv μ f B) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  obtain ⟨W, hW, hn⟩ := exists_compact_mem_nhds g₀
  obtain ⟨b, hb, hd⟩ := h.dom (μ := μ) hf hW
  refine continuousAt_of_dominated (Eventually.of_forall fun w => (h.cf hf w).aestronglyMeasurable)
    (by filter_upwards [hn] with w hw using Eventually.of_forall (hd w hw)) hb (Eventually.of_forall fun y => ?_)
  have c : Continuous fun w : GC N => B (ent (w⁻¹ * y)) * f y :=
    (h.cont.comp (continuous_inv.mul continuous_const)).mul continuous_const
  exact c.continuousAt
theorem ent_curve (X : Matrix (Fin N) (Fin N) ℂ) (z : GC N) :
    HasDerivAt (fun t => ent (matrixExpGL X t * z)) (fun a b => (X * z.val) a b) 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  simp only [ent, Units.val_mul, mul_apply]
  exact HasDerivAt.fun_sum fun c _ => by simpa [expG_zero] using (exp_deriv X 0 a c).mul_const (z.val c b)
theorem Sc.curve (h : Sc B) (X : Matrix (Fin N) (Fin N) ℂ) (z : GC N) :
    HasDerivAt (fun t => B (ent (matrixExpGL X t * z))) (fderiv ℝ B (ent z) fun a b => (X * z.val) a b) 0 :=
  HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (((h.sm.contDiffAt (isOpen_invertibleMatrixSet.mem_nhds (ent_mem z))).differentiableAt
    (by simp)).hasFDerivAt) (ent_curve X z) (by simp [expG_zero])
def dB (B : (Fin N → Fin N → ℂ) → ℂ) (Y : Fin N → Fin N → ℂ) (m : Fin N → Fin N → ℂ) : ℂ :=
  fderiv ℝ B m fun a b => (-(Matrix.of Y) * Matrix.of m) a b
theorem Sc.d (h : Sc B) (Y : Fin N → Fin N → ℂ) : Sc (dB B Y) := by
  refine ⟨?_, ?_⟩
  · refine ContDiffOn.clm_apply (h.sm.fderiv_of_isOpen isOpen_invertibleMatrixSet (by simp)) (ContDiff.contDiffOn ?_)
    refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiff.sum fun c _ => by fun_prop
  · obtain ⟨C, hC, h0⟩ := h.cs
    refine ⟨C, hC, fun x hx => ?_⟩
    have e := h.curve (-(Matrix.of Y)) x
    have c : ContinuousAt (fun t => matrixExpGL (-(Matrix.of Y)) t * x) 0 := ((continuous_expG _).mul continuous_const).continuousAt
    have ev : ∀ᶠ t in 𝓝 (0 : ℝ), matrixExpGL (-(Matrix.of Y)) t * x ∉ C := by
      refine c.eventually (hC.isClosed.isOpen_compl.mem_nhds ?_)
      simpa [expG_zero] using hx
    have z : (fun t => B (ent (matrixExpGL (-(Matrix.of Y)) t * x))) =ᶠ[𝓝 0] fun _ => 0 := ev.mono fun t ht => h0 _ ht
    have := e.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq z)
    exact this
end TwistedTraceFormula.S.SmoothKernelConvolution
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff Pointwise Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.SmoothKernelConvolution
open AutomorphicRepresentationsGL (matrixExpGL SmoothG)
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero expG_neg expG_val ent InvertibleMatrixSet ent_mem isOpen_invertibleMatrixSet exp_deriv continuous_expG)
open BlockUnipotentRadical (entryCoordinateExtension hat_ent LF)
variable {N : ℕ} {B : (Fin N → Fin N → ℂ) → ℂ}
variable {μ : Measure (GC N)} [μ.IsHaarMeasure] {f : GC N → ℂ}
theorem expG_neg_eq_expG_neg (X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : matrixExpGL X (-t) = matrixExpGL (-X) t :=
  Units.ext (by simp [expG_val])
theorem inv_step (X : Matrix (Fin N) (Fin N) ℂ) (g y : GC N) (s t : ℝ) :
    (g * matrixExpGL X s)⁻¹ * y = matrixExpGL (-X) (s - t) * ((g * matrixExpGL X t)⁻¹ * y) := by
  have e : matrixExpGL X s = matrixExpGL X t * matrixExpGL X (s - t) := by rw [← expG_add]; congr 1; ring
  rw [← expG_neg_eq_expG_neg, expG_neg, e]
  group
theorem Sc.hasDerivAt_cv_mul_expG (h : Sc B) (hf : Continuous f) (Y : Fin N → Fin N → ℂ) (g : GC N) :
    HasDerivAt (fun t => cv μ f B (g * matrixExpGL (Matrix.of Y) t)) (cv μ f (dB B Y) g) 0 := by
  have hd := h.d Y
  let X : Matrix (Fin N) (Fin N) ℂ := Matrix.of Y
  let F : ℝ → GC N → ℂ := fun t y => B (ent ((g * matrixExpGL X t)⁻¹ * y)) * f y
  let F' : ℝ → GC N → ℂ := fun t y => dB B Y (ent ((g * matrixExpGL X t)⁻¹ * y)) * f y
  have hW : IsCompact ((fun t => g * matrixExpGL X t) '' Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image (continuous_const.mul (continuous_expG X))
  obtain ⟨b, hb, hbd⟩ := hd.dom (μ := μ) hf hW
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F') (x₀ := (0 : ℝ))
    (s := Set.Icc (-1 : ℝ) 1) (bound := b) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t => (h.cf hf _).aestronglyMeasurable) (h.int hf (g * matrixExpGL X 0))
    ((hd.cf hf _).aestronglyMeasurable)
    (Eventually.of_forall fun y t ht => hbd _ ⟨t, ht, rfl⟩ y) hb (Eventually.of_forall fun y t ht => ?_)
  · have e0 : (∫ y, F' 0 y ∂μ) = cv μ f (dB B Y) g := by
      simp only [F', expG_zero, mul_one, cv]
    rw [e0] at key
    exact key.2
  · set z := (g * matrixExpGL X t)⁻¹ * y with hz
    have c := h.curve (-X) z
    have c2 : HasDerivAt (fun τ => B (ent (matrixExpGL (-X) τ * z))) (dB B Y (ent z)) (t - t) := by
      rw [sub_self]; exact c
    have c3 := (c2.comp_sub_const t t).mul_const (f y)
    refine c3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show B (ent ((g * matrixExpGL X s)⁻¹ * y)) * f y = _
    rw [inv_step X g y s t]
theorem dB_map_add (Y Y' m : Fin N → Fin N → ℂ) : dB B (Y + Y') m = dB B Y m + dB B Y' m := by
  simp only [dB]
  rw [← map_add]
  congr 1
  funext a b
  show (-(Matrix.of Y + Matrix.of Y') * Matrix.of m) a b = _
  rw [neg_add, add_mul]
  rfl
theorem dB_real_smul (c : ℝ) (Y m : Fin N → Fin N → ℂ) : dB B (c • Y) m = (c : ℂ) * dB B Y m := by
  simp only [dB]
  rw [← Complex.real_smul, ← map_smul]
  congr 1
  funext a b
  show (-(((c : ℂ)) • Matrix.of Y) * Matrix.of m) a b = c • (-(Matrix.of Y) * Matrix.of m) a b
  rw [← smul_neg, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
theorem lf (hf : Continuous f) : LF (𝕜 := ℂ) (ι := Fin N) (A := {B : (Fin N → Fin N → ℂ) → ℂ // Sc B})
    (fun α => cv μ f α.1) (fun α Y => ⟨dB α.1 Y, α.2.d Y⟩) where
  cont α := α.2.continuous_cv₂ hf
  der α Y g := α.2.hasDerivAt_cv_mul_expG hf Y g
  add α Y Y' g := by
    simp only [cv, dB_map_add, add_mul]
    exact integral_add ((α.2.d Y).int hf g) ((α.2.d Y').int hf g)
  smul α c Y g := by
    simp only [cv, dB_real_smul, mul_assoc]
    exact integral_const_mul _ _
theorem hat_sc {B : GC N → ℂ}
    (sm : ∀ x, ∃ F : Matrix (Fin N) (Fin N) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ᶠ y in 𝓝 x, B y = F (y : Matrix (Fin N) (Fin N) ℂ)) (cs : HasCompactSupport B) :
    Sc (entryCoordinateExtension B) := by
  classical
  refine ⟨fun m hm => ?_, tsupport B, cs, fun x hx => ?_⟩
  · let r : (Fin N → Fin N → ℂ) → GC N := fun m =>
      if h : m ∈ InvertibleMatrixSet ℂ (Fin N) then GeneralLinearGroup.mkOfDetNeZero (Matrix.of m) h else 1
    have rv : ∀ m (h : m ∈ InvertibleMatrixSet ℂ (Fin N)), (r m).val = Matrix.of m := fun m h => by simp only [r, dif_pos h]; rfl
    have rc' : Continuous fun x : InvertibleMatrixSet ℂ (Fin N) => r x.1 := by
      refine SymplecticTransfer.cont_gl (fun a b => ?_) fun a b => ?_
      · have c : Continuous fun x : InvertibleMatrixSet ℂ (Fin N) => x.1 a b :=
          (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
        refine c.congr fun x => ?_
        rw [rv _ x.2]; rfl
      · have c : Continuous fun x : InvertibleMatrixSet ℂ (Fin N) => (Matrix.of x.1)⁻¹ a b :=
          continuousOn_iff_continuous_domRestrict.1 (BlockUnipotentRadical.contDiffOn_matrix_inv_entry (𝕜 := ℂ) a b).continuousOn
        refine c.congr fun x => ?_
        rw [Matrix.coe_units_inv, rv _ x.2]
    have rc : ContinuousOn r (InvertibleMatrixSet ℂ (Fin N)) := continuousOn_iff_continuous_domRestrict.2 rc'
    have hn := isOpen_invertibleMatrixSet.mem_nhds hm
    have rat : ContinuousAt r m := rc.continuousAt hn
    obtain ⟨F, hF, ev⟩ := sm (r m)
    let e : (Fin N → Fin N → ℂ) ≃L[ℝ] Matrix (Fin N) (Fin N) ℂ := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    have c1 : ContDiff ℝ ∞ fun x => F (e x) := hF.comp e.contDiff
    refine (c1.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [rat.eventually ev, hn] with x hx hU
    have : entryCoordinateExtension B x = B (r x) := by simp only [entryCoordinateExtension, r, dif_pos hU]
    rw [this, hx, rv x hU]
    rfl
  · rw [hat_ent]; exact image_eq_zero_of_notMem_tsupport hx
theorem conv_int {B : GC N → ℂ}
    (sm : ∀ x, ∃ F : Matrix (Fin N) (Fin N) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ᶠ y in 𝓝 x, B y = F (y : Matrix (Fin N) (Fin N) ℂ)) (cs : HasCompactSupport B) (hf : Continuous f) (g : GC N) :
    Integrable (fun x => B x * f (g * x)) μ := by
  have c : Continuous B := by simpa only [hat_ent] using (hat_sc sm cs).cont
  exact (c.mul (hf.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport cs.mul_right
theorem conv_smooth {B : GC N → ℂ}
    (sm : ∀ x, ∃ F : Matrix (Fin N) (Fin N) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ᶠ y in 𝓝 x, B y = F (y : Matrix (Fin N) (Fin N) ℂ)) (cs : HasCompactSupport B) (hf : Continuous f) :
    SmoothG fun g => ∫ x, B x * f (g * x) ∂μ := by
  have L := (lf (μ := μ) hf).smooth ⟨entryCoordinateExtension B, hat_sc sm cs⟩
  convert L using 2 with g
  simp only [cv, hat_ent]
  have := integral_mul_left_eq_self (μ := μ) (fun y => B (g⁻¹ * y) * f y) g
  simpa using this
theorem smoothG_finset_sum₂ {T : Type} (s : Finset T) {h : T → GC N → ℂ} (H : ∀ q, SmoothG (h q)) :
    SmoothG fun g => ∑ q ∈ s, h q g := by
  choose F hF he using H
  exact ⟨fun x => ∑ q ∈ s, F q x, ContDiffOn.sum fun q _ => hF q, fun g => Finset.sum_congr rfl fun q _ => he q g⟩
end TwistedTraceFormula.S.SmoothKernelConvolution
end
end
section
open MeasureTheory
open scoped Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange
namespace IntervalMultiplierCutoff
theorem cut (c : ℝ → ℂ) (hc : Continuous c) (α β : ℝ) : ∃ B : ℝ → ℂ →L[ℝ] ℂ, Continuous B ∧ HasCompactSupport B ∧
    ∀ s ∈ Set.Ioc α β, ∀ v, B s v = c s * v := by
  obtain ⟨χ, h1, -, h3, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_Icc (a := α) (b := β))
    (isClosed_empty) (Set.disjoint_empty _)
  have hm : Continuous fun s => (χ s : ℂ) * c s := (Complex.continuous_ofReal.comp χ.continuous).mul hc
  have hs : HasCompactSupport fun s => (χ s : ℂ) * c s :=
    (h3.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_right
  refine ⟨fun s => ContinuousLinearMap.mul ℝ ℂ ((χ s : ℂ) * c s),
    (ContinuousLinearMap.mul ℝ ℂ).continuous.comp hm,
    hs.comp_left (g := fun w => ContinuousLinearMap.mul ℝ ℂ w) (map_zero _), fun s hs v => ?_⟩
  have : χ s = 1 := h1 (Set.Ioc_subset_Icc_self hs)
  simp [this]
theorem eqI {B : ℝ → ℂ →L[ℝ] ℂ} {c : ℝ → ℂ} {α β : ℝ} (hab : α ≤ β)
    (hB : ∀ s ∈ Set.Ioc α β, ∀ v, B s v = c s * v) (φ : ℝ → ℂ) :
    ∫ s in α..β, c s * φ s = ∫ s, B s (φ s) ∂(volume.restrict (Set.Ioc α β)) := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs => (hB s hs _).symm
end IntervalMultiplierCutoff
open IntervalMultiplierCutoff in
theorem parametricIntegralSmooth_holds : ParametricIntegralSmooth := by
  intro N Z0 f c α β hf hc hab
  obtain ⟨B, b1, b2, b3⟩ := cut c hc α β
  have g1 : Continuous fun s => (SymmetricComplexGL N).ex Z0 s := TwistedTraceFormula.ComplexConstantTerm.continuous_ex₂ Z0
  have g2 : Continuous fun _ : ℝ => (1 : GC N) := continuous_const
  have e : (fun y => ∫ s in α..β, c s * f ((SymmetricComplexGL N).ex Z0 s * y)) =
      fun y => ∫ s, B s (f ((SymmetricComplexGL N).ex Z0 s * y * 1)) ∂(volume.restrict (Set.Ioc α β)) := by
    funext y; simpa using eqI hab b3 fun s => f ((SymmetricComplexGL N).ex Z0 s * y)
  rw [e]
  refine ⟨hf.par _ b1 b2 g1 g2, fun Z y => ?_, fun Z y => ?_⟩
  · rw [hf.par_L _ b1 b2 g1 g2 Z y, eqI hab b3]
    simp only [mul_one]
  · rw [hf.par_R _ b1 b2 g1 g2 Z y, eqI hab b3]
    simp only [rightLieDerivative₂, mul_one, mul_assoc]
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
