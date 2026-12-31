import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
section
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg.CapelliOperatorCalculus
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def th : 𝕜 →+* ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Complex.ofReal_add]; ring
  map_mul' x y := by
    apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]
theorem fr0 (h : (RCLike.I : 𝕜) = 0) : Module.finrank ℝ 𝕜 = 1 :=
  (RCLike.realLinearIsometryEquiv h).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)
theorem fr1 (h : (RCLike.I : 𝕜) ≠ 0) : Module.finrank ℝ 𝕜 = 2 :=
  (RCLike.complexLinearIsometryEquiv (RCLike.I_eq_zero_or_im_I_eq_one.resolve_left h)).toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex
abbrev Sm (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := SmS 𝕜 (Fin n)
abbrev SmoothFunctionEnd (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := Module.End ℂ (Sm 𝕜 n)
def RightLieDerivative (X : SquareMatrix₇ n 𝕜) : SmoothFunctionEnd 𝕜 n := (lL X).codRestrict _ fun f => smoothG_lieDerivative f.2 X
theorem rightLieDerivative_add (X Y : SquareMatrix₇ n 𝕜) : RightLieDerivative (X + Y) = RightLieDerivative X + RightLieDerivative Y :=
  LinearMap.ext fun f => Subtype.ext ((lX f.2).map_add X Y)
theorem Rt_map_zero : RightLieDerivative (0 : SquareMatrix₇ n 𝕜) = 0 :=
  LinearMap.ext fun f => Subtype.ext (lX f.2).map_zero
theorem Rt_real_smul (c : ℝ) (X : SquareMatrix₇ n 𝕜) : RightLieDerivative (c • X) = (c : ℂ) • RightLieDerivative X :=
  LinearMap.ext fun f => Subtype.ext (by
    refine ((lX f.2).map_smul c X).trans ?_
    funext g
    simp [lX, RightLieDerivative, lL])
theorem Rt_commutator (X Y : SquareMatrix₇ n 𝕜) : RightLieDerivative X * RightLieDerivative Y - RightLieDerivative Y * RightLieDerivative X = RightLieDerivative (X * Y - Y * X) :=
  LinearMap.ext fun f => Subtype.ext (by
    show lD X (lD Y f.1) - lD Y (lD X f.1) = lD (X * Y - Y * X) f.1
    rw [LocalHarmonicAnalysis.Lr.F.lD_lD_eq_commutator_add f.2 Y X]
    exact add_sub_cancel_right _ _)
def dd (𝕜 : Type) [RCLike 𝕜] : ℂ := (Module.finrank ℝ 𝕜 : ℂ)⁻¹
def Q : SquareMatrix₇ n 𝕜 →+ SmoothFunctionEnd 𝕜 n := AddMonoidHom.mk' (fun X => dd 𝕜 • (RightLieDerivative X - Complex.I • RightLieDerivative ((RCLike.I : 𝕜) • X)))
  fun X Y => by simp only [smul_add, rightLieDerivative_add]; module
theorem Q_ap (X : SquareMatrix₇ n 𝕜) : Q X = dd 𝕜 • (RightLieDerivative X - Complex.I • RightLieDerivative ((RCLike.I : 𝕜) • X)) := rfl
theorem Q_val (X : SquareMatrix₇ n 𝕜) (f : Sm 𝕜 n) (g) :
    (Q X f).1 g = dd 𝕜 * (lD X f.1 g - Complex.I * lD ((RCLike.I : 𝕜) • X) f.1 g) := rfl
theorem aI {V : Type} [AddCommGroup V] [Module ℂ V] (a b : V) :
    b - Complex.I • (-a) = Complex.I • (a - Complex.I • b) := by
  rw [smul_sub, smul_neg, smul_smul, Complex.I_mul_I]; module
theorem Q_real (c : ℝ) (X : SquareMatrix₇ n 𝕜) : Q (c • X) = (c : ℂ) • Q X := by
  rw [Q_ap, Q_ap, smul_comm (RCLike.I : 𝕜) c X, Rt_real_smul, Rt_real_smul]; module
theorem Q_I (h : (RCLike.I : 𝕜) * RCLike.I = -1) (X : SquareMatrix₇ n 𝕜) : Q ((RCLike.I : 𝕜) • X) = Complex.I • Q X := by
  have e : RightLieDerivative ((RCLike.I : 𝕜) • (RCLike.I : 𝕜) • X) = -RightLieDerivative X := by
    rw [smul_smul, h, show (-1 : 𝕜) • X = (-1 : ℝ) • X by simp, Rt_real_smul]
    simp only [Complex.ofReal_neg, Complex.ofReal_one]
    exact neg_one_smul ℂ (RightLieDerivative X)
  rw [Q_ap, Q_ap, e, smul_comm Complex.I (dd 𝕜)]
  exact congrArg (dd 𝕜 • ·) (aI (V := SmoothFunctionEnd 𝕜 n) _ _)
theorem Q_0 (h : (RCLike.I : 𝕜) = 0) (X : SquareMatrix₇ n 𝕜) : Q X = RightLieDerivative X := by
  rw [Q_ap, h, zero_smul, Rt_map_zero, dd, fr0 h]; simp; exact sub_zero (RightLieDerivative X)
theorem Q_th (x : 𝕜) (X : SquareMatrix₇ n 𝕜) : Q (x • X) = th x • Q X := by
  have hx : x • X = (RCLike.re x : ℝ) • X + (RCLike.im x : ℝ) • (RCLike.I : 𝕜) • X := by
    have e : ∀ (c : ℝ) (Z : SquareMatrix₇ n 𝕜), c • Z = (c : 𝕜) • Z := fun c Z => by
      ext a b; simp only [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
    rw [e, e, smul_smul, ← add_smul, RCLike.re_add_im]
  rw [hx, map_add, Q_real, Q_real]
  show _ = ((RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I) • Q X
  rcases RCLike.I_mul_I (K := 𝕜) with h | h
  · simp [RCLike.im_eq_zero h x]
  · rw [Q_I h]; module
theorem commutator_holomorphicPart {A : Type} [Ring A] [Algebra ℂ A] (a a' b b' c c' : A) (h1 : a * b - b * a = c)
    (h2 : a' * b - b * a' = c') (h3 : a * b' - b' * a = c') (h4 : a' * b' - b' * a' = -c) :
    ((2⁻¹ : ℂ) • (a - Complex.I • a')) * ((2⁻¹ : ℂ) • (b - Complex.I • b')) -
      ((2⁻¹ : ℂ) • (b - Complex.I • b')) * ((2⁻¹ : ℂ) • (a - Complex.I • a')) =
      (2⁻¹ : ℂ) • (c - Complex.I • c') := by
  have k2 : (Complex.I • a') * b - b * (Complex.I • a') = Complex.I • c' := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h2]
  have k3 : a * (Complex.I • b') - (Complex.I • b') * a = Complex.I • c' := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h3]
  have k4 : (Complex.I • a') * (Complex.I • b') - (Complex.I • b') * (Complex.I • a') = c := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, ← smul_sub, h4]
    module
  generalize Complex.I • a' = p at *
  generalize Complex.I • b' = q at *
  generalize Complex.I • c' = r at *
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub]
  linear_combination (norm := module) (4⁻¹ : ℂ) • h1 - (4⁻¹ : ℂ) • k2 - (4⁻¹ : ℂ) • k3 + (4⁻¹ : ℂ) • k4
theorem lieOperator_commutator (X Y : SquareMatrix₇ n 𝕜) : Q X * Q Y - Q Y * Q X = Q (X * Y - Y * X) := by
  rcases eq_or_ne (RCLike.I : 𝕜) 0 with h | h
  · simp only [Q_0 h]; exact Rt_commutator X Y
  · have hd : dd 𝕜 = 2⁻¹ := by rw [dd, fr1 h]; norm_num
    have hi := RCLike.I_mul_I_of_nonzero h
    simp only [Q_ap, hd]
    refine commutator_holomorphicPart (A := SmoothFunctionEnd 𝕜 n) _ _ _ _ _ _ (Rt_commutator _ _) ?_ ?_ ?_
    · rw [Rt_commutator, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    · rw [Rt_commutator, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    · have e : ((RCLike.I : 𝕜) • X) * ((RCLike.I : 𝕜) • Y) - ((RCLike.I : 𝕜) • Y) * ((RCLike.I : 𝕜) • X) =
          (-1 : ℝ) • (X * Y - Y * X) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hi, ← smul_sub]; simp
      rw [Rt_commutator, e, Rt_real_smul]
      simp only [Complex.ofReal_neg, Complex.ofReal_one]
      exact neg_one_smul ℂ (RightLieDerivative (X * Y - Y * X))
abbrev ElementaryMatrixOperator (a b : Fin n) : SmoothFunctionEnd 𝕜 n := Q (single a b (1 : 𝕜))
theorem singleTerm₂ (a b c d : Fin n) : single a b (1 : 𝕜) * single c d (1 : 𝕜) = if b = c then single a d 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · ext p q
    simp only [Matrix.mul_apply, single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases h1 : e = b <;> by_cases h2 : e = c <;> simp_all [eq_comm]
theorem elementaryMatrixOperator_gl_relations : UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) := fun a b c d => by
  simp only [ElementaryMatrixOperator, lieOperator_commutator, singleTerm₂, map_sub]
  congr 1 <;> split_ifs <;> simp
theorem coe_Ee_eq_dE (a b : Fin n) (f : Sm 𝕜 n) : (ElementaryMatrixOperator a b f).1 = elementaryLieDerivative (.id _) a b f.1 := by
  funext g
  rw [Q_val, smul_single, smul_eq_mul, mul_one, elementaryLieDerivative, div_eq_inv_mul]
  rfl
theorem fold (σ : Equiv.Perm (Fin n)) (u : ℂ) (l : List (Fin n)) (f : Sm 𝕜 n) :
    ((l.map fun b => (ElementaryMatrixOperator (σ b) b : SmoothFunctionEnd 𝕜 n) + if σ b = b then algebraMap ℂ (SmoothFunctionEnd 𝕜 n) (u + ((n : ℂ) - 1) / 2 - b.val) else 0).prod f).1 =
      l.foldr (fun b f x => elementaryLieDerivative (MonoidHom.id (GL (Fin n) 𝕜)) (σ b) b f x +
        if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) f.1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.foldr_cons, ← ih]
    have aux (h : Sm 𝕜 n) : (((ElementaryMatrixOperator (σ b) b : SmoothFunctionEnd 𝕜 n) + if σ b = b then algebraMap ℂ (SmoothFunctionEnd 𝕜 n) (u + ((n : ℂ) - 1) / 2 - b.val) else 0) h).1 =
        fun x => elementaryLieDerivative (MonoidHom.id (GL (Fin n) 𝕜)) (σ b) b h.1 x +
          if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * h.1 x else 0 := by
      funext x
      split_ifs
      · show (ElementaryMatrixOperator (σ b) b h).1 x + (u + ((n : ℂ) - 1) / 2 - b.val) * h.1 x = _
        rw [coe_Ee_eq_dE]
      · show (ElementaryMatrixOperator (σ b) b h).1 x + 0 = _
        rw [coe_Ee_eq_dE]
    exact aux _
theorem capelliColumnDet_elementaryMatrixOperator_val (u : ℂ) (f : Sm 𝕜 n) : (capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u f).1 = capelli (.id _) u f.1 := by
  have key (z : ℤ) (P : SmoothFunctionEnd 𝕜 n) (g) : ((z • P) f).1 g = (z : ℂ) * (P f).1 g := by
    rw [← Int.cast_smul_eq_zsmul ℂ z P]; rfl
  funext g
  simp only [capelliColumnDet, capelli]
  rw [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [key, fold]
theorem rightTranslate_lieOperator (k : GL (Fin n) 𝕜) (X : SquareMatrix₇ n 𝕜) (f : Sm 𝕜 n) :
    rt k (Q X f).1 = (Q (k.val * X * k⁻¹.val) ⟨rt k f.1, smoothG_rightTranslate f.2 k⟩).1 := by
  funext x
  show (Q X f).1 (x * k) = _
  rw [Q_val, Q_val]
  show dd 𝕜 * (rt k (lD X f.1) x - Complex.I * rt k (lD ((RCLike.I : 𝕜) • X) f.1) x) = _
  rw [rt_lD_eq_lD_conj, rt_lD_eq_lD_conj]
  have : k.val * ((RCLike.I : 𝕜) • X) * k⁻¹.val = (RCLike.I : 𝕜) • (k.val * X * k⁻¹.val) := by
    simp only [mul_smul_comm, smul_mul_assoc]
  rw [this]
theorem cj (g : GL (Fin n) 𝕜) (a b : Fin n) : g.val * single a b (1 : 𝕜) * g⁻¹.val =
    ∑ c, ∑ d, (g.val c a * g⁻¹.val b d) • single c d (1 : 𝕜) := by
  have e (c d) : (g.val * single a b (1 : 𝕜) * g⁻¹.val) c d = g.val c a * g⁻¹.val b d := by
    simp [Matrix.mul_apply, single_apply, ite_and, Finset.sum_ite_eq]
  conv_lhs => rw [matrix_eq_sum_single (g.val * single a b (1 : 𝕜) * g⁻¹.val)]
  simp only [e, smul_single, smul_eq_mul, mul_one]
def ev (f : Sm 𝕜 n) : SmoothFunctionEnd 𝕜 n →+ (GL (Fin n) 𝕜 → ℂ) := AddMonoidHom.mk' (fun P => (P f).1) fun _ _ => rfl
theorem rt_dE_eq_sum (g : GL (Fin n) 𝕜) (a b : Fin n) (f : GL (Fin n) 𝕜 → ℂ) (hf : SmoothG f) :
    rt g (elementaryLieDerivative (.id _) a b f) = ∑ c, ∑ d, (th (g.val c a) * th (g⁻¹.val b d)) • elementaryLieDerivative (.id _) c d (rt g f) := by
  have h1 := coe_Ee_eq_dE a b (⟨f, hf⟩ : Sm 𝕜 n)
  have h2 := rightTranslate_lieOperator g (single a b (1 : 𝕜)) ⟨f, hf⟩
  simp only at h1 h2
  rw [← h1, h2, cj]
  show ev _ (Q _) = _
  simp only [map_sum, Q_th, map_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  exact congrArg ((th (g.val c a) * th (g⁻¹.val b d)) • ·) (coe_Ee_eq_dE c d (⟨rt g f, smoothG_rightTranslate hf g⟩ : Sm 𝕜 n))
end RamanujanSelberg.CapelliOperatorCalculus
end
end
section
noncomputable section
theorem RamanujanSelberg.capCalc : RamanujanSelberg.CapCalc := fun 𝕜 _ n =>
  ⟨AutomorphicRepresentationsGL.Loc.SmS 𝕜 (Fin n), RamanujanSelberg.CapelliOperatorCalculus.ElementaryMatrixOperator, RamanujanSelberg.CapelliOperatorCalculus.th, fun _ => Iff.rfl, fun a b f => RamanujanSelberg.CapelliOperatorCalculus.coe_Ee_eq_dE a b f,
    RamanujanSelberg.CapelliOperatorCalculus.elementaryMatrixOperator_gl_relations, fun u f => RamanujanSelberg.CapelliOperatorCalculus.capelliColumnDet_elementaryMatrixOperator_val u f, fun g f hf => AutomorphicRepresentationsGL.Loc.smoothG_rightTranslate hf g,
    fun g a b f hf => RamanujanSelberg.CapelliOperatorCalculus.rt_dE_eq_sum g a b f hf⟩
end
end
