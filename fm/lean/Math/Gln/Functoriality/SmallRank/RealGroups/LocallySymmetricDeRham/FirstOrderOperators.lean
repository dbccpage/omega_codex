import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Defs
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
import Gln.Functoriality.SmallRank.RealGroups.RelativeLieCohomology.FockSpaceCalculus
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FlowProjection
import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.Statement
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FirstOrderOperators
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)

abbrev ComplexExteriorCoeffs (ι : Type) := Finset ι → ℂ
abbrev ComplexExteriorMatrix (ι : Type) := Matrix (Finset ι) (Finset ι) ℂ
def mvL (M : ComplexExteriorMatrix ι) : ComplexExteriorCoeffs ι →L[ℝ] ComplexExteriorCoeffs ι := LinearMap.toContinuousLinearMap ((Matrix.mulVecLin M).restrictScalars ℝ)
@[simp] theorem mulVecCLM_apply₂ (M : ComplexExteriorMatrix ι) (v) : mvL M v = M *ᵥ v := rfl
def csL (s : ℂ) : ComplexExteriorCoeffs ι →L[ℝ] ComplexExteriorCoeffs ι := LinearMap.toContinuousLinearMap
  { toFun := fun v => s • v, map_add' := smul_add s, map_smul' := fun r v => smul_comm s r v }
@[simp] theorem complexSmulCLM_apply (s : ℂ) (v : ComplexExteriorCoeffs ι) : csL s v = s • v := rfl
theorem mv_sum {J : Type} (M : ComplexExteriorMatrix ι) (s : Finset J) (f : J → ComplexExteriorCoeffs ι) : M *ᵥ ∑ i ∈ s, f i = ∑ i ∈ s, M *ᵥ f i :=
  map_sum (Matrix.mulVecLin M) f s
theorem sum_mv {J : Type} (s : Finset J) (F : J → ComplexExteriorMatrix ι) (v : ComplexExteriorCoeffs ι) : (∑ i ∈ s, F i) *ᵥ v = ∑ i ∈ s, F i *ᵥ v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Matrix.add_mulVec, ih]
theorem map_ofReal_mul₂ {m : Type} [Fintype m] (M N : Matrix m m ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := Matrix.map_mul (f := Complex.ofRealHom)
theorem real_smul_eq_ofReal_smul (r : ℝ) (v : ComplexExteriorCoeffs ι) : r • v = (r : ℂ) • v := by ext P; simp
def dir (E : ι → ComplexExteriorMatrix ι) (c : Frm G Gf ι) : Frm G Gf ι := fun x => ∑ i, E i *ᵥ dRight S (S.Y i) c x
theorem dExt_eq (c : Frm G Gf ι) : dExt S c = dir S (eps ℂ) c := rfl
theorem dCod_eq (c : Frm G Gf ι) : dCod S c = dir S (fun i => -(eps ℂ i)ᵀ) c := by
  funext x; simp [dCod, dir, Matrix.neg_mulVec]
variable {S} {E : ι → ComplexExteriorMatrix ι} {c c' : Frm G Gf ι} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
abbrev sl (c : Frm G Gf ι) (y : Gf) : G → ComplexExteriorCoeffs ι := fun x => c (x, y)
theorem dRight_eq (Z : S.g) (c : Frm G Gf ι) (x : G × Gf) : dRight S Z c x = UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (sl c x.2) x.1 := rfl
theorem hd (h : IsSmoothForm₂ S c) (Z : S.g) (x : G × Gf) :
    HasDerivAt (fun t => c (x.1 * S.ex Z t, x.2)) (dRight S Z c x) 0 := (h x.2).hR Z x.1
theorem dR_exteriorCLM_comp {φ : G → ComplexExteriorCoeffs ι} (h : IsLocallySmoothRestriction S.toLG φ) (T : ComplexExteriorCoeffs ι →L[ℝ] ComplexExteriorCoeffs ι) (Z : S.g) (x : G) :
    UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (fun z => T (φ z)) x = T (UnitaryBaseChange.rightLieDerivative₂ S.toLG Z φ x) :=
  (T.hasFDerivAt.comp_hasDerivAt 0 (h.hR Z x)).deriv
theorem isSmoothForm_dir (h : IsSmoothForm₂ S c) : IsSmoothForm₂ S (dir S E c) := fun y =>
  IsLocallySmoothRestriction.sum _ fun i => ((h y).smooth_rightLieDerivative (S.Y i)).comp (mvL (E i)).contDiff
theorem dRight_add (h : IsSmoothForm₂ S c) (h' : IsSmoothForm₂ S c') (s : ℂ) (Z : S.g) (x : G × Gf) :
    dRight S Z (s • c + c') x = s • dRight S Z c x + dRight S Z c' x :=
  (((hd h Z x).const_smul s).add (hd h' Z x)).deriv
theorem dir_add (h : IsSmoothForm₂ S c) (h' : IsSmoothForm₂ S c') (s : ℂ) : dir S E (s • c + c') = s • dir S E c + dir S E c' := by
  funext x
  simp only [dir, dRight_add h h', Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    Finset.smul_sum]
theorem isSmoothForm_smul_add (h : IsSmoothForm₂ S c) (h' : IsSmoothForm₂ S c') (s : ℂ) : IsSmoothForm₂ S (s • c + c') := fun y =>
  ((h y).comp (csL s).contDiff).add (h' y)
theorem eqv_add (h : IsEquivariantForm₃ S Γ L c) (h' : IsEquivariantForm₃ S Γ L c') (s : ℂ) : IsEquivariantForm₃ S Γ L (s • c + c') where
  eqK k hk x := by simp [Matrix.mulVec_add, Matrix.mulVec_smul, h.eqK k hk x, h'.eqK k hk x]
  inv γ hγ x := by simp [h.inv γ hγ x, h'.inv γ hγ x]
  lev u x := by simp [h.lev u x, h'.lev u x, smul_add, smul_comm s]
def Cov (S : Sym G A ι κ) (E : ι → ComplexExteriorMatrix ι) : Prop := ∀ k ∈ S.K, ∀ j,
  complexify₂ (Lam (S.adp k)) * E j = (∑ i, ((S.adp k i j : ℝ) : ℂ) • E i) * complexify₂ (Lam (S.adp k))
theorem alg (Λ : ComplexExteriorMatrix ι) (A' : Matrix ι ι ℂ) (h : ∀ j, Λ * E j = (∑ i, A' i j • E i) * Λ) (ho : A' * A'ᵀ = 1) (D : ι → ComplexExteriorCoeffs ι) :
    Λ *ᵥ ∑ j, E j *ᵥ ∑ a, A' a j • D a = ∑ i, E i *ᵥ (Λ *ᵥ D i) := by
  have s1 : ∀ j w, Λ *ᵥ (E j *ᵥ w) = ∑ i, A' i j • (E i *ᵥ (Λ *ᵥ w)) := fun j w => by
    rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, sum_mv]
    simp [Matrix.smul_mulVec]
  rw [mv_sum]
  simp_rw [s1, mv_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have e : ∀ a, ∑ j, A' i j * A' a j = (1 : Matrix ι ι ℂ) i a := fun a => by rw [← ho]; simp [Matrix.mul_apply]
  simp [e, Matrix.one_apply]
theorem eqv_dir (hE : Cov S E) (h : Form S Γ L c) : IsEquivariantForm₃ S Γ L (dir S E c) where
  eqK k hk := by
    rintro ⟨x, y⟩
    have hφ := h.2 y
    have h1 : ∀ j, UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y j) (sl c y) (x * k) =
        ∑ a, ((S.adp k a j : ℝ) : ℂ) • UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y a) (fun z => sl c y (z * k)) x := fun j => by
      simpa only [real_smul_eq_ofReal_smul] using hφ.dR_mul_right_eq_sum k (S.adjointNoncompactEq k hk j) x
    have hs : IsLocallySmoothRestriction S.toLG fun z => sl c y (z * k) := hφ.shR k
    have h2 : ∀ a, UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y a) (sl c y) x =
        complexify₂ (Lam (S.adp k)) *ᵥ UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y a) (fun z => sl c y (z * k)) x := fun a => by
      have : sl c y = fun z => mvL (complexify₂ (Lam (S.adp k))) (sl c y (z * k)) := by
        funext z; exact (h.1.eqK k hk (z, y)).symm
      exact (congrArg (fun f => UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y a) f x) this).trans (dR_exteriorCLM_comp hs _ _ _)
    have ho : ((S.adp k).map Complex.ofReal) * ((S.adp k).map Complex.ofReal)ᵀ = 1 := by
      rw [← Matrix.transpose_map, ← map_ofReal_mul₂, S.adjointP_orthogonal' hk]; simp
    show complexify₂ (Lam (S.adp k)) *ᵥ ∑ j, E j *ᵥ UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y j) (sl c y) (x * k) = ∑ i, E i *ᵥ UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) (sl c y) x
    simp only [h1, h2]
    exact alg _ ((S.adp k).map Complex.ofReal) (hE k hk) ho _
  inv γ hγ x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (fun t => c ((γ * x).1 * S.ex (S.Y i) t, (γ * x).2)) = fun t => c (x.1 * S.ex (S.Y i) t, x.2) := by
      funext t
      rw [← h.1.inv γ hγ (x.1 * S.ex (S.Y i) t, x.2)]
      congr 1
      simp [Prod.ext_iff, mul_assoc]
    simp only [dRight, this]
  lev u x := by
    have e : sl c (x.2 * u) = fun z => csL (L.χ u : ℂ) (sl c x.2 z) := by
      funext z; exact h.1.lev u (z, x.2)
    simp only [dir, Finset.smul_sum, ← Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    show UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) (sl c (x.2 * u)) x.1 = _
    rw [e, dR_exteriorCLM_comp (h.2 x.2)]
    rfl
theorem exteriorPower_mul_eps_transpose {R : Type} [CommRing R] (a : Matrix ι ι R) (ha : aᵀ * a = 1) (l : ι) :
    Lam a * (eps R l)ᵀ = (∑ j, a j l • (eps R j)ᵀ) * Lam a := by
  have e : ∀ j, (eps R j)ᵀ * Lam a = Lam a * ∑ i, a j i • (eps R i)ᵀ := fun j => by
    have := congrArg Matrix.transpose (Lam_eps aᵀ j)
    simpa [Matrix.transpose_mul, Lam_transpose, Matrix.transpose_sum, Matrix.transpose_smul] using this
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc, e]
  simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have e2 : ∀ i, ∑ j, a j l * a j i = (1 : Matrix ι ι R) l i := fun i => by rw [← ha]; simp [Matrix.mul_apply]
  simp [e2, Matrix.one_apply]
theorem complexify_Lam (a : Matrix ι ι ℝ) : complexify₂ (Lam a) = Lam (a.map Complex.ofReal) := Lam_map Complex.ofRealHom a
theorem cov_eps : Cov S (eps ℂ) := fun k hk j => by
  rw [complexify_Lam, Lam_eps]
  rfl
theorem cov_neg_eps_transpose : Cov S (fun i => -(eps ℂ i)ᵀ) := fun k hk j => by
  have ho : ((S.adp k).map Complex.ofReal)ᵀ * ((S.adp k).map Complex.ofReal) = 1 := by
    rw [← Matrix.transpose_map, ← map_ofReal_mul₂, S.adjointP_orthogonal k hk]; simp
  rw [complexify_Lam, mul_neg, exteriorPower_mul_eps_transpose _ ho]
  simp [Finset.sum_neg_distrib]
theorem dRight_apply_eq_zero (h : IsSmoothForm₂ S c) {P : Finset ι} (hz : ∀ x, c x P = 0) (Z : S.g) (x : G × Gf) : dRight S Z c x P = 0 := by
  have := hasDerivAt_pi.1 (FirstOrderOperators.hd h Z x) P
  simp only [hz] at this
  exact this.unique (hasDerivAt_const _ _)
theorem deg_d {k : ℕ} (h : IsSmoothForm₂ S c) (hc : HasDegree₂ k c) : HasDegree₂ (k + 1) (dExt S c) := fun x P hP => by
  simp only [dExt, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun Q _ => ?_
  by_cases e : eps ℂ i P Q = 0
  · simp [e]
  · have := eps_deg i P Q e
    rw [dRight_apply_eq_zero h (fun x => hc x Q (by omega))]; simp
theorem deg_c {k : ℕ} (h : IsSmoothForm₂ S c) (hc : HasDegree₂ k c) (x) {P : Finset ι} (hP : P.card + 1 ≠ k) : dCod S c x P = 0 := by
  simp only [dCod, Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_eq_zero fun Q _ => ?_
  by_cases e : eps ℂ i Q P = 0
  · simp [e]
  · have := eps_deg i Q P e
    rw [dRight_apply_eq_zero h (fun x => hc x Q (by omega))]; simp
theorem form_degree_component (h : Form S Γ L c) (k : ℕ) : Form S Γ L fun x P => if P.card = k then c x P else 0 := by
  have z : ∀ (a : Matrix ι ι ℝ) (P Q : Finset ι), P.card ≠ Q.card → complexify₂ (Lam a) P Q = 0 := fun a P Q e => by
    simp [Matrix.map_apply, Lam_deg _ P Q e]
  refine ⟨⟨fun kk hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => IsLocallySmoothRestriction.pi fun P => ?_⟩
  · funext P
    have e := congrFun (h.1.eqK kk hk x) P
    simp only [Matrix.mulVec, dotProduct] at e ⊢
    by_cases hP : P.card = k
    · rw [if_pos hP, ← e]
      refine Finset.sum_congr rfl fun Q _ => ?_
      by_cases hQ : Q.card = k
      · simp [hQ]
      · rw [z _ P Q (by omega)]; simp [hQ]
    · rw [if_neg hP]
      refine Finset.sum_eq_zero fun Q _ => ?_
      by_cases hQ : Q.card = k
      · rw [z _ P Q (by omega)]; simp
      · simp [hQ]
  · funext P; simp only [h.1.inv γ hγ x]
  · funext P
    simp only [h.1.lev u x, Pi.smul_apply]
    split_ifs <;> simp
  · by_cases hP : P.card = k
    · simpa [hP] using (h.2 y).app P
    · simpa [hP] using smooth_const_lieGroup (L := S.toLG) (0 : ℂ)
end FirstOrderOperators
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace DifferentialSquareZero
open FirstOrderOperators
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)

variable {c : Frm G Gf ι} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
abbrev RealExteriorMatrix₂ (ι : Type) := Matrix (Finset ι) (Finset ι) ℝ
def Cx : RealExteriorMatrix₂ ι →+* ComplexExteriorMatrix ι := Complex.ofRealHom.mapMatrix
theorem Cx_eq_complexify (M : RealExteriorMatrix₂ ι) : Cx M = complexify₂ M := rfl
theorem Cx_real_smul (r : ℝ) (M : RealExteriorMatrix₂ ι) : Cx (r • M) = (r : ℂ) • Cx M := by ext P Q; simp [Cx]
theorem Cx_eps_eq (i : ι) : Cx (eps ℝ i) = eps ℂ i := eps_map Complex.ofRealHom i
theorem Cx_neg_eps_transpose (i : ι) : Cx (-(eps ℝ i)ᵀ) = -(eps ℂ i)ᵀ := by
  rw [← Cx_eps_eq]; ext P Q; simp [Cx]
theorem comm_omega (a : Matrix ι ι ℝ) (ha : aᵀ = -a) :
    dLam a * (∑ i, ∑ j, a i j • (eps ℝ i * eps ℝ j)) = (∑ i, ∑ j, a i j • (eps ℝ i * eps ℝ j)) * dLam a := by
  have an : ∀ i j, a j i = -a i j := fun i j => congrFun (congrFun ha i) j
  have cm : ∀ i j, dLam a * (eps ℝ i * eps ℝ j) = (eps ℝ i * eps ℝ j) * dLam a +
      ((∑ l, a l i • eps ℝ l) * eps ℝ j + eps ℝ i * ∑ l, a l j • eps ℝ l) := fun i j => by
    have h1 := eq_add_of_sub_eq' (dLam_eps a i)
    have h2 := eq_add_of_sub_eq' (dLam_eps a j)
    rw [← mul_assoc, h1, add_mul, mul_assoc, h2, mul_add, mul_assoc]
    abel
  have t1 : ∑ i, ∑ j, a i j • ((∑ l, a l i • eps ℝ l) * eps ℝ j) = 0 := by
    have := EulerPoincareKernelHomotopy.anti_sum (fun l j => ∑ i, a i j * a l i) (fun l j =>
      Finset.sum_congr rfl fun i _ => by rw [an i j, an i l]; ring) 1
    rw [← this]
    simp only [Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul, mul_one, Finset.sum_smul, mul_smul_comm]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => Finset.sum_comm))
  have t2 : ∑ i, ∑ j, a i j • (eps ℝ i * ∑ l, a l j • eps ℝ l) = 0 := by
    have := EulerPoincareKernelHomotopy.anti_sum (fun i l => ∑ j, a i j * a l j) (fun i l =>
      Finset.sum_congr rfl fun j _ => by ring) 1
    rw [← this]
    simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul, mul_one, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, cm, smul_add, Finset.sum_add_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum] at t1 t2 ⊢
  rw [t1, t2]; simp
theorem omega_d : ∑ a, (∑ i, ∑ j, S.c a i j • (eps ℝ i * eps ℝ j)) * dLam (S.c a) = 0 := by
  simp only [← comm_omega _ (S.c_anti _)]
  exact EulerPoincareKernelHomotopy.dLam_omega
theorem omega_c : ∑ a, (∑ i, ∑ j, S.c a i j • (-(eps ℝ i)ᵀ * -(eps ℝ j)ᵀ)) * dLam (S.c a) = 0 := by
  have := congrArg Matrix.transpose (EulerPoincareKernelHomotopy.dLam_omega (S := S))
  rw [Matrix.transpose_sum, Matrix.transpose_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (dLam (S.c a))ᵀ = -dLam (S.c a) := by rw [← dLam_transpose, S.c_anti]; simp [dLam]
  rw [Matrix.transpose_mul, h1, mul_neg, ← neg_mul]
  congr 1
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul, neg_mul, mul_neg, neg_neg,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : S.c a j i = -S.c a i j := congrFun (congrFun (S.c_anti a) i) j
  rw [this]; simp
theorem hasDerivAt_complexify_mulVec {M : ℝ → RealExteriorMatrix₂ ι} {D : RealExteriorMatrix₂ ι} {t : ℝ} (hM : HasDerivAt M D t) (v : ComplexExteriorCoeffs ι) :
    HasDerivAt (fun t => complexify₂ (M t) *ᵥ v) (complexify₂ D *ᵥ v) t := by
  refine hasDerivAt_pi.2 fun P => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact HasDerivAt.fun_sum fun Q _ => ((EulerPoincareKernelHomotopy.hasDerivAt_ent hM P Q).ofReal_comp).mul_const (v Q)
variable {S}
theorem dR_compactGenerator_eq_neg (h : Form S Γ L c) (a : κ) (x : G) (y : Gf) :
    UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.X a) (sl c y) x = -(complexify₂ (dLam (S.c a)) *ᵥ c (x, y)) := by
  have e : ∀ t, sl c y (x * S.ex (S.X a) t) = complexify₂ (Lam (S.adp (S.ex (S.X a) t)⁻¹)) *ᵥ c (x, y) := fun t => by
    have hk := S.exK a t
    have := h.1.eqK _ hk (x, y)
    rw [← this, Matrix.mulVec_mulVec, ← map_ofReal_mul₂, ← Lam_mul, ← S.adjointMatrix_mul₃ (S.K.inv_mem hk) hk, inv_mul_cancel, S.adjointMatrix_one₂,
      Lam_one]
    simp
  have hl := EulerPoincareKernelHomotopy.hasDerivAt_Lam₂ (EulerPoincareKernelHomotopy.hasDerivAt_adp_ex_inv (S := S) a)
  simp only [S.toLG.ex_zero, inv_one, S.adjointMatrix_one₂, EulerPoincareKernelHomotopy.dL_one_eq_dLam] at hl
  have h3 := (hasDerivAt_complexify_mulVec hl (c (x, y))).deriv
  have n : dLam (-S.c a) = -dLam (S.c a) := by simp [dLam]
  have n2 : complexify₂ (-dLam (S.c a)) = -complexify₂ (dLam (S.c a)) := by ext P Q; simp
  rw [n, n2, Matrix.neg_mulVec] at h3
  rw [← h3]
  exact congrArg (fun f : ℝ → ComplexExteriorCoeffs ι => deriv f 0) (funext e)
theorem dR_finset_sum₂ {J : Type} (s : Finset J) {f : J → G → ComplexExteriorCoeffs ι} (hf : ∀ j ∈ s, IsLocallySmoothRestriction S.toLG (f j)) (Z : S.g) (x : G) :
    UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (fun z => ∑ j ∈ s, f j z) x = ∑ j ∈ s, UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (f j) x :=
  (HasDerivAt.fun_sum fun j hj => (hf j hj).hR Z x).deriv
theorem dir_dir (e : ι → RealExteriorMatrix₂ ι) (ha : ∀ i j, e i * e j = -(e j * e i))
    (hw : ∑ a, (∑ i, ∑ j, S.c a i j • (e i * e j)) * dLam (S.c a) = 0) (h : Form S Γ L c) :
    dir S (fun i => Cx (e i)) (dir S (fun i => Cx (e i)) c) = 0 := by
  funext ⟨x, y⟩
  have hφ := h.2 y
  let R2 : ι → ι → ComplexExteriorCoeffs ι := fun i j => UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) (UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y j) (sl c y)) x
  let M : ι → ι → ComplexExteriorMatrix ι := fun i j => Cx (e i * e j)
  have hM : ∀ i j, M j i = -M i j := fun i j => by simp only [M]; rw [ha, map_neg]
  have s1 : dir S (fun i => Cx (e i)) (dir S (fun i => Cx (e i)) c) (x, y) = ∑ i, ∑ j, M i j *ᵥ R2 i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : dRight S (S.Y i) (dir S (fun i => Cx (e i)) c) (x, y) = ∑ j, Cx (e j) *ᵥ R2 i j := by
      refine (dR_finset_sum₂ _ (f := fun j z => mvL (Cx (e j)) (UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y j) (sl c y) z))
        (fun j _ => (hφ.smooth_rightLieDerivative (S.Y j)).comp (mvL (Cx (e j))).contDiff) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      exact dR_exteriorCLM_comp (hφ.smooth_rightLieDerivative (S.Y j)) (mvL _) _ _
    rw [this, mv_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_mulVec]; simp only [M, map_mul]
  let T' := ∑ i, ∑ j, -(M i j *ᵥ R2 j i)
  have hT : ∑ i, ∑ j, M i j *ᵥ R2 i j = T' := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hM i j, Matrix.neg_mulVec]
  have hb : ∀ i j, R2 i j - R2 j i = ∑ a, ((S.c a i j : ℝ) : ℂ) • -(complexify₂ (dLam (S.c a)) *ᵥ c (x, y)) := fun i j => by
    have := hφ.dR_commutator (S.brYY i j) x
    simpa only [real_smul_eq_ofReal_smul, dR_compactGenerator_eq_neg h] using this
  have h2 : (∑ i, ∑ j, M i j *ᵥ R2 i j) + ∑ i, ∑ j, M i j *ᵥ R2 i j = 0 := by
    nth_rw 2 [hT]
    simp only [T', ← Finset.sum_add_distrib, ← sub_eq_add_neg, ← Matrix.mulVec_sub, hb]
    have hw' := congrArg (fun W => Cx W *ᵥ c (x, y))
      ((Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)).symm.trans
        (show ∑ a, ∑ i, ∑ j, S.c a i j • (e i * e j * dLam (S.c a)) = 0 by simpa only [Finset.sum_mul, smul_mul_assoc] using hw) :
        ∑ i, ∑ j, ∑ a, S.c a i j • (e i * e j * dLam (S.c a)) = 0)
    simp only [map_sum, Cx_real_smul, sum_mv, map_zero, Matrix.zero_mulVec, Matrix.smul_mulVec] at hw'
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    rw [← hw']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mv_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [M, Matrix.mulVec_smul, Matrix.mulVec_neg, smul_neg, neg_neg, map_mul, Matrix.mulVec_mulVec, Cx_eq_complexify]
  have h3 : (2 : ℂ) • ∑ i, ∑ j, M i j *ᵥ R2 i j = 0 := by rw [two_smul]; exact h2
  rw [s1]
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
theorem dExt_dExt_eq_zero (h : Form S Γ L c) : dExt S (dExt S c) = 0 := by
  have e : (fun i => Cx (eps ℝ i)) = eps (ι := ι) ℂ := funext Cx_eps_eq
  have := dir_dir (fun i => eps ℝ i) EulerPoincareKernelHomotopy.eps_ac (omega_d S) h
  rw [dExt_eq, dExt_eq]
  simpa only [e] using this
theorem cc_zero (h : Form S Γ L c) : dCod S (dCod S c) = 0 := by
  have e : (fun i => Cx (-(eps ℝ i)ᵀ)) = fun i : ι => -(eps ℂ i)ᵀ := funext Cx_neg_eps_transpose
  have := dir_dir (fun i => -(eps ℝ i)ᵀ) (fun i j => by
    have := congrArg Matrix.transpose (EulerPoincareKernelHomotopy.eps_ac (ι := ι) j i)
    simpa [Matrix.transpose_mul] using this) (omega_c S) h
  simp only [e] at this
  rw [dCod_eq, dCod_eq]
  exact this
end DifferentialSquareZero
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace RightDerivativeContinuity
open FirstOrderOperators DifferentialSquareZero
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)

variable {S} {E : ι → ComplexExteriorMatrix ι} {c c' : Frm G Gf ι} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
def Van (S : Sym G A ι κ) (c : Frm G Gf ι) (x : G × Gf) : Prop := c x = 0 ∧ ∀ i, dRight S (S.Y i) c x = 0
theorem ex_small {Z : S.g} {x : G × Gf} (h : dRight S Z c x ≠ 0) : ∃ t ∈ Set.Icc (-1 : ℝ) 1, c (x.1 * S.ex Z t, x.2) ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h ?_
  have : (fun t => c (x.1 * S.ex Z t, x.2)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with t ht using hn t ht
  simpa [dRight] using this.deriv_eq
theorem cpt_van (h : HasCompactSupportMod Γ c) : ∃ Q, IsCompact Q ∧ ∀ x, ¬Van S c x → ∃ γ ∈ Γ, ∃ q ∈ Q, x = γ * q := by
  obtain ⟨Q, hQ, hs⟩ := h
  let f : ι → (G × Gf) × ℝ → G × Gf := fun i p => p.1 * (S.ex (S.Y i) (-p.2), 1)
  have hf : ∀ i, Continuous (f i) := fun i => by
    have := S.toLG.ex_cont (S.Y i)
    fun_prop
  refine ⟨Q ∪ ⋃ i, f i '' (Q ×ˢ Set.Icc (-1 : ℝ) 1), hQ.union (isCompact_iUnion fun i =>
    (hQ.prod isCompact_Icc).image (hf i)), fun x hx => ?_⟩
  by_cases h0 : c x = 0
  · have : ∃ i, dRight S (S.Y i) c x ≠ 0 := by
      by_contra hn; push Not at hn; exact hx ⟨h0, hn⟩
    obtain ⟨i, hi⟩ := this
    obtain ⟨t, ht, hc⟩ := ex_small hi
    obtain ⟨γ, hγ, q, hq, e⟩ := hs _ hc
    refine ⟨γ, hγ, f i (q, t), Or.inr (Set.mem_iUnion.2 ⟨i, ⟨_, ⟨hq, ht⟩, rfl⟩⟩), ?_⟩
    simp only [f]
    rw [← mul_assoc, ← e]
    have : S.ex (S.Y i) t * S.ex (S.Y i) (-t) = 1 := by rw [← S.toLG.ex_add]; simp [S.toLG.ex_zero]
    ext <;> simp [mul_assoc, this]
  · obtain ⟨γ, hγ, q, hq, e⟩ := hs _ h0
    exact ⟨γ, hγ, q, Or.inl hq, e⟩
theorem van_dir {x : G × Gf} (h : Van S c x) : dir S E c x = 0 := by simp [dir, h.2]
theorem cpt_dir (h : HasCompactSupportMod Γ c) : HasCompactSupportMod Γ (dir S E c) := by
  obtain ⟨Q, hQ, hs⟩ := cpt_van (S := S) h
  exact ⟨Q, hQ, fun x hx => hs x fun hv => hx (van_dir hv)⟩
theorem tr_eq (t : MonoidAlgebra ℂ Gf) (f : Gf → ComplexExteriorCoeffs ι) (y : Gf) :
    ArithmeticGroupCohomology.transl _ t f y = ∑ h ∈ t.coeff.support, t.coeff h • f (y * h) := by
  rw [ArithmeticGroupCohomology.transl, MonoidAlgebra.lift_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply]
  rfl
theorem heckeAction_eq_sum (t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι) (x : G × Gf) :
    heckeAction₂ t c x = ∑ h ∈ t.coeff.support, t.coeff h • c (x.1, x.2 * h) := tr_eq t _ _
theorem isSmoothForm_heckeAction (t : MonoidAlgebra ℂ Gf) (h : IsSmoothForm₂ S c) : IsSmoothForm₂ S (heckeAction₂ t c) := fun y => by
  simp only [heckeAction_eq_sum]
  exact IsLocallySmoothRestriction.sum _ fun u => IsLocallySmoothRestriction.comp (f := csL (ι := ι) (t.coeff u)) (h _) (csL (ι := ι) (t.coeff u)).contDiff
theorem mem_sub (h : IsEquivariantForm₃ S Γ L c) (x : G) : (fun y => c (x, y)) ∈ L.sub (ComplexExteriorCoeffs ι) := fun u y => h.lev u (x, y)
theorem form_heckeAction {t : MonoidAlgebra ℂ Gf} (ht : t ∈ L.hecke) (h : Form S Γ L c) : Form S Γ L (heckeAction₂ t c) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, isSmoothForm_heckeAction t h.2⟩
  · simp only [heckeAction_eq_sum, mv_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    exact h.1.eqK k hk (x.1, x.2 * u)
  · simp only [heckeAction_eq_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    rw [← h.1.inv γ hγ (x.1, x.2 * u)]
    congr 1
    simp [Prod.ext_iff, mul_assoc]
  · exact L.transl_mem ht (mem_sub h.1 x.1) u x.2
theorem hecke_eq_zero_of_mem_ideal {t : MonoidAlgebra ℂ Gf} (ht : t ∈ L.ideal) (h : IsEquivariantForm₃ S Γ L c) : heckeAction₂ t c = 0 := by
  funext x
  exact congrFun (L.mem_sub.1 (mem_sub h x.1) t ht) x.2
theorem dir_hecke (t : MonoidAlgebra ℂ Gf) (h : IsSmoothForm₂ S c) : dir S E (heckeAction₂ t c) = heckeAction₂ t (dir S E c) := by
  funext x
  have e : ∀ i, dRight S (S.Y i) (heckeAction₂ t c) x = ∑ u ∈ t.coeff.support, t.coeff u • dRight S (S.Y i) c (x.1, x.2 * u) := fun i => by
    have e1 : sl (heckeAction₂ t c) x.2 = fun z => ∑ u ∈ t.coeff.support, csL (t.coeff u) (sl c (x.2 * u) z) := by
      funext z; exact heckeAction_eq_sum t c (z, x.2)
    rw [dRight_eq, e1, dR_finset_sum₂ _ fun u _ => IsLocallySmoothRestriction.comp (f := csL (ι := ι) (t.coeff u)) (h _) (csL (ι := ι) (t.coeff u)).contDiff]
    exact Finset.sum_congr rfl fun u _ => dR_exteriorCLM_comp (h _) (csL (t.coeff u)) _ _
  simp only [dir, heckeAction_eq_sum, e, mv_sum, Matrix.mulVec_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.smul_sum]
theorem heckeAction_compactSupport (t : MonoidAlgebra ℂ Gf) (h : HasCompactSupportMod Γ c) : HasCompactSupportMod Γ (heckeAction₂ t c) := by
  obtain ⟨Q, hQ, hs⟩ := h
  refine ⟨⋃ u ∈ t.coeff.support, (fun q : G × Gf => q * (1, u⁻¹)) '' Q,
    t.coeff.support.isCompact_biUnion fun u _ => hQ.image (by fun_prop), fun x hx => ?_⟩
  rw [heckeAction_eq_sum] at hx
  obtain ⟨u, hu, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨γ, hγ, q, hq, e⟩ := hs _ (right_ne_zero_of_smul hn)
  refine ⟨γ, hγ, q * (1, u⁻¹), Set.mem_biUnion hu ⟨q, hq, rfl⟩, ?_⟩
  rw [← mul_assoc, ← e]
  ext <;> simp
theorem cont_lev {J : Subgroup Gf} (hJ : IsOpen (J : Set Gf)) (h : ∀ y, Continuous fun x => c (x, y))
    (hu : ∀ u ∈ J, ∀ x y, c (x, y * u) = c (x, y)) : Continuous c := by
  refine continuous_iff_continuousAt.2 fun ⟨x0, y0⟩ => ?_
  have hW : {y | y0⁻¹ * y ∈ J} ∈ 𝓝 y0 :=
    (hJ.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp [J.one_mem])
  have ev : ∀ᶠ p : G × Gf in 𝓝 (x0, y0), c (p.1, y0) = c p := by
    filter_upwards [continuous_snd.continuousAt.eventually hW] with p hp
    have := hu _ hp p.1 y0
    simpa using this.symm
  exact ((h y0).comp continuous_fst).continuousAt.congr ev
theorem inv_lev (ho : OpenLev L) : ∃ J : Subgroup Gf, IsOpen (J : Set Gf) ∧ ∀ {c : Frm G Gf ι}, IsEquivariantForm₃ S Γ L c →
    (∀ u ∈ J, ∀ x y, c (x, y * u) = c (x, y)) := by
  obtain ⟨-, J, hJo, -, hK, hχ⟩ := ho
  refine ⟨J, hJo, fun hc u hu x y => ?_⟩
  have := hc.lev ⟨u, hK hu⟩ (x, y)
  rw [hχ u hu] at this
  simpa using this
theorem cont0 (ho : OpenLev L) (h : IsContinuousForm S Γ L c) : Continuous c := by
  obtain ⟨J, hJ, hl⟩ := inv_lev (S := S) (Γ := Γ) (ι := ι) ho
  exact cont_lev hJ h.2 (hl h.1)
theorem continuous_dRight_of_openLevel (ho : OpenLev L) (h : Form S Γ L c) (Z : S.g) : Continuous (dRight S Z c) := by
  obtain ⟨J, hJ, hl⟩ := inv_lev (S := S) (Γ := Γ) (ι := ι) ho
  refine cont_lev hJ (fun y => ((h.2 y).smooth_rightLieDerivative Z).cont) fun u hu x y => ?_
  simp only [dRight, hl h.1 u hu]
end RightDerivativeContinuity
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace RightDerivativeIntegral
open FirstOrderOperators DifferentialSquareZero RightDerivativeContinuity
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)

variable {S} {c c' : Frm G Gf ι} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
variable (g : Glob G Gf)
theorem int_shift (h : g.H) (Φ : g.H → ℂ) (hΦ : ∀ (γ : g.Γ) x, Φ (γ • x) = Φ x) :
    ∫ x in g.D, Φ (x * h) ∂g.μ = ∫ x in g.D, Φ x ∂g.μ := by
  have h1 : IsFundamentalDomain g.Γ ((fun x => x * h) '' g.D) g.μ := g.hD.smul_of_comm (MulOpposite.op h)
  have h2 := (measurePreserving_mul_right g.μ h).setIntegral_image_emb (Homeomorph.mulRight h).measurableEmbedding Φ g.D
  rw [← h2]
  exact h1.setIntegral_eq g.hD hΦ
theorem int_zero (S : Sym G A ι κ) (Z : S.g) {F F' : G × Gf → ℂ} (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ x, HasDerivAt (fun t => F (x.1 * S.ex Z t, x.2)) (F' x) 0)
    (hΓ : ∀ γ ∈ latticeImage g, ∀ x, F (γ * x) = F x) (hB : ∃ B, ∀ x, ‖F x‖ ≤ B) (hB' : ∃ B, ∀ x, ‖F' x‖ ≤ B) :
    ∫ x in g.D, F' (g.e x) ∂g.μ = 0 := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨B', hB'⟩ := hB'
  have fin : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  let hh : ℝ → g.H := fun t => g.e.symm (S.ex Z t, 1)
  have eh : ∀ x t, g.e (x * hh t) = ((g.e x).1 * S.ex Z t, (g.e x).2) := fun x t => by
    have : g.e (hh t) = (S.ex Z t, 1) := g.e.apply_symm_apply _
    rw [map_mul, this]
    ext <;> simp
  let Fi : ℝ → g.H → ℂ := fun t x => F (g.e (x * hh t))
  let Fd : ℝ → g.H → ℂ := fun t x => F' (g.e (x * hh t))
  have cF : ∀ t, Continuous (Fi t) := fun t => hF.comp (g.e.continuous.comp (continuous_id.mul continuous_const))
  have cFd : ∀ t, Continuous (Fd t) := fun t => hF'.comp (g.e.continuous.comp (continuous_id.mul continuous_const))
  have hconst : ∀ t, ∫ x in g.D, Fi t x ∂g.μ = ∫ x in g.D, F (g.e x) ∂g.μ := fun t =>
    int_shift g (hh t) (fun x => F (g.e x)) fun γ x => by
      have : g.e (γ • x) = g.e (γ : g.H) * g.e x := map_mul g.e _ _
      simp only [this]
      exact hΓ _ ⟨γ, γ.2, rfl⟩ _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := g.μ.restrict g.D) (F := Fi) (x₀ := (0 : ℝ))
    (s := Set.univ) (bound := fun _ => B') (F' := Fd) Filter.univ_mem (.of_forall fun t => (cF t).aestronglyMeasurable)
    (Integrable.of_bound (cF 0).aestronglyMeasurable B (.of_forall fun x => hB _)) (cFd 0).aestronglyMeasurable
    (.of_forall fun x t _ => hB' _) (integrable_const _) (.of_forall fun x t _ => by
      have h1 := hd (g.e (x * hh t))
      have h2 : HasDerivAt (fun s => (fun u => F ((g.e (x * hh t)).1 * S.ex Z u, (g.e (x * hh t)).2)) (s - t))
          (F' (g.e (x * hh t))) t := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h1)
      refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp only [Fi, eh, mul_assoc, ← S.toLG.ex_add]
      simp)
  have hz : HasDerivAt (fun t => ∫ x in g.D, Fi t x ∂g.μ) 0 0 := by
    simp only [hconst]
    exact hasDerivAt_const _ _
  have e0 : ∀ x, Fd 0 x = F' (g.e x) := fun x => by simp [Fd, eh, S.toLG.ex_zero]
  have := key.2.unique hz
  simpa only [e0] using this
def pr (a b : ComplexExteriorCoeffs ι) : ℂ := ∑ P, a P * conj (b P)
theorem pairing_eps_mulVec (i : ι) (a b : ComplexExteriorCoeffs ι) : pr (eps ℂ i *ᵥ a) b = pr a ((eps ℂ i)ᵀ *ᵥ b) := by
  have hr : ∀ P Q, conj (eps ℂ i P Q) = eps ℂ i P Q := fun P Q => by
    rw [← Cx_eps_eq]; simp [Cx]
  simp only [pr, Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum, map_mul, hr, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring
theorem pairing_sum_left₂ (s : Finset ι) (a : ι → ComplexExteriorCoeffs ι) (b : ComplexExteriorCoeffs ι) : pr (∑ i ∈ s, a i) b = ∑ i ∈ s, pr (a i) b := by
  simp only [pr, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm
theorem pairing_sum_right₂ (s : Finset ι) (a : ComplexExteriorCoeffs ι) (b : ι → ComplexExteriorCoeffs ι) : pr a (∑ i ∈ s, b i) = ∑ i ∈ s, pr a (b i) := by
  simp only [pr, Finset.sum_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_comm
theorem pr_neg_right (a b : ComplexExteriorCoeffs ι) : pr a (-b) = -pr a b := by simp [pr]
theorem hasDerivAt_pairing {a b : ℝ → ComplexExteriorCoeffs ι} {a' b' : ComplexExteriorCoeffs ι} {t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => pr (a t) (b t)) (pr a' (b t) + pr (a t) b') t := by
  have : ∀ P, HasDerivAt (fun t => a t P * conj (b t P)) (a' P * conj (b t P) + a t P * conj (b' P)) t := fun P =>
    (hasDerivAt_pi.1 ha P).mul (hasDerivAt_pi.1 hb P).star
  simpa only [pr, Finset.sum_add_distrib] using HasDerivAt.fun_sum (u := Finset.univ) fun P _ => this P
theorem continuous_auxiliary {X : Type} [TopologicalSpace X] {a b : X → ComplexExteriorCoeffs ι} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => pr (a x) (b x) :=
  continuous_finsetSum _ fun P _ => ((continuous_apply P).comp ha).mul
    (Complex.continuous_conj.comp ((continuous_apply P).comp hb))
theorem cont_mv {X : Type} [TopologicalSpace X] {a : X → ComplexExteriorCoeffs ι} (M : ComplexExteriorMatrix ι) (ha : Continuous a) :
    Continuous fun x => M *ᵥ a x := (mvL M).continuous.comp ha
theorem dRight_left_invariant {Γ : Subgroup (G × Gf)} (h : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) (Z : S.g) {γ : G × Gf} (hγ : γ ∈ Γ) (x : G × Gf) :
    dRight S Z c (γ * x) = dRight S Z c x := by
  have : (fun t => c ((γ * x).1 * S.ex Z t, (γ * x).2)) = fun t => c (x.1 * S.ex Z t, x.2) := by
    funext t
    rw [← h γ hγ (x.1 * S.ex Z t, x.2)]
    congr 1
    simp [Prod.ext_iff, mul_assoc]
  simp only [dRight, this]
theorem bdd_of {u : G × Gf → ℂ} (hu : Continuous u) (hΓ : ∀ γ ∈ Γ, ∀ x, u (γ * x) = u x) {Q : Set (G × Gf)} (hQ : IsCompact Q)
    (hs : ∀ x, u x ≠ 0 → ∃ γ ∈ Γ, ∃ q ∈ Q, x = γ * q) : ∃ B, ∀ x, ‖u x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  by_cases h : u x = 0
  · simp [h]
  · obtain ⟨γ, hγ, q, hq, e⟩ := hs x h
    rw [e, hΓ γ hγ]
    exact (hB q hq).trans (le_max_left _ _)
end RightDerivativeIntegral
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FormIntegrationByParts
open FirstOrderOperators DifferentialSquareZero RightDerivativeContinuity RightDerivativeIntegral
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)

variable {S} {c c' : Frm G Gf ι} {L : ArithmeticGroupCohomology.Level ℂ Gf}
variable (g : Glob G Gf)
structure Good (S : Sym G A ι κ) (g : Glob G Gf) (c c' : Frm G Gf ι) (u : G × Gf → ℂ) : Prop where
  cont : Continuous u
  inv : ∀ γ ∈ latticeImage g, ∀ x, u (γ * x) = u x
  van : ∀ x, Van S c x ∨ Van S c' x → u x = 0
variable {g}
theorem Good.bdd {u : G × Gf → ℂ} (h : Good S g c c' u) (hs : HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c') : ∃ B, ∀ x, ‖u x‖ ≤ B := by
  rcases hs with hs | hs
  · obtain ⟨Q, hQ, e⟩ := cpt_van (S := S) hs
    exact bdd_of h.cont h.inv hQ fun x hx => e x fun hv => hx (h.van x (Or.inl hv))
  · obtain ⟨Q, hQ, e⟩ := cpt_van (S := S) hs
    exact bdd_of h.cont h.inv hQ fun x hx => e x fun hv => hx (h.van x (Or.inr hv))
theorem Good.int {u : G × Gf → ℂ} (h : Good S g c c' u) (hs : HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c') :
    Integrable (fun x => u (g.e x)) (g.μ.restrict g.D) := by
  have fin : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  obtain ⟨B, hB⟩ := h.bdd hs
  exact Integrable.of_bound (h.cont.comp g.e.continuous).aestronglyMeasurable B (.of_forall fun x => hB _)
theorem pairing_zero_left₅ (a : ComplexExteriorCoeffs ι) : pr 0 a = 0 := by simp [pr]
theorem pairing_zero_right₃ (a : ComplexExteriorCoeffs ι) : pr a 0 = 0 := by simp [pr]
structure PiecesContinuousInvariant₂ (S : Sym G A ι κ) (g : Glob G Gf) (c : Frm G Gf ι) : Prop where
  c0 : Continuous c
  c1 : ∀ i, Continuous (dRight S (S.Y i) c)
  i0 : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x
  i1 : ∀ i, ∀ γ ∈ latticeImage g, ∀ x, dRight S (S.Y i) c (γ * x) = dRight S (S.Y i) c x
theorem pc (ho : OpenLev L) (hc : Form S (latticeImage g) L c) : PiecesContinuousInvariant₂ S g c :=
  ⟨cont0 ho ⟨hc.1, fun y => (hc.2 y).cont⟩, fun i => continuous_dRight_of_openLevel ho hc (S.Y i), hc.1.inv,
    fun i γ hγ x => dRight_left_invariant hc.1.inv (S.Y i) hγ x⟩
def ContractionPairing₂ (c c' : Frm G Gf ι) (i : ι) (x : G × Gf) : ℂ := pr (c x) ((eps ℂ i)ᵀ *ᵥ c' x)
def ContractionPairingDeriv₂ (S : Sym G A ι κ) (c c' : Frm G Gf ι) (i : ι) (x : G × Gf) : ℂ :=
  pr (dRight S (S.Y i) c x) ((eps ℂ i)ᵀ *ᵥ c' x) + pr (c x) ((eps ℂ i)ᵀ *ᵥ dRight S (S.Y i) c' x)
theorem good_contractionPairing₂ (p : PiecesContinuousInvariant₂ S g c) (p' : PiecesContinuousInvariant₂ S g c') (i : ι) : Good S g c c' (ContractionPairing₂ c c' i) := by
  refine ⟨continuous_auxiliary p.c0 (cont_mv _ p'.c0), fun γ hγ x => ?_, fun x h => ?_⟩
  · simp only [ContractionPairing₂, p.i0 γ hγ, p'.i0 γ hγ]
  · rcases h with h | h
    · simp only [ContractionPairing₂, h.1, pairing_zero_left₅]
    · simp only [ContractionPairing₂, h.1, Matrix.mulVec_zero, pairing_zero_right₃]
theorem good_Fd (p : PiecesContinuousInvariant₂ S g c) (p' : PiecesContinuousInvariant₂ S g c') (i : ι) : Good S g c c' (ContractionPairingDeriv₂ S c c' i) := by
  refine ⟨(continuous_auxiliary (p.c1 i) (cont_mv _ p'.c0)).add (continuous_auxiliary p.c0 (cont_mv _ (p'.c1 i))), fun γ hγ x => ?_, fun x h => ?_⟩
  · simp only [ContractionPairingDeriv₂, p.i0 γ hγ, p'.i0 γ hγ, p.i1 i γ hγ, p'.i1 i γ hγ]
  · rcases h with h | h
    · simp only [ContractionPairingDeriv₂, h.1, h.2 i, pairing_zero_left₅, add_zero]
    · simp only [ContractionPairingDeriv₂, h.1, h.2 i, Matrix.mulVec_zero, pairing_zero_right₃, add_zero]
theorem good_A (p : PiecesContinuousInvariant₂ S g c) (p' : PiecesContinuousInvariant₂ S g c') : Good S g c c' fun x => pr (dExt S c x) (c' x) := by
  refine ⟨continuous_auxiliary (continuous_finsetSum _ fun i _ => cont_mv _ (p.c1 i)) p'.c0, fun γ hγ x => ?_, fun x h => ?_⟩
  · simp only [dExt, p'.i0 γ hγ, p.i1 _ γ hγ]
  · rcases h with h | h
    · have : dExt S c x = 0 := van_dir h
      rw [this, pairing_zero_left₅]
    · rw [h.1, pairing_zero_right₃]
theorem good_B (p : PiecesContinuousInvariant₂ S g c) (p' : PiecesContinuousInvariant₂ S g c') : Good S g c c' fun x => pr (c x) (dCod S c' x) := by
  refine ⟨continuous_auxiliary p.c0 (continuous_finsetSum _ fun i _ => cont_mv _ (p'.c1 i)).neg, fun γ hγ x => ?_, fun x h => ?_⟩
  · simp only [dCod, p.i0 γ hγ, p'.i1 _ γ hγ]
  · rcases h with h | h
    · rw [h.1, pairing_zero_left₅]
    · have : dCod S c' x = 0 := by rw [dCod_eq]; exact van_dir h
      rw [this, pairing_zero_right₃]
theorem pairing_dExt_sub_pairing_dCod (x : G × Gf) : pr (dExt S c x) (c' x) - pr (c x) (dCod S c' x) = ∑ i, ContractionPairingDeriv₂ S c c' i x := by
  simp only [dExt, dCod, pairing_sum_left₂, pr_neg_right, pairing_sum_right₂, pairing_eps_mulVec, ContractionPairingDeriv₂, Finset.sum_add_distrib, sub_neg_eq_add]
theorem hasDerivAt_contractionPairing₂ (hc : IsSmoothForm₂ S c) (hc' : IsSmoothForm₂ S c') (i : ι) (x : G × Gf) :
    HasDerivAt (fun t => ContractionPairing₂ c c' i (x.1 * S.ex (S.Y i) t, x.2)) (ContractionPairingDeriv₂ S c c' i x) 0 := by
  have h3 : HasDerivAt (fun t => (eps ℂ i)ᵀ *ᵥ c' (x.1 * S.ex (S.Y i) t, x.2)) ((eps ℂ i)ᵀ *ᵥ dRight S (S.Y i) c' x) 0 :=
    (mvL (eps ℂ i)ᵀ).hasFDerivAt.comp_hasDerivAt 0 (FirstOrderOperators.hd hc' (S.Y i) x)
  have h4 := hasDerivAt_pairing (FirstOrderOperators.hd hc (S.Y i) x) h3
  simp only [S.toLG.ex_zero, mul_one, Prod.mk.eta] at h4
  exact h4
variable (g)
theorem ibp (ho : OpenLev L) (hc : Form S (latticeImage g) L c) (hc' : Form S (latticeImage g) L c')
    (hs : HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c') : formInnerProduct₂ g (dExt S c) c' = formInnerProduct₂ g c (dCod S c') := by
  have p := pc ho hc
  have p' := pc ho hc'
  have zero : ∀ i, ∫ x in g.D, ContractionPairingDeriv₂ S c c' i (g.e x) ∂g.μ = 0 := fun i =>
    int_zero g S (S.Y i) (good_contractionPairing₂ p p' i).cont (good_Fd p p' i).cont (hasDerivAt_contractionPairing₂ hc.2 hc'.2 i) (good_contractionPairing₂ p p' i).inv
      ((good_contractionPairing₂ p p' i).bdd hs) ((good_Fd p p' i).bdd hs)
  have h1 := integral_sub ((good_A p p').int hs) ((good_B p p').int hs)
  simp only [pairing_dExt_sub_pairing_dCod] at h1
  rw [integral_finsetSum _ fun i _ => (good_Fd p p' i).int hs] at h1
  simp only [zero, Finset.sum_const_zero] at h1
  exact sub_eq_zero.1 h1.symm
theorem pos (ho : OpenLev L) (hc : IsContinuousForm S (latticeImage g) L c) (hb : IsBoundedForm₂ c) (h0 : formInnerProduct₂ g c c = 0) : c = 0 := by
  have C := cont0 ho hc
  let u : g.H → ℝ := fun x => ∑ P, Complex.normSq (c (g.e x) P)
  have cu : Continuous u := continuous_finsetSum _ fun P _ =>
    Complex.continuous_normSq.comp ((continuous_apply P).comp (C.comp g.e.continuous))
  have hu : ∀ x, 0 ≤ u x := fun x => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have e1 : formInnerProduct₂ g c c = ((∫ x in g.D, u x ∂g.μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [u, Complex.mul_conj]
  have e2 : ∫ x in g.D, u x ∂g.μ = 0 := by exact_mod_cast e1.symm.trans h0
  obtain ⟨C', hC⟩ := hb
  have fin : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  have iu : Integrable u (g.μ.restrict g.D) := by
    refine Integrable.of_bound cu.aestronglyMeasurable (∑ P : Finset ι, C' ^ 2) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hu x)]
    refine Finset.sum_le_sum fun P _ => ?_
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ P).trans (hC _)) 2
  have ae := (integral_eq_zero_iff_of_nonneg hu iu).1 e2
  have ot : IsOpen {x | u x ≠ 0} := isOpen_ne_fun cu continuous_const
  have ht : g.μ ({x | u x ≠ 0} ∩ g.D) = 0 := by
    have : (g.μ.restrict g.D) {x | u x ≠ 0} = 0 := ae_iff.1 ae
    rwa [Measure.restrict_apply ot.measurableSet] at this
  have iu' : ∀ (γ : g.Γ) x, u (γ • x) = u x := fun γ x => by
    have e : g.e (γ • x) = g.e (γ : g.H) * g.e x := map_mul g.e _ _
    simp only [u, e, hc.1.inv _ (show g.e (γ : g.H) ∈ latticeImage g from ⟨γ, γ.2, rfl⟩)]
  have h3 : g.μ {x | u x ≠ 0} = 0 := g.hD.measure_zero_of_invariant _ (fun γ => by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem, iu']) ht
  have h4 : {x | u x ≠ 0} = ∅ := (ot.measure_eq_zero_iff g.μ).1 h3
  funext x
  funext P
  have h5 : u (g.e.symm x) = 0 := by
    by_contra hn
    exact (Set.eq_empty_iff_forall_notMem.1 h4 _) hn
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun P _ => Complex.normSq_nonneg _).1 h5 P (Finset.mem_univ P)
  simpa using h6
end FormIntegrationByParts
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FormLeibnizRule
open FirstOrderOperators DifferentialSquareZero RightDerivativeContinuity RightDerivativeIntegral FormIntegrationByParts
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)

variable {S} {c : Frm G Gf ι}
theorem leib (h : IsSmoothForm₂ S c) {f : G × Gf → ℝ} (hf : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) :
    dExt S (fun x => (f x : ℂ) • c x) = fun x => (f x : ℂ) • dExt S c x +
      ∑ i, ((deriv (fun t => f (x.1 * S.ex (S.Y i) t, x.2)) 0 : ℝ) : ℂ) • eps ℂ i *ᵥ c x := by
  funext x
  have e : ∀ i, dRight S (S.Y i) (fun x => (f x : ℂ) • c x) x = (f x : ℂ) • dRight S (S.Y i) c x +
      ((deriv (fun t => f (x.1 * S.ex (S.Y i) t, x.2)) 0 : ℝ) : ℂ) • c x := fun i => by
    have h1 := ((hf x.2).hR (S.Y i) x.1).smul (FirstOrderOperators.hd h (S.Y i) x)
    simp only [S.toLG.ex_zero, mul_one, Prod.mk.eta] at h1
    simp only [← real_smul_eq_ofReal_smul]
    have e2 : (fun t => ((f (x.1 * S.ex (S.Y i) t, x.2) : ℝ) : ℂ) • c (x.1 * S.ex (S.Y i) t, x.2)) =
        fun t => f (x.1 * S.ex (S.Y i) t, x.2) • c (x.1 * S.ex (S.Y i) t, x.2) := funext fun t => (real_smul_eq_ofReal_smul _ _).symm
    exact (congrArg (fun φ : ℝ → ComplexExteriorCoeffs ι => deriv φ 0) e2).trans h1.deriv
  simp only [dExt, e, Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
end FormLeibnizRule
open FirstOrderOperators DifferentialSquareZero RightDerivativeContinuity RightDerivativeIntegral FormIntegrationByParts FormLeibnizRule in
theorem calc_holds : Calc := by
  intro G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ Γ L
  refine ⟨fun c c' s h h' => ⟨⟨eqv_add h.1 h'.1 s, isSmoothForm_smul_add h.2 h'.2 s⟩, dir_add h.2 h'.2 s, ?_⟩, fun c h => ?_,
    fun ho c h => cont0 ho h, fun g hg ho => ?_⟩
  · simp only [dCod_eq]
    exact dir_add h.2 h'.2 s
  · have fd : Form S Γ L (dExt S c) := ⟨eqv_dir cov_eps h, isSmoothForm_dir h.2⟩
    have fc : Form S Γ L (dCod S c) := by
      rw [dCod_eq]
      exact ⟨eqv_dir cov_neg_eps_transpose h, isSmoothForm_dir h.2⟩
    refine ⟨fd, fc, dExt_dExt_eq_zero h, cc_zero h, fun hc => ⟨cpt_dir hc, ?_⟩, fun k hk => ⟨deg_d h.2 hk,
      fun x P hP => deg_c h.2 hk x (by omega), fun k0 => ?_⟩, form_degree_component h, fun t ht => ⟨form_heckeAction ht h, dir_hecke t h.2, ?_,
      heckeAction_compactSupport t⟩, fun t ht => hecke_eq_zero_of_mem_ideal ht h.1, fun f hf _ => leib h.2 hf⟩
    · rw [dCod_eq]; exact cpt_dir hc
    · funext x P
      exact deg_c h.2 hk x (by omega)
    · rw [dCod_eq, dCod_eq]; exact dir_hecke t h.2
  · subst hg
    exact ⟨fun c c' h h' hs => ibp g ho h h' hs, fun c h hb => pos g ho h hb⟩
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace WedgeContractionCliffordRelations
open FirstOrderOperators
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  (S : Sym G A ι κ)
theorem comm_lie (W : S.g) {q : G} (h : ∀ t, q * S.ex W t = S.ex W t * q) : S.r q * W.1 = W.1 * S.r q := by
  have a := UnitaryBaseChange.cR (L := S.toLG) W q
  have b := UnitaryBaseChange.cL (L := S.toLG) W q
  simp only [h] at a
  exact a.unique b
theorem adp_mulVec_eq_self_of_commute {q : G} (hq : q ∈ S.K) (v : ι → ℝ) (h : S.r q * noncompactCombination S v = noncompactCombination S v * S.r q) : S.adp q *ᵥ v = v := by
  apply UnitaryBaseChange.EulerPoincareKernelHomotopy.Y_inj (S := S)
  have u : IsUnit (S.r q) := (Group.isUnit q).map S.r
  apply u.mul_right_cancel
  change noncompactCombination S (S.adp q *ᵥ v) * S.r q = noncompactCombination S v * S.r q
  rw [← h]
  simp only [noncompactCombination, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, S.adjointNoncompactEq q hq, mulVec, dotProduct,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]
theorem adp_eq_one_of_mem_center {q : G} (hq : q ∈ S.K) (hc : q ∈ Subgroup.center G) : S.adp q = 1 := by
  ext i j
  have e : noncompactCombination S (Pi.single j 1) = (S.Y j).1 := by simp [noncompactCombination, Pi.single_apply]
  have := adp_mulVec_eq_self_of_commute S hq (Pi.single j 1) (by
    rw [e]; exact comm_lie S _ fun t => (Subgroup.mem_center_iff.1 hc _).symm)
  have := congrFun this i
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
instance lg_punit : SimpleTraceFormula.LG PUnit where
  toSecondCountableTopology := DiscreteTopology.secondCountableTopology_of_countable
theorem lieGroup_punit : HasCompactOpenSubgroupBasis PUnit := fun U hU => ⟨⊤, isOpen_univ, isCompact_univ, fun x _ => by
  have := mem_of_mem_nhds hU
  rwa [Subsingleton.elim x 1]⟩
abbrev TrivialPointLevel : ArithmeticGroupCohomology.Level ℂ PUnit := ArithmeticGroupCohomology.Level.triv ℂ (⊤ : Subgroup PUnit)
abbrev ext (n : G → Finset ι → ℂ) : Frm G PUnit ι := fun x => n x.1
variable {S}
theorem form_ext {n : G → Finset ι → ℂ} (h : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG n) (e : ∀ q ∈ S.K, ∀ x, complexify₂ (Lam (S.adp q)) *ᵥ n (x * q) = n x) :
    Form S ⊥ TrivialPointLevel (ext n) := ⟨{
  eqK := fun k hk x => e k hk x.1
  inv := fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul]
  lev := fun u x => by
    change n x.1 = ((1 : ℂˣ) : ℂ) • n x.1
    simp }, fun y => h⟩
def wd (v : ι → ℝ) : Matrix (Finset ι) (Finset ι) ℂ := ∑ i, (v i : ℂ) • eps ℂ i
theorem c_eps (v : ι → ℝ) (i : ι) : contr v * eps ℂ i + eps ℂ i * contr v = (v i : ℂ) • 1 := by
  simp only [contr, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add]
  simp [add_comm ((eps ℂ _)ᵀ * _), eps_iota]
theorem w_w (v w : ι → ℝ) : wd v * wd w = -(wd w * wd v) := by
  rw [eq_neg_iff_add_eq_zero]
  unfold wd
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm, ← smul_add, eps_eps, smul_zero]
theorem contr_wd (v : ι → ℝ) : contr v = (wd v)ᵀ := by simp [contr, wd, Matrix.transpose_sum]
theorem c_c (v w : ι → ℝ) : contr v * contr w = -(contr w * contr v) := by
  rw [contr_wd, contr_wd, ← transpose_mul, ← transpose_mul, w_w, transpose_neg]
theorem c_w (v w : ι → ℝ) : contr v * wd w + wd w * contr v = ((v ⬝ᵥ w : ℝ) : ℂ) • 1 := by
  simp only [wd, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, c_eps]
  rw [dotProduct, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Complex.ofReal_mul, mul_comm]
end WedgeContractionCliffordRelations
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormProjection
open FirstOrderOperators WedgeContractionCliffordRelations
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ}
theorem mem_Nf {r : ℕ} {z : CentralDirections S r} {k : ℕ} {n : G → Finset ι → ℂ} : n ∈ BasicFormResolution.BasicForms S z k ↔
    (UnitaryBaseChange.IsLocallySmoothRestriction S.toLG n ∧ (∀ q ∈ S.K, ∀ x, complexify₂ (Lam (S.adp q)) *ᵥ n (x * q) = n x) ∧
    (∀ j x, contr (z.z j) *ᵥ n x = 0 ∧ ∀ t, n (x * S.ex (z.Z j) t) = n x) ∧ ∀ x P, P.card ≠ k → n x P = 0) := Iff.rfl
theorem dR_eq_sum_smul_basis {n : G → Finset ι → ℂ} (h : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG n) (Z : S.g) (v : ι → ℝ) (hZ : Z.1 = noncompactCombination S v) (x : G) :
    UnitaryBaseChange.rightLieDerivative₂ S.toLG Z n x = ∑ i, v i • UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) n x := by
  obtain ⟨T, -, -, h2⟩ := h.exT x
  simp only [h2, hZ, noncompactCombination, Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
theorem rightDeriv_mulVec {n : G → Finset ι → ℂ} (h : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG n) (M : ComplexExteriorMatrix ι) (Z : S.g) (x : G) :
    UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (fun y => M *ᵥ n y) x = M *ᵥ UnitaryBaseChange.rightLieDerivative₂ S.toLG Z n x := dR_exteriorCLM_comp h (mvL M) Z x
theorem dG_eq_sum_eps_mulVec_dR (n : G → Finset ι → ℂ) (x : G) : BasicFormResolution.dG S n x = ∑ i, eps ℂ i *ᵥ UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) n x := rfl
theorem contraction_dG_eq_zero {n : G → Finset ι → ℂ} (h : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG n) (v : ι → ℝ) (Z : S.g) (hZ : Z.1 = noncompactCombination S v)
    (h0 : ∀ x, contr v *ᵥ n x = 0) (h1 : ∀ x t, n (x * S.ex Z t) = n x) (x : G) : contr v *ᵥ BasicFormResolution.dG S n x = 0 := by
  have e : ∀ i, contr v *ᵥ UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) n x = 0 := fun i => by
    rw [← rightDeriv_mulVec h]; simp [h0, UnitaryBaseChange.rightLieDerivative₂]
  have e2 : ∑ i, v i • UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) n x = 0 := by
    rw [← dR_eq_sum_smul_basis h Z v hZ]; simp [UnitaryBaseChange.rightLieDerivative₂, h1]
  have e3 : ∀ i, (contr v * eps ℂ i) *ᵥ UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) n x = v i • UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) n x := fun i => by
    rw [eq_sub_of_add_eq (c_eps v i), sub_mulVec, ← mulVec_mulVec, e, smul_mulVec, one_mulVec, mulVec_zero, sub_zero, real_smul_eq_ofReal_smul]
  rw [dG_eq_sum_eps_mulVec_dR, mv_sum]
  simp only [mulVec_mulVec, e3, e2]
theorem dG_mem_succ_and_dG_dG_eq_zero (hC : Calc) {r : ℕ} (z : CentralDirections S r) (k : ℕ) {n : G → Finset ι → ℂ} (h : n ∈ BasicFormResolution.BasicForms S z k) :
    BasicFormResolution.dG S n ∈ BasicFormResolution.BasicForms S z (k + 1) ∧ BasicFormResolution.dG S (BasicFormResolution.dG S n) = 0 := by
  obtain ⟨hs, he, hb, hd⟩ := mem_Nf.1 h
  have hF := form_ext hs he
  have hd' : HasDegree₂ k (ext n) := fun x P h => hd x.1 P h
  obtain ⟨f1, -, f3, -, -, f6, -⟩ := (hC G A ι κ PUnit S lieGroup_punit ⊥ TrivialPointLevel).2.1 (ext n) hF
  have hdeg := (f6 k hd').1
  refine ⟨mem_Nf.2 ⟨f1.2 PUnit.unit, fun q hq x => f1.1.eqK q hq (x, PUnit.unit), fun j x =>
    ⟨contraction_dG_eq_zero hs _ _ (z.hZ j) (fun x => (hb j x).1) (fun x t => (hb j x).2 t) x, fun t => ?_⟩,
    fun x P h => hdeg (x, PUnit.unit) P h⟩, funext fun x => congrFun f3 (x, PUnit.unit)⟩
  simp only [BasicFormResolution.dG]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext s
  rw [mul_assoc, z.comm, ← mul_assoc, (hb j _).2 t]
theorem sq0 {a : ComplexExteriorMatrix ι} (h : a = -a) : a = 0 := by
  have h2 : (2 : ℂ) • a = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel a
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
theorem c_sq (v : ι → ℝ) : contr v * contr v = 0 := sq0 (c_c v v)
theorem w_sq (v : ι → ℝ) : wd v * wd v = 0 := sq0 (w_w v v)
theorem anti {a b c : ComplexExteriorMatrix ι} (h1 : a * c = -(c * a)) (h2 : b * c = -(c * b)) : Commute (a * b) c := by
  show a * b * c = c * (a * b)
  rw [mul_assoc, h2, mul_neg, ← mul_assoc, h1, neg_mul, neg_neg, mul_assoc]
theorem c_w' (v w : ι → ℝ) (h : v ⬝ᵥ w = 0) : contr v * wd w = -(wd w * contr v) :=
  eq_neg_of_add_eq_zero_left (by rw [c_w, h]; simp)
theorem L_w (a : Matrix ι ι ℝ) (v : ι → ℝ) : complexify₂ (Lam a) * wd v = wd (a *ᵥ v) * complexify₂ (Lam a) := by
  rw [complexify_Lam, wd, Finset.mul_sum, wd, Finset.sum_mul]
  simp only [mul_smul_comm, Lam_eps, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mulVec, dotProduct, Finset.sum_smul, mul_comm]
theorem L_c (a : Matrix ι ι ℝ) (ha : aᵀ * a = 1) (v : ι → ℝ) : complexify₂ (Lam a) * contr v = contr (a *ᵥ v) * complexify₂ (Lam a) := by
  have ho : (a.map Complex.ofReal)ᵀ * (a.map Complex.ofReal) = 1 := by
    rw [← Matrix.transpose_map, ← map_ofReal_mul₂, ha]; simp
  rw [complexify_Lam, contr, Finset.mul_sum, contr, Finset.sum_mul]
  simp only [mul_smul_comm, exteriorPower_mul_eps_transpose _ ho, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mulVec, dotProduct, Finset.sum_smul, mul_comm]
section proj
variable {r : ℕ} (z : Fin r → ι → ℝ)
def P (j : Fin r) : ComplexExteriorMatrix ι := contr (z j) * wd (z j)
def proj : ComplexExteriorMatrix ι := ((List.finRange r).map (P z)).prod
variable {z}
theorem P_wd (j : Fin r) (v : ι → ℝ) (h : z j ⬝ᵥ v = 0) : Commute (P z j) (wd v) := anti (c_w' _ _ h) (w_w _ _)
theorem P_c (j : Fin r) (v : ι → ℝ) (h : z j ⬝ᵥ v = 0) : Commute (P z j) (contr v) :=
  anti (c_c _ _) (by rw [c_w' v _ (by rw [dotProduct_comm, h]), neg_neg])
theorem commute_list_prod_P {M : ComplexExteriorMatrix ι} (h : ∀ j, Commute (P z j) M) (l : List (Fin r)) : Commute ((l.map (P z)).prod) M := by
  induction l with
  | nil => simp
  | cons a l ih => simpa only [List.map_cons, List.prod_cons] using (h a).mul_left ih
theorem proj_comm {M : ComplexExteriorMatrix ι} (h : ∀ j, Commute (P z j) M) : Commute (proj z) M := commute_list_prod_P h _
variable (o : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0)
include o
theorem P_P (j l : Fin r) : Commute (P z j) (P z l) := by
  by_cases e : j = l
  · subst e; exact Commute.refl _
  · exact (P_c j _ (by simp [o, e])).mul_right (P_wd j _ (by simp [o, e]))
theorem P_fix (j : Fin r) {v : Finset ι → ℂ} (h : contr (z j) *ᵥ v = 0) : P z j *ᵥ v = v := by
  have := c_w (z j) (z j)
  rw [o, if_pos rfl] at this
  rw [P, eq_sub_of_add_eq this, sub_mulVec, ← mulVec_mulVec, h]
  simp
theorem proj_fix {v : Finset ι → ℂ} (h : ∀ j, contr (z j) *ᵥ v = 0) : proj z *ᵥ v = v := by
  suffices ∀ l : List (Fin r), (l.map (P z)).prod *ᵥ v = v from this _
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons]; rw [← mulVec_mulVec, ih, P_fix o a (h a)]
theorem proj_split (j : Fin r) : ∃ Q, proj z = P z j * Q ∧ proj z = Q * P z j := by
  have hp : (List.finRange r).Perm (j :: (List.finRange r).erase j) := List.perm_cons_erase (List.mem_finRange j)
  refine ⟨(((List.finRange r).erase j).map (P z)).prod, ?_, ?_⟩
  · have := (hp.map (P z)).prod_eq' (List.Pairwise.map _ (fun a b _ => P_P o a b) (List.nodup_finRange r))
    simpa [proj] using this
  · have := (hp.map (P z)).prod_eq' (List.Pairwise.map _ (fun a b _ => P_P o a b) (List.nodup_finRange r))
    rw [proj, this, List.map_cons, List.prod_cons]
    exact (commute_list_prod_P (fun l => P_P o l j) _).symm
theorem contr_proj (j : Fin r) : contr (z j) * proj z = 0 := by
  obtain ⟨Q, e, -⟩ := proj_split o j
  rw [e, P, ← mul_assoc, ← mul_assoc, c_sq]; simp
theorem proj_wd (j : Fin r) : proj z * wd (z j) = 0 := by
  obtain ⟨Q, -, e⟩ := proj_split o j
  rw [e, P, mul_assoc, mul_assoc, w_sq]; simp
omit o in
theorem proj_Lam (a : Matrix ι ι ℝ) (ha : aᵀ * a = 1) (hz : ∀ j, a *ᵥ z j = z j) : Commute (proj z) (complexify₂ (Lam a)) :=
  proj_comm fun j => Commute.mul_left (show _ = _ by rw [L_c a ha, hz]) (show _ = _ by rw [L_w, hz])
end proj
end BasicFormProjection
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CentralSliceExponential
open FirstOrderOperators WedgeContractionCliffordRelations BasicFormProjection
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {r : ℕ} (z : CentralDirections S r)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def ExponentialListProduct (l : List (Fin r)) (u : Fin r → ℝ) : G := (l.map fun j => S.ex (z.Z j) (u j)).prod
abbrev E (u : Fin r → ℝ) : G := ExponentialListProduct z (List.finRange r) u
theorem expProd_nil (u) : ExponentialListProduct z [] u = 1 := rfl
theorem expProd_cons (a l u) : ExponentialListProduct z (a :: l) u = S.ex (z.Z a) (u a) * ExponentialListProduct z l u := by simp [ExponentialListProduct]
theorem cen (l u) (x : G) : ExponentialListProduct z l u * x = x * ExponentialListProduct z l u := by
  induction l with
  | nil => simp [expProd_nil]
  | cons a l ih => rw [expProd_cons, mul_assoc, ih, ← mul_assoc, z.comm, mul_assoc]
theorem expProd_add (l u v) : ExponentialListProduct z l (u + v) = ExponentialListProduct z l u * ExponentialListProduct z l v := by
  induction l with
  | nil => simp [expProd_nil]
  | cons a l ih =>
    rw [expProd_cons, expProd_cons, expProd_cons, ih, Pi.add_apply, S.toLG.ex_add, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, ← cen z l u, mul_assoc]
theorem expProd_zero (l) : ExponentialListProduct z l 0 = 1 := by
  induction l with
  | nil => simp [expProd_nil]
  | cons a l ih => rw [expProd_cons, ih, Pi.zero_apply, S.toLG.ex_zero, one_mul]
theorem expProd_single (j t) (l : List (Fin r)) (h : l.Nodup) : ExponentialListProduct z l (Pi.single j t) = if j ∈ l then S.ex (z.Z j) t else 1 := by
  induction l with
  | nil => simp [expProd_nil]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [expProd_cons, ih h2]
    by_cases e : a = j
    · subst e; simp [h1]
    · have : j ≠ a := fun h => e h.symm
      simp [this, S.toLG.ex_zero]
theorem E_single (j t) : E z (Pi.single j t) = S.ex (z.Z j) t := by
  rw [E, expProd_single z j t _ (List.nodup_finRange r), if_pos (List.mem_finRange j)]
theorem contDiff_exponentialListProduct (l) : ContDiff ℝ ∞ (fun u => S.r (ExponentialListProduct z l u)) := by
  induction l with
  | nil => simpa [expProd_nil] using contDiff_const
  | cons a l ih =>
    simp only [expProd_cons, map_mul, S.toLG.r_ex]
    refine ContDiff.mul (contDiff_iff_contDiffAt.2 fun u => ?_) ih
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt.comp u (by fun_prop)
theorem hasDerivAt_expProd (l) (w : Fin r → ℝ) : HasDerivAt (fun t : ℝ => S.r (ExponentialListProduct z l (t • w))) ((l.map fun a => w a • (z.Z a).1).sum) 0 := by
  induction l with
  | nil => simpa [expProd_nil] using hasDerivAt_const (0 : ℝ) (1 : A)
  | cons a l ih =>
    simp only [expProd_cons, map_mul, List.map_cons, List.sum_cons]
    have h1 : HasDerivAt (fun t : ℝ => S.r (S.ex (z.Z a) ((t • w) a))) (w a • (z.Z a).1) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => t * w a) (w a) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w a)
      have := HasDerivAt.scomp (0 : ℝ) (h := fun t : ℝ => t * w a) (S.toLG.ex_d (z.Z a) (0 * w a)) h0
      exact this.congr_deriv (by simp [S.toLG.ex_zero])
    exact (h1.mul ih).congr_deriv (by simp [S.toLG.ex_zero, expProd_zero])
theorem rightDeriv_eq_sum_of_vecY {n : G → V} (h : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG n) (Z : S.g) (v : ι → ℝ) (hZ : Z.1 = noncompactCombination S v) (x : G) :
    UnitaryBaseChange.rightLieDerivative₂ S.toLG Z n x = ∑ i, v i • UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) n x := by
  obtain ⟨T, -, -, h2⟩ := h.exT x
  simp only [h2, hZ, noncompactCombination, Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
theorem l_Z (j : Fin r) (t : ℝ) : z.l (S.ex (z.Z j) t) = Pi.single j t := by
  let f : ℝ →+ (Fin r → ℝ) := AddMonoidHom.mk' (fun t => z.l (S.ex (z.Z j) t)) fun a b => by
    rw [S.toLG.ex_add, z.l_mul]
  have hc : Continuous f := z.l_smooth.cont.comp (S.toLG.ex_cont _)
  have ft : ∀ t, f t = t • f 1 := fun t => by simpa using map_real_smul f hc t 1
  have h1 : HasDerivAt (fun t => z.l (S.ex (z.Z j) t)) (UnitaryBaseChange.rightLieDerivative₂ S.toLG (z.Z j) z.l 1) 0 := by
    simpa using z.l_smooth.hR (z.Z j) 1
  have h2 : HasDerivAt (fun t : ℝ => t • f 1) (f 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (f 1)
  have h3 : f 1 = UnitaryBaseChange.rightLieDerivative₂ S.toLG (z.Z j) z.l 1 := h2.unique (h1.congr_of_eventuallyEq (.of_forall fun t => (ft t).symm))
  have h4 : ∀ i, UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) z.l 1 = fun j' => z.z j' i := fun i => by
    have e : (fun t => z.l (1 * S.ex (S.Y i) t)) = fun t j' => t * z.z j' i := by
      funext t j'; rw [one_mul, z.l_Y]
    have : HasDerivAt (fun t (j' : Fin r) => t * z.z j' i) (fun j' => z.z j' i) 0 :=
      hasDerivAt_pi.2 fun j' => by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (z.z j' i)
    rw [UnitaryBaseChange.rightLieDerivative₂, e]; exact this.deriv
  have h5 : f 1 = Pi.single j 1 := by
    rw [h3, rightDeriv_eq_sum_of_vecY z.l_smooth _ _ (z.hZ j)]
    funext j'
    simp only [h4, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have := z.orth j j'
    rw [dotProduct] at this
    rw [this]
    simp [Pi.single_apply, eq_comm]
  change f t = _
  rw [ft, h5]
  funext j'; simp [Pi.single_apply]
def s (x : G) : G := x * E z (-z.l x)
theorem s_K {q : G} (hq : q ∈ S.K) (x : G) : s z (x * q) = s z x * q := by
  simp only [s, z.l_mul, z.l_K q hq, add_zero]
  rw [mul_assoc, mul_assoc, cen]
theorem s_Z (j t) (x : G) : s z (x * S.ex (z.Z j) t) = s z x := by
  have e : -z.l (x * S.ex (z.Z j) t) = -z.l x + Pi.single j (-t) := by
    rw [z.l_mul, l_Z, neg_add, Pi.single_neg]
  rw [s, e, E, expProd_add, ← E, ← E, E_single, ← mul_assoc, mul_assoc x, z.comm, ← mul_assoc, mul_assoc, ← S.toLG.ex_add]
  simp [S.toLG.ex_zero, s]
theorem s_Y (i t) (x : G) : s z (x * S.ex (S.Y i) t) = s z x * S.ex (S.Y i) t * E z (t • fun j => -z.z j i) := by
  have e : -z.l (x * S.ex (S.Y i) t) = -z.l x + t • fun j => -z.z j i := by
    rw [z.l_mul]; funext j; simp [z.l_Y]; ring
  have c := cen z (List.finRange r) (-z.l x) (S.ex (S.Y i) t)
  rw [s, e, E, expProd_add, ← E, ← E, s]
  calc _ = x * (S.ex (S.Y i) t * E z (-z.l x)) * E z (t • fun j => -z.z j i) := by simp only [mul_assoc]
    _ = _ := by rw [← c]; simp only [mul_assoc]
theorem inv_E {n : G → V} (h : ∀ j x t, n (x * S.ex (z.Z j) t) = n x) (l u x) : n (x * ExponentialListProduct z l u) = n x := by
  induction l generalizing x with
  | nil => simp [expProd_nil]
  | cons a l ih => rw [expProd_cons, ← mul_assoc, ih, h]
theorem cont_E : Continuous (E z) := S.emb.continuous_iff.2 (contDiff_exponentialListProduct z _).continuous
theorem cont_s : Continuous (s z) := continuous_id.mul ((cont_E z).comp z.l_smooth.cont.neg)
theorem smooth_comp_section {f : G → V} (h : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG f) : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (s z x) := fun x₀ => by
  obtain ⟨F, h1, h2⟩ := h (s z x₀)
  obtain ⟨F', h3, h4⟩ := z.l_smooth x₀
  refine ⟨fun M => F (M * S.r (E z (-F' M))), h1.comp (contDiff_id.mul ((contDiff_exponentialListProduct z _).comp h3.neg)), ?_⟩
  filter_upwards [h4, (cont_s z).continuousAt.eventually h2] with y a b
  rw [b, s, map_mul, a]
theorem rightDeriv_comp_s {f : G → V} (h : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG f) (i : ι) (x : G) : UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) (fun y => f (s z y)) x =
    UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y i) f (s z x) - ∑ j, z.z j i • UnitaryBaseChange.rightLieDerivative₂ S.toLG (z.Z j) f (s z x) := by
  obtain ⟨T, h1, -, h2⟩ := h.exT (s z x)
  have hE := hasDerivAt_expProd z (List.finRange r) fun j => -z.z j i
  rw [← Fin.sum_univ_def] at hE
  have hd : HasDerivAt (fun t => S.r (s z x * S.ex (S.Y i) t * E z (t • fun j => -z.z j i)))
      (S.r (s z x) * (S.Y i).1 + S.r (s z x) * ∑ j, -z.z j i • (z.Z j).1) 0 := by
    simp only [map_mul]
    exact (((S.toLG.ex_d (S.Y i) 0).const_mul (S.r (s z x))).mul hE).congr_deriv (by simp [S.toLG.ex_zero, expProd_zero])
  have := h1 _ _ 0 (by simp [S.toLG.ex_zero, expProd_zero]) hd
  have e : (fun t => f (s z (x * S.ex (S.Y i) t))) = fun t => f (s z x * S.ex (S.Y i) t * E z (t • fun j => -z.z j i)) := by
    funext t; rw [s_Y]
  rw [UnitaryBaseChange.rightLieDerivative₂, e, this.deriv, h2, map_add]
  simp only [h2, neg_smul, Finset.sum_neg_distrib, mul_neg, map_neg, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, sub_eq_add_neg]
end CentralSliceExponential
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BasicFormExactness
open FirstOrderOperators WedgeContractionCliffordRelations BasicFormProjection CentralSliceExponential
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {r : ℕ}
theorem wd_mv (v : ι → ℝ) (u : ComplexExteriorCoeffs ι) : wd v *ᵥ u = ∑ i, v i • (eps ℂ i *ᵥ u) := by
  rw [wd, sum_mv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, real_smul_eq_ofReal_smul]
def wdM : (ι → ℝ) →ₗ[ℝ] ComplexExteriorMatrix ι where
  toFun := wd
  map_add' a b := by simp [wd, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [wd, Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_assoc c, Complex.real_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
theorem wedgeMap_apply (v : ι → ℝ) : wdM v = wd v := rfl
theorem wd_single (i : ι) : wd (Pi.single i 1) = eps ℂ i := by simp [wd, Pi.single_apply]
variable {z : Fin r → ι → ℝ} (o : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0)
include o
theorem key (i : ι) : proj z * eps ℂ i = eps ℂ i * proj z - ∑ j, z j i • (wd (z j) * proj z) := by
  let f : ι → ℝ := Pi.single i 1 - ∑ j, z j i • z j
  have hf : ∀ l, z l ⬝ᵥ f = 0 := fun l => by
    simp only [f, dotProduct_sub, dotProduct_sum, dotProduct_smul, o, smul_eq_mul]
    simp
  have e1 : wd f = eps ℂ i - ∑ j, z j i • wd (z j) := by
    rw [← wedgeMap_apply, map_sub, map_sum, wedgeMap_apply, wd_single]
    simp only [map_smul, wedgeMap_apply]
  have e2 : eps ℂ i = wd f + ∑ j, z j i • wd (z j) := by rw [e1]; abel
  have c : Commute (proj z) (wd f) := proj_comm fun j => P_wd j f (hf j)
  have e3 : proj z * eps ℂ i = wd f * proj z := by
    rw [← c.eq]; nth_rewrite 1 [e2]
    rw [mul_add, Finset.mul_sum]
    simp [proj_wd o]
  rw [e3, e1, sub_mul, Finset.sum_mul]
  simp only [smul_mul_assoc]
omit o in
theorem swap (D : ι → ComplexExteriorCoeffs ι) : ∑ i, ∑ j, z j i • (wd (z j) *ᵥ D i) = ∑ i, eps ℂ i *ᵥ ∑ j, z j i • ∑ l, z j l • D l := by
  simp only [mv_sum, mulVec_smul]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => z j i • _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← mulVec_smul]
  rw [← mv_sum, wd_mv]
  simp only [mv_sum, mulVec_smul]
theorem alg (D : ι → ComplexExteriorCoeffs ι) : ∑ i, eps ℂ i *ᵥ (proj z *ᵥ D i - ∑ j, z j i • ∑ l, z j l • (proj z *ᵥ D l)) =
    proj z *ᵥ ∑ i, eps ℂ i *ᵥ D i := by
  rw [mv_sum]
  simp only [mulVec_mulVec, key o, sub_mulVec, mulVec_sub, Finset.sum_sub_distrib]
  congr 1
  have h := swap (z := z) fun l => proj z *ᵥ D l
  simp only [mulVec_mulVec] at h
  simp only [sum_mv, smul_mulVec]
  exact h.symm
omit o
theorem card_eps {a : ι} {P Q : Finset ι} (h : eps ℂ a P Q ≠ 0) : P.card = Q.card + 1 := by
  simp only [eps, of_apply] at h
  split_ifs at h with c
  · rw [c.2, Finset.card_insert_of_notMem c.1]
  · exact absurd rfl h
def prj (k : ℕ) : ComplexExteriorMatrix ι := diagonal fun P : Finset ι => if P.card = k then (1 : ℂ) else 0
theorem prj_eps (k : ℕ) (i : ι) : prj (k + 1) * eps ℂ i = eps ℂ i * prj k := by
  ext P Q
  rw [prj, prj, diagonal_mul, mul_diagonal]
  by_cases h : eps ℂ i P Q = 0
  · simp [h]
  · simp [card_eps h]
theorem prj_t (k : ℕ) : (prj k : ComplexExteriorMatrix ι)ᵀ = prj k := by simp [prj]
theorem eps_transpose_mul_degreeProjection (k : ℕ) (i : ι) : (eps ℂ i)ᵀ * prj (k + 1) = prj k * (eps ℂ i)ᵀ := by
  have := congrArg Matrix.transpose (prj_eps (ι := ι) k i)
  simpa [Matrix.transpose_mul, prj_t] using this
theorem prj_wd (k : ℕ) (w : ι → ℝ) : wd w * prj k = prj (k + 1) * wd w := by
  simp only [wd, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, prj_eps]
theorem prj_contr (k : ℕ) (w : ι → ℝ) : contr w * prj (k + 1) = prj k * contr w := by
  simp only [contr, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, eps_transpose_mul_degreeProjection]
theorem P_prj (j : Fin r) (k : ℕ) : Commute (P z j) (prj k) := by
  show contr (z j) * wd (z j) * prj k = prj k * (contr (z j) * wd (z j))
  rw [mul_assoc, prj_wd, ← mul_assoc, prj_contr, mul_assoc]
theorem prj_fix {k : ℕ} {v : ComplexExteriorCoeffs ι} (h : ∀ P : Finset ι, P.card ≠ k → v P = 0) : prj k *ᵥ v = v := by
  funext P
  rw [prj, mulVec_diagonal]
  by_cases e : P.card = k
  · simp [e]
  · simp [e, h P e]
theorem prj_zero {k : ℕ} (v : ComplexExteriorCoeffs ι) {P : Finset ι} (h : P.card ≠ k) : (prj k *ᵥ v) P = 0 := by
  rw [prj, mulVec_diagonal]; simp [h]
theorem slice_core (z : CentralDirections S r) (k : ℕ) {n b : G → Finset ι → ℂ} (hn : n ∈ BasicFormResolution.BasicForms S z (k + 1)) (hb : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG b)
    (hK : ∀ q ∈ S.K, ∀ x, complexify₂ (Lam (S.adp q)) *ᵥ b (x * q) = b x) (hdeg : ∀ x (P : Finset ι), P.card ≠ k → b x P = 0)
    (hd : BasicFormResolution.dG S b = n) : ∃ m ∈ BasicFormResolution.BasicForms S z k, BasicFormResolution.dG S m = n := by
  obtain ⟨-, -, n3, -⟩ := mem_Nf.1 hn
  have hpb : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun y => proj z.z *ᵥ b y := hb.comp (mvL (proj z.z)).contDiff
  refine ⟨fun x => proj z.z *ᵥ b (s z x), mem_Nf.2 ⟨smooth_comp_section z hpb, fun q hq x => ?_, fun j x => ⟨?_, fun t => ?_⟩, fun x P h => ?_⟩, ?_⟩
  · have hz : ∀ j, S.adp q *ᵥ z.z j = z.z j := fun j => adp_mulVec_eq_self_of_commute S hq _ (by
      rw [← z.hZ j]; exact comm_lie S _ fun t => (z.comm j t q).symm)
    have c := proj_Lam (S.adp q) (S.adjointP_orthogonal q hq) hz
    rw [s_K z hq, mulVec_mulVec, ← c.eq, ← mulVec_mulVec, hK q hq]
  · rw [mulVec_mulVec, contr_proj z.orth, zero_mulVec]
  · rw [s_Z]
  · have c : Commute (proj z.z) (prj k) := proj_comm fun j => P_prj j k
    rw [← prj_fix (hdeg (s z x)), mulVec_mulVec, c.eq, ← mulVec_mulVec]
    exact prj_zero _ h
  · funext x
    rw [dG_eq_sum_eps_mulVec_dR]
    have e : ∀ j, UnitaryBaseChange.rightLieDerivative₂ S.toLG (z.Z j) (fun y => proj z.z *ᵥ b y) (s z x) =
        ∑ l, z.z j l • (proj z.z *ᵥ UnitaryBaseChange.rightLieDerivative₂ S.toLG (S.Y l) b (s z x)) := fun j => by
      rw [dR_eq_sum_smul_basis hpb _ _ (z.hZ j)]; simp only [rightDeriv_mulVec hb]
    simp only [rightDeriv_comp_s z hpb, e, rightDeriv_mulVec hb]
    rw [alg z.orth, ← dG_eq_sum_eps_mulVec_dR, hd, proj_fix z.orth fun j => (n3 j _).1]
    exact inv_E z (fun j x t => (n3 j x).2 t) _ _ x
theorem basic_forms_exact (hC : Calc) (hP : PoincareLemmaSymmetricSpace) (hst : IsStarShapedChart S) (z : CentralDirections S r) :
    (∀ n, n ∈ BasicFormResolution.BasicForms S z 0 → BasicFormResolution.dG S n = 0 → ∀ x x', n x = n x') ∧
    ∀ k n, n ∈ BasicFormResolution.BasicForms S z (k + 1) → BasicFormResolution.dG S n = 0 → ∃ m ∈ BasicFormResolution.BasicForms S z k, BasicFormResolution.dG S m = n := by
  have st : Star := fun ι _ _ => CliffordFockStar.star_core ι
  obtain ⟨h1, -⟩ := hP hC st G A ι κ PUnit S lieGroup_punit hst inferInstance
  have hCs := (hC G A ι κ PUnit S lieGroup_punit ⊥ TrivialPointLevel).2.1
  refine ⟨fun n hn h0 x x' => ?_, fun k n hn h0 => ?_⟩
  · obtain ⟨hs, he, -, hd⟩ := mem_Nf.1 hn
    exact (h1 (ext n) 0 (form_ext hs he) (fun x P h => hd x.1 P h) (funext fun p => congrFun h0 p.1)).1 rfl
      (x, PUnit.unit) (x', PUnit.unit)
  · obtain ⟨hs, he, -, hd⟩ := mem_Nf.1 hn
    obtain ⟨β, hβ, hβd⟩ := (h1 (ext n) (k + 1) (form_ext hs he) (fun x P h => hd x.1 P h)
      (funext fun p => congrFun h0 p.1)).2 (Nat.succ_ne_zero k)
    obtain ⟨-, -, -, -, -, -, f7, -⟩ := hCs β hβ
    have hF1 := f7 k
    let b : G → Finset ι → ℂ := fun x => β (x, PUnit.unit)
    have hbS : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG b := hβ.2 _
    have e : (fun x (P : Finset ι) => if P.card = k then b x P else 0) = fun y => prj k *ᵥ b y :=
      funext fun x => funext fun P => by
        rw [prj, mulVec_diagonal]
        by_cases c : P.card = k <;> simp [c]
    refine slice_core z k hn (b := fun x P => if P.card = k then b x P else 0) (hF1.2 PUnit.unit)
      (fun q hq x => hF1.1.eqK q hq (x, PUnit.unit)) (fun x P h => by simp [h]) ?_
    funext x
    have e2 : BasicFormResolution.dG S b x = n x := congrFun hβd (x, PUnit.unit)
    rw [e, dG_eq_sum_eps_mulVec_dR]
    simp only [rightDeriv_mulVec hbS, mulVec_mulVec, ← prj_eps]
    simp only [← mulVec_mulVec]
    rw [← mv_sum, ← dG_eq_sum_eps_mulVec_dR, e2]
    exact prj_fix fun P h => hd x P h
end BasicFormExactness
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
theorem BasicFormResolution.adC_holds : BasicFormResolution.AdC := by
  intro G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ q hq hc
  exact WedgeContractionCliffordRelations.adp_eq_one_of_mem_center S hq hc
theorem BasicFormResolution.basicFormResolution_dG_holds : BasicFormResolution.BasicFormsDifferential := by
  intro hC G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ r z k n h
  exact BasicFormProjection.dG_mem_succ_and_dG_dG_eq_zero hC z k h
theorem BasicFormResolution.exG_holds : BasicFormResolution.ExG := by
  intro hC hP G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ hst r z
  exact BasicFormExactness.basic_forms_exact hC hP hst z
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LocallyFiniteTranslateSum
open WedgeContractionCliffordRelations
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {T : Type} (σ : T → G × Gf)

theorem smooth_of_locally_eq_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : G → V}
    (h : ∀ x, ∃ ψ : G → V, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG ψ ∧ ∀ᶠ y in 𝓝 x, φ y = ψ y) : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG φ := by
  intro x
  obtain ⟨ψ, hψ, e⟩ := h x
  obtain ⟨F, hF, e'⟩ := hψ x
  exact ⟨F, hF, (e.and e').mono fun y h => h.1.trans h.2⟩

theorem dExt_congr {c c' : Frm G Gf ι} (x : G × Gf) (h : ∀ᶠ g in 𝓝 x.1, c (g, x.2) = c' (g, x.2)) :
    dExt S c x = dExt S c' x := by
  unfold dExt dRight
  congr 1; funext i; congr 1
  apply Filter.EventuallyEq.deriv_eq
  have := ((continuous_const_mul x.1).comp (S.ex_cont (S.Y i))).tendsto 0
  simp only [Function.comp_def, S.ex_zero, mul_one] at this
  exact this.eventually h

theorem dExt_zero_of {g : Frm G Gf ι} (x : G × Gf) (h : ∀ᶠ w in 𝓝 x.1, g (w, x.2) = 0) : dExt S g x = 0 := by
  rw [dExt_congr (c' := 0) x h]
  simp [dExt, dRight]

def tr (g : Frm G Gf ι) : Frm G Gf ι := fun x => ∑ᶠ t, g (σ t * x)
def LF (g : Frm G Gf ι) : Prop := ∀ x : G × Gf, ∃ W ∈ 𝓝 x.1, {t | ∃ w ∈ W, g (σ t * (w, x.2)) ≠ 0}.Finite
def sh (s : G × Gf) (g : Frm G Gf ι) : Frm G Gf ι := fun x => g (s * x)

variable {σ}
theorem smooth_sh {g : Frm G Gf ι} (hg : IsSmoothForm₂ S g) (s : G × Gf) : IsSmoothForm₂ S (sh s g) :=
  fun y => (hg (s.2 * y)).shL s.1

theorem dExt_sh (g : Frm G Gf ι) (s x : G × Gf) : dExt S (sh s g) x = dExt S g (s * x) := by
  have e : ∀ u : G, s * (x.1 * u, x.2) = ((s * x).1 * u, (s * x).2) := fun u =>
    Prod.ext (by simp [mul_assoc]) (by simp)
  simp only [dExt, dRight, sh, e]

theorem dExt_finset_sum (F : Finset T) (g : T → Frm G Gf ι) (h : ∀ t, IsSmoothForm₂ S (g t)) (x : G × Gf) :
    dExt S (fun z => ∑ t ∈ F, g t z) x = ∑ t ∈ F, dExt S (g t) x := by
  have e : ∀ Z, dRight S Z (fun z => ∑ t ∈ F, g t z) x = ∑ t ∈ F, dRight S Z (g t) x := fun Z => by
    have : HasDerivAt (fun e => ∑ t ∈ F, g t (x.1 * S.ex Z e, x.2)) (∑ t ∈ F, dRight S Z (g t) x) 0 :=
      HasDerivAt.fun_sum fun t _ => (h t x.2).hR Z x.1
    exact this.deriv
  simp only [dExt, e, Matrix.mulVec_sum]
  exact Finset.sum_comm

theorem dz {g : Frm G Gf ι} {t : T} {w : G} {y : Gf} {W : Set G} (hW : W ∈ 𝓝 w)
    (h : ∀ w' ∈ W, g (σ t * (w', y)) = 0) : dExt S g (σ t * (w, y)) = 0 := by
  rw [← dExt_sh]
  exact dExt_zero_of (w, y) (by filter_upwards [hW] with w' hw' using h w' hw')

theorem LF.dExt {g : Frm G Gf ι} (hl : LF σ g) : LF σ (dExt S g) := by
  intro x
  obtain ⟨W, hW, hf⟩ := hl x
  refine ⟨interior W, interior_mem_nhds.2 hW, hf.subset ?_⟩
  rintro t ⟨w, hw, hne⟩
  by_contra hc
  apply hne
  refine dz (mem_interior_iff_mem_nhds.1 hw) fun w' hw' => ?_
  by_contra h'
  exact hc ⟨w', hw', h'⟩

theorem tr_loc {g : Frm G Gf ι} (hl : LF σ g) (x : G × Gf) : ∃ (F : Finset T) (W : Set G), W ∈ 𝓝 x.1 ∧
    (∀ w ∈ W, ∀ t ∉ F, ∀ w' ∈ W, g (σ t * (w', x.2)) = 0) ∧ ∀ w ∈ W, tr σ g (w, x.2) = ∑ t ∈ F, g (σ t * (w, x.2)) := by
  obtain ⟨W, hW, hf⟩ := hl x
  have z : ∀ t ∉ hf.toFinset, ∀ w' ∈ W, g (σ t * (w', x.2)) = 0 := fun t ht w' hw' => by
    by_contra h
    exact ht (hf.mem_toFinset.2 ⟨w', hw', h⟩)
  refine ⟨hf.toFinset, W, hW, fun _ _ => z, fun w hw => ?_⟩
  refine finsum_eq_sum_of_support_subset _ fun t ht => ?_
  by_contra h
  exact ht (z t h w hw)

theorem smooth_tr₂ {g : Frm G Gf ι} (hg : IsSmoothForm₂ S g) (hl : LF σ g) : IsSmoothForm₂ S (tr σ g) := by
  intro y
  refine smooth_of_locally_eq_smooth fun x => ?_
  obtain ⟨F, W, hW, -, e⟩ := tr_loc hl (x, y)
  refine ⟨fun w => ∑ t ∈ F, g (σ t * (w, y)), IsLocallySmoothRestriction.sum F fun t => smooth_sh hg (σ t) y, ?_⟩
  filter_upwards [hW] with w hw using e w hw

theorem dExt_tr {g : Frm G Gf ι} (hg : IsSmoothForm₂ S g) (hl : LF σ g) : dExt S (tr σ g) = tr σ (dExt S g) := by
  funext x
  obtain ⟨F, W, hW, z, e⟩ := tr_loc hl x
  have h1 : dExt S (tr σ g) x = dExt S (fun z => ∑ t ∈ F, sh (σ t) g z) x :=
    dExt_congr x (by filter_upwards [hW] with w hw using e w hw)
  rw [h1, dExt_finset_sum F _ (fun t => smooth_sh hg _)]
  simp only [dExt_sh]
  symm
  refine finsum_eq_sum_of_support_subset _ fun t ht => ?_
  by_contra h
  exact ht (dz (y := x.2) hW (z x.1 (mem_of_mem_nhds hW) t h))

theorem tr_add {g g' : Frm G Gf ι} (hl : LF σ g) (hl' : LF σ g') : tr σ (g + g') = tr σ g + tr σ g' := by
  funext x
  obtain ⟨F, W, hW, z, e⟩ := tr_loc hl x
  obtain ⟨F', W', hW', z', e'⟩ := tr_loc hl' x
  have m := mem_of_mem_nhds hW
  have m' := mem_of_mem_nhds hW'
  exact finsum_add_distrib
    ((F.finite_toSet).subset fun t ht => by
      by_contra h
      exact ht (z _ m t h _ m))
    ((F'.finite_toSet).subset fun t ht => by
      by_contra h
      exact ht (z' _ m' t h _ m'))

theorem LF.add {g g' : Frm G Gf ι} (hl : LF σ g) (hl' : LF σ g') : LF σ (g + g') := by
  intro x
  obtain ⟨W, hW, hf⟩ := hl x
  obtain ⟨W', hW', hf'⟩ := hl' x
  refine ⟨W ∩ W', inter_mem hW hW', (hf.union hf').subset ?_⟩
  rintro t ⟨w, ⟨h1, h2⟩, hne⟩
  by_contra hc
  rw [Set.mem_union, not_or] at hc
  apply hne
  have a : g (σ t * (w, x.2)) = 0 := by
    by_contra h
    exact hc.1 ⟨w, h1, h⟩
  have b : g' (σ t * (w, x.2)) = 0 := by
    by_contra h
    exact hc.2 ⟨w, h2, h⟩
  simp [a, b]

theorem LF.neg {g : Frm G Gf ι} (hl : LF σ g) : LF σ (-g) := by
  intro x
  obtain ⟨W, hW, hf⟩ := hl x
  exact ⟨W, hW, hf.subset fun t ⟨w, h1, h2⟩ => ⟨w, h1, by simpa using h2⟩⟩

theorem mulVec_list (a : Matrix (Finset ι) (Finset ι) ℂ) (l : List (Matrix (Finset ι) (Finset ι) ℂ)) (u : Finset ι → ℂ) :
    (a :: l).prod *ᵥ u = a *ᵥ (l.prod *ᵥ u) := by
  rw [List.prod_cons, Matrix.mulVec_mulVec]

theorem prod_wd (l : List (ι → ℝ)) (w : ι → ℝ) (h : ∀ v ∈ l, v ⬝ᵥ w = 0) :
    (l.map contr).prod * wd w = (-1 : ℂ) ^ l.length • (wd w * (l.map contr).prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    have h2 := c_w a w
    rw [h a List.mem_cons_self] at h2
    simp only [Complex.ofReal_zero, zero_smul] at h2
    have h3 : contr a * wd w = -(wd w * contr a) := eq_neg_of_add_eq_zero_left h2
    simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc, h1, mul_smul_comm]
    rw [← mul_assoc, h3, pow_succ]
    simp [mul_assoc, neg_mul]

theorem contr_low (v : ι → ℝ) {k : ℕ} {u : Finset ι → ℂ} (hu : ∀ P : Finset ι, k + 1 ≤ P.card → u P = 0)
    (P : Finset ι) (hP : k ≤ P.card) : (contr v *ᵥ u) P = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun Q _ => ?_
  by_cases hQ : k + 1 ≤ Q.card
  · rw [hu Q hQ, mul_zero]
  have : contr v P Q = 0 := by
    simp only [contr, Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : eps ℂ i Q P = 0 := by
      by_contra h
      have := UnitaryBaseChange.UnitaryModuleCohomology.eps_card h
      omega
    simp [this]
  rw [this, zero_mul]

theorem list_low (l : List (ι → ℝ)) (k : ℕ) (u : Finset ι → ℂ) (hu : ∀ P : Finset ι, k + l.length ≤ P.card → u P = 0)
    (P : Finset ι) (hP : k ≤ P.card) : ((l.map contr).prod *ᵥ u) P = 0 := by
  induction l generalizing k P with
  | nil => simpa using hu P (by simpa using hP)
  | cons a l ih =>
    rw [List.map_cons, mulVec_list]
    refine contr_low a (fun Q hQ => ih (k + 1) (fun R hR => hu R ?_) Q hQ) P hP
    simp only [List.length_cons]; omega

theorem list_zero (l : List (ι → ℝ)) (h : l.length = Fintype.card ι + 1) (u : Finset ι → ℂ) : (l.map contr).prod *ᵥ u = 0 := by
  funext P
  refine list_low l 0 u (fun Q hQ => ?_) P (Nat.zero_le _)
  have := Finset.card_le_univ Q
  omega

end LocallyFiniteTranslateSum
end LocallySymmetricDeRham
end
end
