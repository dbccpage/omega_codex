import Mathlib.Algebra.Module.StablyFree.Basic
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.FourierCube
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.QuasiPeriod

section

section
open Abc.Galois
namespace Abc.ThetaFunction

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def IsSignSection (Ω : Matrix n n ℂ) (L : AddSubgroup (RatVector n)) (F : RealVector n → ℂ) :
    Prop :=
  IsHolomorphicSection Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧
    levelTranslate 1 (toRealVector b) F = ε • F

structure IsAlgebraicTheta {M : AlgNumberField} (E : ℚ → AlgNumbers) (θ : RatVector n →
    AlgNumbers) (Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)) :
    Prop where
  tht : ∀ r, 2 ≤ r → IsThetaValues r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, ActsOnValues E θ g.1 N U ∧ ∀ a : RatVector n,
    N • a ∈ integralLattice n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgNumbers, ∀ g : AbsGalois M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  unr : ∃ m, ∀ g : AbsGalois M, IsInertiaAbove m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  cx : ∀ e : AlgNumbers →+* ℂ, ∃ Ω F, IsPeriodMatrix Ω ∧ IsSignSection Ω (integralLattice n) F ∧
    ∀ N : ℕ, N ≠ 0 → ∃ U : RatVector n →ₗ[ℚ] RatVector n,
    (∀ l ∈ integralLattice n, U l ∈ integralLattice n) ∧ ∀ a, N • a ∈ integralLattice n →
      e (θ a) = F (toRealVector (U a)) ∧
      ∀ b, N • b ∈ integralLattice n →
        e (E (ratSymplectic a b)) = expPiI (ratSymplectic (U a) (U b))

structure IsComplexModel (e : AlgNumbers →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ →
    AlgNumbers) (θ : RatVector n → AlgNumbers) : Prop where
  sg : IsPeriodMatrix Ω
  ex : ∀ t, e (E t) = expPiI t
  th : ∀ a, realTheta Ω (toRealVector a) = c * e (θ a)

end Abc.ThetaFunction

end

namespace Abc.ThetaFunction

open Matrix
open NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def IsComplexLinear (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : RatVector n → RatVector n') :
    Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, periodPoint Ω' (toRealVector (φ a)) = N *ᵥ periodPoint Ω
    (toRealVector a)

end

end Abc.ThetaFunction

section
open Abc.Galois
namespace Abc.ThetaFunction

open Matrix
open NumberField

structure HasGaloisLaw {n : Type} [Fintype n] [DecidableEq n] {M : AlgNumberField} (E : ℚ →
    AlgNumbers) (θ : RatVector n → AlgNumbers)
    (Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, ActsOnValues E θ g.1 N U ∧ ∀ a : RatVector n,
    N • a ∈ integralLattice n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgNumbers, ∀ g : AbsGalois M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure IsPairingSum {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → RatVector n →ₗ[ℚ] RatVector n') (N : ℕ) : Prop where
  lin : ∀ i, IsComplexLinear Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, ratSymplectic (φ i a) (φ i b) = ratSymplectic a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ integralLattice n, N • φ i a ∈ integralLattice n'

end Abc.ThetaFunction

end

end

section

section
open Abc.Galois
namespace Abc.ThetaFunction

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgNumberField} [NumberField M] {E : ℚ →
    AlgNumbers} {θ : RatVector n → AlgNumbers}
  {Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)} {e : AlgNumbers →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RatVector n)} {R : Finset (RatVector n)} {F : RealVector n → ℂ}
section
open Complex

theorem exists_complexStructure_of_isPeriodMatrix (h : IsPeriodMatrix Ω) :
    ∃ J : RealVector n → RealVector n, (∀ a, periodPoint Ω (J a) = Complex.I • periodPoint Ω a) ∧
    (∀ a b, realSymplectic (J a) (J b) = realSymplectic a b ∧
      realSymplectic (J a) b = realSymplectic (J b) a) ∧
      ∀ a ≠ 0, 0 < realSymplectic (J a) a := by
  obtain ⟨E, hE⟩ := h.exists_continuousLinearEquiv_periodMap
  choose J hJ using fun a => E.surjective (Complex.I • periodPoint Ω a)
  rw [hE] at hJ
  have d := dotProduct_periodMap_swap h.1
  have im : ∀ a b : RealVector n,
    (complexOfReal a.1 ⬝ᵥ periodPoint Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [im_complexOfReal_dotProduct, ← im_mulVec_complexOfReal]
    simp [periodPoint, complexOfReal]
  refine ⟨J, hJ, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [hJ, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (realSymplectic (J a) (J b) : ℂ) = realSymplectic a b + Complex.I *
      (realSymplectic (J a) b - realSymplectic (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (complexOfReal b.1 ⬝ᵥ periodPoint Ω a - complexOfReal a.1 ⬝ᵥ periodPoint Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg
      Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [hJ, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (hJ a)).symm
    simpa [periodPoint, a1, a2, complexOfReal, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def firstPeriodMatrix (T : RealVector n → RealVector n) : Matrix n n ℂ :=
  (Matrix.of fun j => periodPoint Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def secondPeriodMatrix (T : RealVector n → RealVector n) : Matrix n n ℂ :=
  (Matrix.of fun j => periodPoint Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem bijective_of_symplectic {T : RealVector n →ₗ[ℝ] RealVector n} (hs : ∀ a b,
    realSymplectic (T a) (T b) = realSymplectic a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [realSymplectic, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by
      linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem isPeriodMatrix_symplectic_action (h : IsPeriodMatrix Ω)
    {T₀ : RealVector n →ₗ[ℝ] RealVector n} (k : ∀ a b,
    realSymplectic (T₀ a) (T₀ b) = realSymplectic a b) :
    (secondPeriodMatrix Ω T₀).det ≠ 0 ∧
      IsPeriodMatrix ((secondPeriodMatrix Ω T₀)⁻¹ * firstPeriodMatrix Ω T₀) ∧
      ∀ a, periodPoint Ω (T₀ a) = secondPeriodMatrix Ω T₀ *ᵥ periodPoint
        ((secondPeriodMatrix Ω T₀)⁻¹ * firstPeriodMatrix Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : RealVector n ≃ₗ[ℝ] RealVector n, T₀ = T :=
    ⟨.ofBijective T₀ (bijective_of_symplectic k), rfl⟩
  replace k : ∀ a b, realSymplectic (T a) (T b) = realSymplectic a b := k
  obtain ⟨J, j1, j2, j3⟩ := exists_complexStructure_of_isPeriodMatrix h
  obtain ⟨E, hE⟩ := h.exists_continuousLinearEquiv_periodMap
  let φ := T.trans E.toLinearEquiv
  have φe : ∀ a, φ a = periodPoint Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [φe, φe, T.apply_symm_apply, j1]
  have k' : ∀ a b, realSymplectic (T.symm a) b = realSymplectic a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have k2 : ∀ a b, realSymplectic (K a) (K b) = realSymplectic a b ∧
    realSymplectic (K a) b = realSymplectic (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (j2 _ _).1, k], by rw [k', k', (j2 _ _).2]⟩
  have k3 : ∀ a ≠ 0, 0 < realSymplectic (K a) a := fun a ha => k' _ _ ▸ j3 _ (by simpa using ha)
  have e : ∀ a : RealVector n,
    φ a = firstPeriodMatrix Ω T.toLinearMap *ᵥ complexOfReal a.1 + secondPeriodMatrix Ω
    T.toLinearMap *ᵥ complexOfReal a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [φe]
      ext i
      simp [firstPeriodMatrix, secondPeriodMatrix, mulVec, dotProduct, complexOfReal, mul_comm]
  generalize firstPeriodMatrix Ω T.toLinearMap = A, secondPeriodMatrix Ω T.toLinearMap = N at e ⊢
  have c0 : complexOfReal (0 : n → ℝ) = 0 := complexOfReal_zero
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = complexOfReal (fun i => (v i).re) + Complex.I • complexOfReal fun i =>
        (v i).im := by
        ext i
        simp [complexOfReal, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have y0 : ((0, y) : RealVector n) = 0 := by_contra fun m => (k3 _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [realSymplectic])
      obtain rfl : y = 0 := congrArg Prod.snd y0
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ periodPoint (N⁻¹ * A) a = φ a := fun a => by
    rw [periodPoint, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [periodPoint, complexOfReal, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := k2 (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [realSymplectic, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (φe a).symm.trans (p a).symm⟩
  have := k3 (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [realSymplectic] using this

end

omit [Fintype n] [DecidableEq n] in
theorem realVector_add_of_rat (a b : RatVector n) :
    toRealVector (a + b) = toRealVector a + toRealVector b := by ext <;> simp [toRealVector]

omit [DecidableEq n] in
theorem symplectic_realVector (a b : RatVector n) :
    realSymplectic (toRealVector a) (toRealVector b) = ratSymplectic a b := by
      simp [realSymplectic, ratSymplectic, toRealVector, dotProduct]

theorem denseRange_realVector : DenseRange (toRealVector : RatVector n → RealVector n) :=
  dense_isRationalVector.mono fun _ => exists_realVector_eq_of_rational

theorem exists_real_extension_of_symplectic {T : RatVector n ≃ₗ[ℚ] RatVector n} (h : ∀ a b,
    ratSymplectic (T a) (T b) = ratSymplectic a b) :
    ∃ T' : RealVector n →L[ℝ] RealVector n, (∀ a, T' (toRealVector a) = toRealVector (T a)) ∧ ∀ a b,
      realSymplectic (T' a) (T' b) = realSymplectic a b := by
  let r : RatVector n →ₗ[ℚ] RealVector n :=
    (AddMonoidHom.mk' toRealVector realVector_add_of_rat).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => toRealVector (T (b' i)))
  have e : ∀ a, T' (toRealVector a) = toRealVector (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : toRealVector (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [toRealVector, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (toRealVector (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => denseRange_realVector.induction_on₂ (p := fun x y =>
    realSymplectic (T' x) (T' y) = realSymplectic x y)
    (isClosed_eq (by unfold realSymplectic; fun_prop) (by
      unfold realSymplectic; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, symplectic_realVector, symplectic_realVector, h]

end Abc.ThetaFunction

end

section
open Abc.Galois
namespace Abc.ThetaFunction

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : AlgNumberField} [NumberField M]
  {E : ℚ → AlgNumbers} {θ : RatVector n → AlgNumbers} {Φ : AbsGalois M →* AddMonoid.End
    (RatVector n ⧸ integralLattice n)} {θ' : RatVector n' → AlgNumbers}
  {Φ' : AbsGalois M →* AddMonoid.End (RatVector n' ⧸ integralLattice n')} {e : AlgNumbers →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def rationalComponent (l : ℝ →ₗ[ℚ] ℚ) : RealVector n →ₗ[ℚ] RatVector n :=
  (l.compLeft n).prodMap (l.compLeft n)

noncomputable def rationalInclusion : RatVector n →ₗ[ℚ] RealVector n :=
  (AddMonoidHom.mk' toRealVector realVector_add_of_rat).toRatLinearMap

omit [Fintype n] in
theorem rationalPart_smul_real (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : RatVector n) :
    rationalComponent l (t • toRealVector a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [rationalComponent, toRealVector, this]

omit [Fintype n] in
theorem eq_of_rationalPart_eq {x y : RealVector n} (h : ∀ l,
    rationalComponent l x = rationalComponent l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem exists_basis_real_rational :
    ∃ (b : Module.Basis (n ⊕ n) ℝ (RealVector n)) (b' : Module.Basis (n ⊕ n) ℚ (RatVector n)),
    (∀ i, toRealVector (b' i) = b i) ∧ ∀ a ∈ integralLattice n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [toRealVector, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := mem_integralLattice_iff_exists_intCast.1 ha
    rcases i with i | i <;> simp

theorem real_vector_induction {p : RealVector n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y →
    p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • toRealVector a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := exists_basis_real_rational (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem exists_real_extension_rationalPart (φ : RatVector n →ₗ[ℚ] RatVector n') :
    ∃ φ' : RealVector n →ₗ[ℝ] RealVector n', (∀ a, φ' (toRealVector a) = toRealVector (φ a)) ∧
    ∀ l x, rationalComponent l (φ' x) = φ (rationalComponent l x) := by
  obtain ⟨b, b', e, -⟩ := exists_basis_real_rational (n := n)
  have k : ∀ a, b.constr ℝ (fun i => toRealVector (φ (b' i))) (toRealVector a) = toRealVector
    (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => toRealVector (φ (b' i))).restrictScalars ℚ).comp rationalInclusion)
    (f₂ := rationalInclusion.comp φ) fun i => by
      change b.constr ℝ _ (toRealVector (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => real_vector_induction (by simp) (fun x y p q => by
    simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, rationalPart_smul_real, rationalPart_smul_real, map_smul]

end

structure IsComplexStructure (Ω : Matrix n n ℂ) (P : RealVector n ≃ₗ[ℝ] (n →
    ℂ)) (J : RealVector n →ₗ[ℝ] RealVector n)
    (j : (ℝ →ₗ[ℚ] ℚ) → RatVector n →ₗ[ℚ] RatVector n) : Prop where
  p : ∀ a, P a = periodPoint Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = rationalComponent l (J (toRealVector a))
  adj : ∀ a b, realSymplectic (J a) b = realSymplectic (J b) a
  pos : ∀ a ≠ 0, 0 < realSymplectic (J a) a

theorem exists_rational_components (h : IsPeriodMatrix Ω) :
    ∃ P J j, IsComplexStructure Ω P J j := by
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  obtain ⟨J, j1, j2, j3⟩ := exists_complexStructure_of_isPeriodMatrix h
  rw [← hP] at j1
  let J' : RealVector n →ₗ[ℝ] RealVector n :=
    ⟨⟨J, fun a b => P.injective (by simp only [j1, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [j1, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l =>
    rationalComponent l ∘ₗ J'.restrictScalars ℚ ∘ₗ rationalInclusion, congrFun hP, j1,
    fun _ _ => rfl, fun a b => (j2 a b).2, j3⟩

variable {P : RealVector n ≃ₗ[ℝ] (n → ℂ)} {J : RealVector n →ₗ[ℝ] RealVector n} {j : (ℝ →ₗ[ℚ] ℚ) →
    RatVector n →ₗ[ℚ] RatVector n}
  {P' : RealVector n' ≃ₗ[ℝ] (n' → ℂ)} {J' : RealVector n' →ₗ[ℝ] RealVector n'} {j' : (ℝ →ₗ[ℚ] ℚ) →
    RatVector n' →ₗ[ℚ] RatVector n'}

theorem IsComplexStructure.complexLinear_iff (h : IsComplexStructure Ω P J j)
    (h' : IsComplexStructure Ω' P' J' j') {φ : RatVector n →ₗ[ℚ] RatVector n'} :
    IsComplexLinear Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := exists_real_extension_rationalPart φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := real_vector_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := real_vector_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (eq_of_rationalPart_eq fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end Abc.ThetaFunction

end

end
