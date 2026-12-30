import Gln.Functoriality.Statements.CentreFiniteness.Defs
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
open AutomorphicRepresentation
namespace R

theorem eval_line {ι : Type} (p : MvPolynomial ι ℂ) (x y : ι → ℂ) (z : ℂ) :
    Polynomial.eval z (aeval (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) p)
      = eval (x + z • y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [hp]
    exact Or.inl (mul_comm _ _)

theorem eval_complex_line_eq_zero_of_real_line {ι : Type} (p : MvPolynomial ι ℂ) (x y : ι → ℂ)
    (h : ∀ t : ℝ, eval (x + (t : ℂ) • y) p = 0) (z : ℂ) : eval (x + z • y) p = 0 := by
  have hP : (aeval (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) p : Polynomial ℂ) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨t, rfl⟩
    show Polynomial.eval _ _ = 0
    rw [eval_line]
    exact h t
  rw [← eval_line, hP]
  simp

theorem eval_aeval' {ι κ : Type} (f : ι → MvPolynomial κ ℂ) (y : κ → ℂ) (p : MvPolynomial ι ℂ) :
    eval y (aeval f p) = eval (fun i => eval y (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

theorem hom_eval {ι : Type} [Fintype ι] {p : MvPolynomial ι ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (w : ι → ℂ) : eval (fun i => c * w i) p = c ^ d * eval w p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : ∑ i, m i = d := by
    have := hp (mem_support_iff.1 hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

end R

theorem rF : RealFormZariskiDense := by
  intro ι _ S hS p hp
  have step : ∀ x ∈ S, ∀ y ∈ S, ∀ z : ℂ, eval (x + z • y) p = 0 := by
    intro x hx y hy z
    refine R.eval_complex_line_eq_zero_of_real_line p x y (fun t => hp _ ?_) z
    have e : ((t : ℂ) • y) = t • y := by
      ext i
      simp
    rw [e]
    exact S.add_mem hx (S.smul_mem t hy)
  have all : ∀ w : ι → ℂ, ∃ x ∈ S, ∃ y ∈ S, w = x + Complex.I • y := by
    intro w
    have hw : w ∈ Submodule.span ℂ (S : Set (ι → ℂ)) := by
      rw [hS]
      trivial
    induction hw using Submodule.span_induction with
    | mem u h => exact ⟨u, h, 0, S.zero_mem, by simp⟩
    | zero => exact ⟨0, S.zero_mem, 0, S.zero_mem, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hu
      obtain ⟨x', hx', y', hy', rfl⟩ := hv
      refine ⟨x + x', S.add_mem hx hx', y + y', S.add_mem hy hy', ?_⟩
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    | smul c u _ hu =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hu
      refine ⟨c.re • x - c.im • y, S.sub_mem (S.smul_mem _ hx) (S.smul_mem _ hy),
        c.im • x + c.re • y, S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy), ?_⟩
      ext i
      have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (x i + Complex.I * y i) * hc + (c.im : ℂ) * y i * Complex.I_sq
  apply MvPolynomial.funext
  intro w
  obtain ⟨x, hx, y, hy, rfl⟩ := all w
  rw [map_zero]
  exact step x hx y hy _

namespace R
section z2
variable {T : Type} [Fintype T] {n : ℕ}

def K (τ : T) : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixTupleIndex T n) ℂ) := Matrix.of fun a b => X (τ, a, b)
def Y (y : MatrixTupleIndex T n → ℂ) (τ : T) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => y (τ, a, b)
def GenericDetProduct (T : Type) [Fintype T] (n : ℕ) : MvPolynomial (MatrixTupleIndex T n) ℂ := ∏ τ : T, (K τ).det
def GenericConjugateMatrix (ξ : T → Matrix (Fin n) (Fin n) ℂ) (τ : T) : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixTupleIndex T n) ℂ) :=
  K τ * (ξ τ).map C * adjugate (K τ)
def ScaledGenericConjugate (ξ : T → Matrix (Fin n) (Fin n) ℂ) (i : MatrixTupleIndex T n) : MvPolynomial (MatrixTupleIndex T n) ℂ :=
  (∏ τ' ∈ Finset.univ.erase i.1, (K τ').det) * GenericConjugateMatrix ξ i.1 i.2.1 i.2.2
def InvariancePolynomial (p : MvPolynomial (MatrixTupleIndex T n) ℂ) (ξ : T → Matrix (Fin n) (Fin n) ℂ) (d : ℕ) : MvPolynomial (MatrixTupleIndex T n) ℂ :=
  GenericDetProduct T n * (aeval (ScaledGenericConjugate ξ) p - GenericDetProduct T n ^ d * C (evalMatrixTuple p ξ))

theorem map_K (y : MatrixTupleIndex T n → ℂ) (τ : T) : (eval y).mapMatrix (K τ) = Y y τ := by
  ext a b
  simp [K, Y]

theorem eval_det (y : MatrixTupleIndex T n → ℂ) (τ : T) : eval y (K τ).det = (Y y τ).det := by
  rw [← map_K]
  exact RingHom.map_det (eval y) _

theorem eval_genericDetProduct (y : MatrixTupleIndex T n → ℂ) : eval y (GenericDetProduct T n) = ∏ τ : T, (Y y τ).det := by
  simp only [GenericDetProduct, map_prod, eval_det]

theorem eval_Lc (ξ : T → Matrix (Fin n) (Fin n) ℂ) (y : MatrixTupleIndex T n → ℂ) (i : MatrixTupleIndex T n) :
    eval y (ScaledGenericConjugate ξ i) = (∏ τ' ∈ Finset.univ.erase i.1, (Y y τ').det) *
      (Y y i.1 * ξ i.1 * adjugate (Y y i.1)) i.2.1 i.2.2 := by
  have hm : (eval y).mapMatrix ((ξ i.1).map C) = ξ i.1 := by
    ext a b
    simp
  have e : eval y (GenericConjugateMatrix ξ i.1 i.2.1 i.2.2) = ((eval y).mapMatrix (GenericConjugateMatrix ξ i.1)) i.2.1 i.2.2 := rfl
  rw [ScaledGenericConjugate, map_mul, map_prod, e, GenericConjugateMatrix, map_mul, map_mul, RingHom.map_adjugate, map_K, hm]
  simp only [eval_det]

theorem adj_gl (g : GL (Fin n) ℂ) : adjugate g.val = g.val.det • g⁻¹.val := by
  have h1 : g⁻¹.val * g.val = 1 := by simp
  calc adjugate g.val = (g⁻¹.val * g.val) * adjugate g.val := by rw [h1, one_mul]
    _ = g⁻¹.val * (g.val * adjugate g.val) := by rw [mul_assoc]
    _ = g.val.det • g⁻¹.val := by rw [mul_adjugate, mul_smul_comm, mul_one]

theorem det_ne (g : GL (Fin n) ℂ) : g.val.det ≠ 0 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  exact h.ne_zero

theorem Q_eval (p : MvPolynomial (MatrixTupleIndex T n) ℂ) (ξ : T → Matrix (Fin n) (Fin n) ℂ) {d : ℕ} (hp : p.IsHomogeneous d)
    (g : T → GL (Fin n) ℂ) :
    eval (fun i : MatrixTupleIndex T n => (g i.1).val i.2.1 i.2.2) (InvariancePolynomial p ξ d) = (∏ τ, (g τ).val.det) ^ (d + 1) *
      (evalMatrixTuple p (fun τ => (g τ).val * ξ τ * (g τ)⁻¹.val) - evalMatrixTuple p ξ) := by
  set y : MatrixTupleIndex T n → ℂ := fun i => (g i.1).val i.2.1 i.2.2 with hy
  have hY : ∀ τ, Y y τ = (g τ).val := fun τ => by
    ext a b
    rfl
  have hD : eval y (GenericDetProduct T n) = ∏ τ, (g τ).val.det := by
    rw [eval_genericDetProduct]
    simp only [hY]
  have hL : (fun i => eval y (ScaledGenericConjugate ξ i)) = fun i : MatrixTupleIndex T n => (∏ τ, (g τ).val.det) *
      ((g i.1).val * ξ i.1 * (g i.1)⁻¹.val) i.2.1 i.2.2 := by
    funext i
    rw [eval_Lc]
    simp only [hY]
    rw [adj_gl, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      Finset.prod_erase_mul _ _ (Finset.mem_univ i.1)]
  have hE : eval y (aeval (ScaledGenericConjugate ξ) p) = (∏ τ, (g τ).val.det) ^ d *
      evalMatrixTuple p (fun τ => (g τ).val * ξ τ * (g τ)⁻¹.val) := by
    rw [eval_aeval', hL, hom_eval hp]
    rfl
  rw [InvariancePolynomial, map_mul, map_sub, map_mul, map_pow, hD, hE, eval_C]
  ring

variable {A : Type} [CommRing A] [Algebra ℝ A]

def RealFormPoints (χ : T → A →ₐ[ℝ] ℂ) : Matrix (Fin n) (Fin n) A →ₗ[ℝ] (MatrixTupleIndex T n → ℂ) where
  toFun x i := χ i.1 (x i.2.1 i.2.2)
  map_add' x y := by
    ext i
    simp
  map_smul' r x := by
    ext i
    simp

def Inj (a b : Fin n) : (T → ℂ) →ₗ[ℂ] (MatrixTupleIndex T n → ℂ) where
  toFun v i := if i.2 = (a, b) then v i.1 else 0
  map_add' u v := by
    ext i
    by_cases h : i.2 = (a, b) <;> simp [h]
  map_smul' c v := by
    ext i
    by_cases h : i.2 = (a, b) <;> simp [h]

theorem sum_Inj (w : MatrixTupleIndex T n → ℂ) : w = ∑ a, ∑ b, Inj a b (fun τ => w (τ, a, b)) := by
  ext ⟨τ, a, b⟩
  simp [Inj, Finset.sum_apply, Prod.mk.injEq, ite_and]

theorem span_range_Ph_of_split {χ : T → A →ₐ[ℝ] ℂ} (h : Split χ) :
    Submodule.span ℂ ((LinearMap.range (RealFormPoints (n := n) χ) : Submodule ℝ (MatrixTupleIndex T n → ℂ)) : Set (MatrixTupleIndex T n → ℂ)) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [sum_Inj w]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  have hv : (fun τ => w (τ, a, b)) ∈ Submodule.span ℂ (Set.range fun (x : A) (τ : T) => χ τ x) := by
    rw [h.1]
    trivial
  have hle : Submodule.map (Inj a b) (Submodule.span ℂ (Set.range fun (x : A) (τ : T) => χ τ x)) ≤
      Submodule.span ℂ ((LinearMap.range (RealFormPoints (n := n) χ) : Submodule ℝ (MatrixTupleIndex T n → ℂ)) : Set (MatrixTupleIndex T n → ℂ)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨Matrix.single a b x, ?_⟩
    ext ⟨τ, c, e⟩
    by_cases hc : (c, e) = (a, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
      simp [RealFormPoints, Inj]
    · have : ¬(a = c ∧ b = e) := fun q => hc (by rw [q.1, q.2])
      simp [RealFormPoints, Inj, hc, this]
  exact hle (Submodule.mem_map_of_mem hv)

end z2
end R

theorem z2 : Z2 := by
  intro hRF T _ n A _ _ χ hs d p hp hinv g ξ
  have hz : R.InvariancePolynomial p ξ d = 0 := by
    refine hRF _ (LinearMap.range (R.RealFormPoints (n := n) χ)) (R.span_range_Ph_of_split hs) _ ?_
    rintro _ ⟨x, rfl⟩
    by_cases hd : ∀ τ, χ τ x.det ≠ 0
    · have hu : IsUnit x.det := hs.2 _ hd
      have h1 := R.Q_eval p ξ hp (fun τ => GeneralLinearGroup.map (χ τ : A →+* ℂ) (Matrix.nonsingInvUnit x hu))
      have e : (fun i : MatrixTupleIndex T n => (GeneralLinearGroup.map (χ i.1 : A →+* ℂ) (Matrix.nonsingInvUnit x hu)).val i.2.1 i.2.2)
          = R.RealFormPoints χ x := rfl
      rw [e, hinv (Matrix.nonsingInvUnit x hu) ξ] at h1
      rw [h1]
      simp
    · obtain ⟨τ, hτ⟩ := not_forall.1 hd
      have hτ := not_not.1 hτ
      have e : (R.Y (R.RealFormPoints (n := n) χ x) τ).det = 0 := by
        have : R.Y (R.RealFormPoints (n := n) χ x) τ = (χ τ : A →+* ℂ).mapMatrix x := by
          ext a b
          rfl
        rw [this, ← RingHom.map_det]
        exact hτ
      rw [R.InvariancePolynomial, map_mul, R.eval_genericDetProduct, Finset.prod_eq_zero (Finset.mem_univ τ) e, zero_mul]
  have h2 := R.Q_eval p ξ hp g
  rw [hz, map_zero] at h2
  have hne : (∏ τ, (g τ).val.det) ^ (d + 1) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun τ _ => R.det_ne (g τ))
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left hne)

end AutomorphicRepComparison.Z
