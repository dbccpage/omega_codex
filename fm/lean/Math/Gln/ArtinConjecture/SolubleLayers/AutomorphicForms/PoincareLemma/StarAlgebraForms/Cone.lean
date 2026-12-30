import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PoincareLemma.StarAlgebraForms.StarShaped
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PoincareLemma.StarAlgebraForms.Complexification
noncomputable section
namespace ArtinSoluble.X.PoincareLemmaSymmetricSpace
open Set Function Filter Topology NormedSpace
open scoped ContDiff
set_option linter.unusedSectionVars false
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℝ A] {n : ℕ}

def expUnit₂ (Y : A) : Aˣ := (isUnit_exp_of_mem_ball (𝕂 := ℝ) (x := Y) (by simp [expSeries_radius_eq_top])).unit

@[simp] theorem coe_expUnit₂ (Y : A) : (expUnit₂ Y).1 = exp Y := rfl

theorem smooth_exp (g : A) : ContDiff ℝ ∞ fun Y : A => g * exp Y := contDiff_const.mul (contDiff_iff_contDiffAt.2 fun Y => (exp_analytic Y).contDiffAt)

theorem der_exp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : A → W} {g : A} (h : DifferentiableAt ℝ f g) :
    HasFDerivAt (fun Y : A => f (g * exp Y)) (fderiv ℝ f g ∘L .mul ℝ A g) 0 :=
  HasFDerivAt.comp (g := f) (f := fun Y : A => g * exp Y) 0 (by simpa using h.hasFDerivAt) ((hasFDerivAt_exp_zero (𝕂 := ℝ)).const_mul g)

structure Basic (w : Aˣ → A [⋀^Fin n]→L[ℝ] ℂ) : Prop where
  sm : ∀ g X, ContDiff ℝ ∞ fun Y => w (g * expUnit₂ Y) X
  hor : ∀ g X i, star (X i) = -X i → w g X = 0
  eqv : ∀ g k : Aˣ, k.1 * star k.1 = 1 → ∀ X, w (g * k) X = w g fun i => k.1 * X i * star k.1

def ce (w : Aˣ → A [⋀^Fin n]→L[ℝ] ℂ) (g : Aˣ) (X : Fin (n + 1) → A) : ℂ :=
  ∑ i : Fin (n + 1), (-1) ^ i.1 * fderiv ℝ (fun Y => w (g * expUnit₂ Y) (i.removeNth X)) 0 (X i) - pair n (w g) X

theorem chevalleyEilenberg_eq_extDeriv {α : A → A [⋀^Fin n]→L[ℝ] ℂ} {g : Aˣ} (h : DifferentiableAt ℝ α g) (X) :
    ce (fun g => (α g.1).compContinuousLinearMap (.mul ℝ A g.1)) g X = extDeriv α g (g.1 * X ·) := by
  have V (i) : HasFDerivAt (· * X i) ((ContinuousLinearMap.mul ℝ A).flip (X i)) g.1 := ((ContinuousLinearMap.mul ℝ A).flip (X i)).hasFDerivAt
  have d (i : Fin (n + 1)) : fderiv ℝ (fun Y => (α (g * expUnit₂ Y).1).compContinuousLinearMap (.mul ℝ A (g * expUnit₂ Y).1) (i.removeNth X)) 0 (X i) =
      fderiv ℝ (fun x => α x (i.removeNth (x * X ·))) g (g * X i) :=
    DFunLike.congr_fun (der_exp (h.continuousAlternatingMap_apply fun j => (V (i.succAbove j)).differentiableAt)).fderiv (X i)
  simp only [ce, d]
  cases n with
  | zero => rw [extDeriv_apply_vectorField_of_pairwise_commute h (fun i => (V i).differentiableAt) fun i j n => (n (by omega)).elim]; simp [pair]
  | succ n =>
    rw [extDeriv_apply_vectorField h fun i => (V i).differentiableAt]
    unfold Matrix.vecCons
    simp [pair, VectorField.lieBracket, (V _).fderiv, Fin.comp_cons, mul_assoc, mul_sub]; rfl

variable (A) in
def Herm : Submodule ℝ A := selfAdjoint.submodule ℝ A

@[simp] theorem star_herm (v : Herm A) : star v.1 = v.1 := v.2

def herm : A →L[ℝ] Herm A := LinearMap.toContinuousLinearMap (F' := Herm A) (selfAdjointPart ℝ)

theorem coe_herm (a : A) : (herm a).1 = (2 : ℝ)⁻¹ • (a + star a) := by rw [← invOf_eq_inv]; rfl

theorem herm_eq {a : A} (h : star a = a) : (herm a).1 = a := by rw [coe_herm, h]; module

def pt (a : A) : Herm A := herm (a * star a - 1)

theorem coe_pt (a : A) : (pt a).1 = a * star a - 1 := herm_eq (by simp)

def starRealCLM : A →L[ℝ] A := LinearMap.toContinuousLinearMap ⟨⟨star, star_add⟩, by simp⟩

theorem smooth_pt : ContDiff ℝ ∞ (pt (A := A)) := (herm (A := A)).contDiff.comp ((contDiff_id.mul (starRealCLM (A := A)).contDiff).sub (contDiff_const (c := 1)))

def tan (g : A) : A →L[ℝ] Herm A := fderiv ℝ pt g ∘L .mul ℝ A g

theorem coe_tan (g X : A) : (tan g X).1 = g * (X + star X) * star g := by
  have : HasFDerivAt pt _ g := (herm (A := A)).hasFDerivAt.comp g (((hasFDerivAt_id g).mul' (starRealCLM (A := A)).hasFDerivAt).sub_const 1)
  rw [tan, this.fderiv]
  change (herm (g * star (g * X) + g * X * star g)).1 = _
  rw [herm_eq] <;> simp [mul_assoc, mul_add, add_mul, add_comm]

def sec (g : Aˣ) : Herm A →L[ℝ] A := (2 : ℝ)⁻¹ • (ContinuousLinearMap.mulLeftRight ℝ A g⁻¹.1 (star g⁻¹.1) ∘L (Herm A).subtypeL)

theorem sec_apply (g : Aˣ) (v) : sec g v = (2 : ℝ)⁻¹ • (g⁻¹.1 * v.1 * star g⁻¹.1) := rfl

theorem sec_tan (g : Aˣ) (X) : sec g (tan g.1 X) = herm X := by
  rw [sec_apply, coe_tan, coe_herm]; simp only [mul_assoc, ← star_mul]; simp

theorem tan_sec (g : Aˣ) (v) : tan g.1 (sec g v) = v := Subtype.ext (by
  rw [coe_tan, show sec g v + star (sec g v) = g⁻¹.1 * v.1 * star g⁻¹.1 by simp [sec_apply, mul_assoc]; module]
  simp only [mul_assoc, ← star_mul]; simp)

def lift (α : Herm A → Herm A [⋀^Fin n]→L[ℝ] ℂ) (g : Aˣ) : A [⋀^Fin n]→L[ℝ] ℂ := (α (pt g.1)).compContinuousLinearMap (tan g.1)

section
variable {α : Herm A → Herm A [⋀^Fin n]→L[ℝ] ℂ} (h : ∀ g : Aˣ, ContDiffAt ℝ ∞ α (pt g.1))
include h

theorem chevalleyEilenberg_lift (g X) : ce (lift α) g X = lift (extDeriv α) g X := by
  have d := (h g).differentiableAt (by simp)
  have s := contDiff_infty_iff_fderiv.1 (smooth_pt (A := A))
  exact (chevalleyEilenberg_eq_extDeriv ((d.comp g.1 (s.1 _)).continuousAlternatingMapCompContinuousLinearMap (s.2.differentiable (by simp) _)) X).trans
    (DFunLike.congr_fun (extDeriv_pullback d smooth_pt.contDiffAt (by simp)) _)

theorem basic_lift : Basic (lift α) where
  sm g X := by
    have : ContDiff ℝ ∞ fun Y => α (pt (g.1 * exp Y)) := contDiff_iff_contDiffAt.2 fun Y => (h (g * expUnit₂ Y)).comp Y (smooth_pt.comp (smooth_exp g.1)).contDiffAt
    exact smooth_apply (α := fun Y => α (pt (g.1 * exp Y))) (fun v => (ContinuousAlternatingMap.apply ℝ _ ℂ v).contDiff.comp this) fun i =>
      ((contDiff_infty_iff_fderiv.1 smooth_pt).2.comp (smooth_exp g.1)).clm_apply ((smooth_exp g.1).mul (contDiff_const (c := X i)))
  hor g X i e := (α _).map_coord_zero i (Subtype.ext ((coe_tan ..).trans (by simp [e])))
  eqv g k e X := by
    rw [lift, show pt (g * k).1 = pt g.1 by rw [pt, pt, Units.val_mul, star_mul, mul_assoc, ← mul_assoc k.1, e, one_mul]]
    exact congrArg (α _) (funext fun i => Subtype.ext (by simp [coe_tan, mul_assoc, mul_add, add_mul]))

end

theorem exists_section (g : Aˣ) : ∃ s : Herm A → A, ContDiffAt ℝ ∞ s (pt g.1) ∧ ∀ᶠ y in 𝓝 (pt g.1), pt (g * expUnit₂ (s y)).1 = y := by
  have c : ContDiffAt ℝ ∞ (fun v => pt (g.1 * exp (sec g v))) 0 := (smooth_pt.comp ((smooth_exp g.1).comp (sec g).contDiff)).contDiffAt
  have d := der_exp (smooth_pt.differentiable (by simp) g.1)
  rw [← (sec g).map_zero] at d
  have d : HasFDerivAt (fun v => pt (g.1 * exp (sec g v))) (ContinuousLinearEquiv.refl ℝ (Herm A)).toContinuousLinearMap 0 :=
    (d.comp 0 (sec g).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext (tan_sec g))
  rw [show pt g.1 = pt (g.1 * exp (sec g 0)) by simp]
  exact ⟨_, (c.to_localInverse d (by simp)).continuousLinearMap_comp (sec g), (c.hasStrictFDerivAt' d (by simp)).eventually_right_inverse⟩

theorem Basic.exists_lift {w : Aˣ → A [⋀^Fin n]→L[ℝ] ℂ} (h : Basic w) : ∃ α, (∀ g : Aˣ, ContDiffAt ℝ ∞ α (pt g.1)) ∧ lift α = w := by
  obtain ⟨α, e⟩ := (factorsThrough_iff (f := fun g : Aˣ => pt g.1) fun g => (w g).compContinuousLinearMap (sec g)).1 fun k g e => by
    obtain ⟨k, rfl⟩ := mul_left_surjective g k
    have u : k.1 * star k.1 = 1 := g.isUnit.star.mul_right_cancel (by simpa [coe_pt, mul_assoc] using congrArg Subtype.val e)
    refine ContinuousAlternatingMap.ext fun v => (h.eqv g k u _).trans (congrArg (w g) (funext fun i => ?_))
    change k.1 * sec (g * k) (v i) * _ = sec g (v i)
    simp only [sec_apply, mul_smul_comm, smul_mul_assoc, mul_assoc, ← star_mul]; simp [mul_assoc]
  replace e (g : Aˣ) : α (pt g.1) = (w g).compContinuousLinearMap (sec g) := (congrFun e g).symm
  refine ⟨α, fun g => ?_, funext fun g => ContinuousAlternatingMap.ext fun X => ?_⟩
  · obtain ⟨s, s1, s2⟩ := exists_section g
    have i : ContDiff ℝ ∞ fun Y => (g * expUnit₂ Y)⁻¹.1 := by
      simp only [← Ring.inverse_unit]
      exact contDiff_iff_contDiffAt.2 fun Y => ((contDiffAt_ringInverse ℝ (g * expUnit₂ Y)).comp (f := fun Y => g.1 * exp Y) Y (smooth_exp g.1).contDiffAt :)
    have : ContDiff ℝ ∞ fun Y => α (pt (g * expUnit₂ Y).1) := smooth_of_apply fun v => by
      simp only [e]
      exact smooth_apply (h.sm g) fun j => ((i.mul (contDiff_const (c := (v j).1))).mul ((starRealCLM (A := A)).contDiff.comp i)).const_smul (2 : ℝ)⁻¹
    exact (this.comp_contDiffAt _ s1).congr_of_eventuallyEq (s2.mono fun y e => congrArg α e.symm)
  · have := (w g).map_add_univ (X - fun i => (herm (X i)).1) fun i => (herm (X i)).1
    rw [sub_add_cancel, Fintype.sum_eq_single ∅ fun s ne => ?_] at this
    · simp [lift, e, this, comp_def, sec_tan]
    obtain ⟨i, m⟩ := Finset.nonempty_of_ne_empty ne
    exact h.hor g _ i (by simp [m, coe_herm]; module)

theorem Basic.exact (cone : ∀ g : Aˣ, ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : Aˣ, k.1 * star k.1 = t • (g.1 * star g.1) + (1 - t) • 1)
    {w : Aˣ → A [⋀^Fin (n + 1)]→L[ℝ] ℂ} (h : Basic w) (cl : ∀ g X, ce w g X = 0) : ∃ b, Basic b ∧ ∀ g X, ce b g X = w g X := by
  obtain ⟨α, sm, rfl⟩ := h.exists_lift
  obtain ⟨β, hβ⟩ := flat (U := range fun g : Aˣ => pt g.1) (α := α)
    (isOpen_iff_mem_nhds.2 (forall_mem_range.2 fun g => (exists_section g).elim fun s e => e.2.mono fun y e => ⟨_, e⟩))
    (forall_mem_range.2 fun g t m => (cone g t m).imp fun k e => Subtype.ext (by simp only [Submodule.coe_smul, coe_pt, e]; module)) (forall_mem_range.2 sm)
    (forall_mem_range.2 fun g => ContinuousAlternatingMap.ext fun v => by simpa [chevalleyEilenberg_lift sm, lift, comp_def, tan_sec] using cl g (sec g ∘ v))
  rw [forall_mem_range, forall_and] at hβ
  exact ⟨_, basic_lift hβ.1, fun g X => by rw [chevalleyEilenberg_lift hβ.1, lift, hβ.2, lift]⟩

end ArtinSoluble.X.PoincareLemmaSymmetricSpace
