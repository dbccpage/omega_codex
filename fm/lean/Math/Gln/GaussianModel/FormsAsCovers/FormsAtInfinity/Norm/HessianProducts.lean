import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Symbols
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.WirtingerDerivatives

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Finset Complex
open Newton hiding mul
open scoped ContDiff ComplexConjugate

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {h k : Point n → ℂ} {w : Point n → ExteriorFockSpace (Idx n)}

def vec : Bool → Idx n → Point n → Point n
  | false, .inl a, _ | true, .inr a, _ => dir a
  | false, .inr a, x => slide x a
  | true, .inl a, x => -slide x a

def der (s : Bool) (a : Idx n) (F : Point n → E) (x : Point n) : E := wirtingerDeriv a.isRight F x (vec s a x)

def Dif (s : Bool) (w : Point n → ExteriorFockSpace (Idx n)) (x : Point n) : ExteriorFockSpace (Idx n) := ∑ a, wedge a (der s a w x)

theorem D₁_eq : D₁ (n := n) = Dif false := by
  ext w x : 2; simp [D₁, Dif, der, vec, wirtinger_false_eq_dHol, wirtinger_true_eq_dAnti, sum_add_distrib]

theorem D₂_eq : D₂ (n := n) = Dif true := by
  ext w x : 2
  simp only [Dif, der, Fintype.sum_sum_type (α₁ := Period n), vec, wirtinger_neg_right]
  simp [D₂, wirtinger_false_eq_dHol, wirtinger_true_eq_dAnti]; abel

theorem contDiff_vec (s) (a : Idx n) : ContDiff ℝ ∞ (vec s a) := by
  show ContDiff ℝ ∞ fun x => vec s a x
  rcases s <;> rcases a with (a | a) | (a | a) <;> simp only [vec, slide] <;> fun_prop

theorem diff {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F}
    (s : ContDiff ℝ ∞ f) {x} : DifferentiableAt ℝ f x := s.differentiable (by simp) x

theorem contDiff_der {F : Point n → E} (f : ContDiff ℝ ∞ F) (s a) : ContDiff ℝ ∞ (der s a F) := by
  have d := (contDiff_infty_iff_fderiv.1 f).2
  exact ((d.clm_apply (contDiff_vec s a)).sub ((d.clm_apply ((contDiff_vec s a).const_smul I)).const_smul _)).const_smul _

theorem der_add (f : ContDiff ℝ ∞ h) (g : ContDiff ℝ ∞ k) (s a) :
    der s a (fun x => h x + k x) = fun x => der s a h x + der s a k x := funext fun _ => wirtingerDeriv_add (diff f) (diff g) ..

theorem der_const_mul (f : ContDiff ℝ ∞ h) (c s a) : der s a (fun x => c * h x) = fun x => c * der s a h x :=
  funext fun _ => wirtinger_const_smul (diff f) c ..

theorem der_mul (f : ContDiff ℝ ∞ h) (g : ContDiff ℝ ∞ k) (s a) :
    der s a (fun x => h x * k x) = fun x => h x * der s a k x + der s a h x * k x := funext fun _ => wirtingerDeriv_mul (diff f) (diff g) ..

@[simp] theorem der_const (c : E) (s) (a : Idx n) : der s a (fun _ => c) = fun _ => 0 := funext fun _ => wirtingerDeriv_const ..

def curl (s t : Bool) (h : Point n → ℂ) (x : Point n) (a b : Idx n) : ℂ := der s a (der t b h) x - der s b (der t a h) x

abbrev hessianMatrix (h : Point n → ℂ) := curl false true h

theorem curl_eq (f : ContDiff ℝ ∞ h) (s t x a b) : curl s t h x a b =
    wirtingerSecondDeriv a.isRight b.isRight h x (vec s a x) (vec t b x) - wirtingerSecondDeriv a.isRight b.isRight h x (vec t a x) (vec s b x) := by
  have l (e) (b : Idx n) (v) : wirtingerDeriv e (vec t b) x v = if e then 0 else vec t b v - vec t b 0 :=
    wirtinger_of_affine_on_line (diff (contDiff_vec t b)) (fun c => by
      rcases t <;> rcases b with (b | b) | (b | b) <;> ext <;> simp [vec, slide] <;> ring) e
  have m : wirtingerDeriv (a.isRight != b.isRight) (vec t b) x (vec s a x) = wirtingerDeriv (b.isRight != a.isRight) (vec t a) x (vec s b x) := by
    rw [l, l]
    rcases a with a | a <;> rcases b with b | b <;> try rfl
    all_goals rcases s <;> rcases t <;> rcases a with a | a <;> rcases b with b | b <;> ext <;> simp [vec, slide, dir]
  unfold curl der
  rw [wirtinger_wirtinger f.contDiffAt (diff (contDiff_vec ..)), wirtinger_wirtinger f.contDiffAt (diff (contDiff_vec ..)), m,
    wirtingerSecondDeriv_symm f.contDiffAt b.isRight]
  by_cases e : b.isRight = a.isRight
  · rw [e]; ring
  · simp [l, e]

theorem curl_self (f : ContDiff ℝ ∞ h) (s x a b) : curl s s h x a b = 0 := by rw [curl_eq f, sub_self]

theorem curl_swap (f : ContDiff ℝ ∞ h) (x a b) : curl true false h x a b = -hessianMatrix h x a b := by simp only [curl_eq f, neg_sub]

theorem hessianMatrix_mul (f : ContDiff ℝ ∞ h) (g : ContDiff ℝ ∞ k) (x) : hessianMatrix (fun x => h x * k x) x = h x • hessianMatrix k x + k x • hessianMatrix h x +
    cross (der false · h x) (der true · k x) + cross (der false · k x) (der true · h x) := by
  ext a b
  simp only [hessianMatrix, curl, der_mul f g, der_add (f.mul (contDiff_der g _ _)) ((contDiff_der f _ _).mul g), der_mul f (contDiff_der g _ _),
    der_mul (contDiff_der f _ _) g, cross, Pi.add_apply, Pi.smul_apply, LinearMap.mk₂_apply, smul_eq_mul]
  ring

def sign (s : Bool) : ℂ := if s then -1 else 1

theorem conj_der (s) (a : Idx n) (h : Point n → ℂ) (x) :
    conj (der s a h x) = sign s * sign a.isRight * der (!s) a.swap (fun x => conj (h x)) x := by
  have := fun e v => wirtinger_tw (x := x) h e true v
  simp only [tw_true] at this
  rcases s <;> rcases a with a | a <;> simp [der, vec, sign, this, wirtinger_neg_right]

theorem conj_hessianMatrix (f : ContDiff ℝ ∞ h) (r : ∀ x, conj (h x) = h x) (x a b) :
    conj (hessianMatrix h x a b) = sign a.isRight * sign b.isRight * hessianMatrix h x a.swap b.swap := by
  rw [← neg_neg (hessianMatrix h x a.swap _), ← curl_swap f]
  simp only [hessianMatrix, curl, map_sub, conj_der, r, der_const_mul (contDiff_der f _ _), Bool.not_false, Bool.not_true,
    show sign true = -1 from rfl, show sign false = 1 from rfl]
  ring

theorem Dif_smul (f : ContDiff ℝ ∞ h) (g : ContDiff ℝ ∞ w) (s x) :
    Dif s (fun x => h x • w x) x = h x • Dif s w x + by₁ (der s · h x) (w x) := by
  simp only [Dif, der, wirtingerDeriv_smul (diff f) (diff g), map_add, map_smul, sum_add_distrib, smul_sum, by₁_apply]

theorem Dif_sum {ι} {t : Finset ι} {w : ι → Point n → ExteriorFockSpace (Idx n)} (g : ∀ i ∈ t, ContDiff ℝ ∞ (w i)) (s x) :
    Dif s (fun x => ∑ i ∈ t, w i x) x = ∑ i ∈ t, Dif s (w i) x := by
  simp only [Dif, der, wirtingerDeriv_sum fun i m => diff (g i m), map_sum]; exact sum_comm

theorem Dif_congr {v : Point n → ExteriorFockSpace (Idx n)} {x} (e : v =ᶠ[nhds x] w) (s) : Dif s v =ᶠ[nhds x] Dif s w :=
  e.eventuallyEq_nhds.mono fun _ e => by simp only [Dif, der, wirtingerDeriv_congr e]

structure IsSmoothClosedForm (w : Point n → ExteriorFockSpace (Idx n)) : Prop where
  smooth : ContDiff ℝ ∞ w
  closed (s x) : Dif s w x = 0

theorem IsSmoothClosedForm.wedge (g : IsSmoothClosedForm w) (a) : IsSmoothClosedForm fun x => wedge a (w x) :=
  ⟨((Infinity.wedge a).restrictScalars ℝ).contDiff.comp g.1, fun s x => by
    simp only [Dif, der, wirtinger_clm_comp _ (diff g.1), ExteriorFockSpace.wedge_wedge _ a, sum_neg_distrib, ← map_sum]
    exact neg_eq_zero.2 ((congrArg _ (g.2 s x)).trans (map_zero _))⟩

theorem IsSmoothClosedForm.Dif_smul (g : IsSmoothClosedForm w) (f : ContDiff ℝ ∞ h) (s) : Dif s (fun x => h x • w x) = fun x => by₁ (der s · h x) (w x) := by
  ext1 x; rw [Norm.Dif_smul f g.1, g.2, smul_zero, zero_add]

theorem IsSmoothClosedForm.contDiff_by₁ (g : IsSmoothClosedForm w) {u : Idx n → Point n → ℂ} (f : ∀ a, ContDiff ℝ ∞ (u a)) :
    ContDiff ℝ ∞ fun x => by₁ (u · x) (w x) := by
  simp only [by₁_apply]; exact .sum fun a _ => (f a).smul (g.wedge a).1

theorem IsSmoothClosedForm.Dif_by₁ (g : IsSmoothClosedForm w) {u : Idx n → Point n → ℂ} (f : ∀ a, ContDiff ℝ ∞ (u a)) (s x) :
    Dif s (fun x => by₁ (u · x) (w x)) x = by₂ (fun a b => der s a (u b) x - der s b (u a) x) (w x) := by
  simp only [by₁_apply]
  rw [Dif_sum (w := fun a x => u a x • Infinity.wedge a (w x)) fun a _ => (f a).smul (g.wedge a).1, ← sum_wedge_wedge, sum_comm]
  simp only [(g.wedge _).Dif_smul (f _), by₁_apply]

theorem IsSmoothClosedForm.Dif_Dif (g : IsSmoothClosedForm w) {u : Idx n → Point n → ℂ} (f : ∀ a, ContDiff ℝ ∞ (u a)) (s x) :
    Dif s (fun x => by₂ (fun a b => der s a (u b) x - der s b (u a) x) (w x)) x = 0 := by
  have e (x) : by₂ (fun a b => der s a (u b) x - der s b (u a) x) (w x) = ∑ b, by₁ (der s · (u b) x) (Infinity.wedge b (w x)) := by
    rw [← sum_wedge_wedge, sum_comm]; simp only [by₁_apply]
  simp only [e]
  rw [Dif_sum fun b _ => (g.wedge b).contDiff_by₁ fun a => contDiff_der (f b) s a]
  refine sum_eq_zero fun b _ => ((g.wedge b).Dif_by₁ (fun a => contDiff_der (f b) s a) s x).trans ?_
  show by₂ (curl s s (u b) x) _ = 0
  simp [by₂, curl_self (f b)]

theorem IsSmoothClosedForm.hess (g : IsSmoothClosedForm w) (f : ContDiff ℝ ∞ h) : IsSmoothClosedForm fun x => by₂ (hessianMatrix h x) (w x) := by
  have d (s a t b) := contDiff_der (contDiff_der f t b) s a
  refine ⟨.sum fun a _ => .sum fun b _ => (contDiff_const.mul ((d ..).sub (d ..))).smul ((g.wedge b).wedge a).1, fun s x => ?_⟩
  rcases s
  · exact g.Dif_Dif (contDiff_der f true) false x
  · convert g.Dif_Dif (u := fun a x => -1 * der false a h x) (fun a => contDiff_const.mul (contDiff_der f false a)) true x using 4 with y
    ext a b
    rw [← neg_neg (hessianMatrix h y a b), ← curl_swap f]
    simp only [curl, der_const_mul (contDiff_der f _ _)]; ring

theorem closed_const₂ (c : ExteriorFockSpace (Idx n)) : IsSmoothClosedForm fun _ : Point n => c := ⟨contDiff_const, by simp [Dif]⟩

theorem IsSmoothClosedForm.D₁_D₂ (g : IsSmoothClosedForm w) (f : ContDiff ℝ ∞ h) (x) : D₁ (D₂ fun x => h x • w x) x = by₂ (hessianMatrix h x) (w x) := by
  rw [D₁_eq, D₂_eq, g.Dif_smul f]; exact g.Dif_by₁ (contDiff_der f true) false x

theorem hessian_eq (f : ContDiff ℝ ∞ h) (x) : hessian h x = by₂ (hessianMatrix h x) exteriorUnit := (closed_const₂ _).D₁_D₂ f x

end FormsAsCovers.Infinity.Norm
