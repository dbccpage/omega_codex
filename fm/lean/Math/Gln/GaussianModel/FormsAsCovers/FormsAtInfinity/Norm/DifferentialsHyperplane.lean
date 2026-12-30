import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.HessianProducts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Finset Complex
open Newton hiding mul
open scoped ContDiff ComplexConjugate

variable {n : ℕ} {h : Point n → ℂ} {x : Point n}

theorem fderiv_phase_invariant (f : ContDiff ℝ ∞ h) (p : IsUnitScalingInvariant h) (x : Point n) {c d : ℂ} (e : c.re + d.re = 0) :
    fderiv ℝ h x (0, c • x.2.1, d • x.2.2) = 0 := by
  have k (c : ℂ) (v : Fin n → ℂ) : HasDerivAt (fun t : ℝ => exp (t * c) • v) (c • v) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp).smul_const v
  have := (diff f (x := x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0 : ℝ) x.1).prodMk ((k c x.2.1).prodMk (k d x.2.2))) (by simp)
  refine this.unique ((hasDerivAt_const 0 (h x)).congr_of_eventuallyEq (.of_forall fun t => p _ _ ?_ x))
  simp [norm_exp, ← Real.exp_add, ← mul_add, e]

def eul (x : Point n) : Point n := (0, x.2.1, -x.2.2)

theorem wirtinger_euler_eq_zero (f : ContDiff ℝ ∞ h) (p : IsUnitScalingInvariant h) (e x) : wirtingerDeriv e h x (eul x) = 0 := by
  have a := fderiv_phase_invariant f p x (c := 1) (d := -1) (by simp)
  have b := fderiv_phase_invariant f p x (c := I) (d := -I) (by simp)
  simp only [one_smul, neg_smul] at a b
  simp [wirtingerDeriv, eul, a, b]

def du (x : Point n) (t : Period n → ℂ) (i k : Fin n) : ℂ := t (.inl i) * x.2.2 k + x.2.1 i * t (.inr k)

theorem sum_vec (s e) (t : Period n → ℂ) (x) : ∑ a, t a • vec s (idx e a) x =
    if s = e then (0, t ∘ .inl, t ∘ .inr) else (sign s • du x t, 0, 0) := by
  rcases s <;> rcases e <;> ext <;>
    simp [vec, idx, dir, slide, du, sign, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply] <;> ring

theorem sum_tw_mul_der_eq_wirtinger (s e) (t : Period n → ℂ) (h : Point n → ℂ) (x) : ∑ a, tw e (t a) * der s (idx e a) h x =
    wirtingerDeriv e h x (if s = e then (0, t ∘ .inl, t ∘ .inr) else (sign s • du x t, 0, 0)) := by
  rw [← sum_vec, wirtinger_sum_right]
  exact sum_congr rfl fun a _ => by rw [wirtinger_smul_right]; cases e <;> rfl

theorem sum_euler (s e) (h : Point n → ℂ) (x) :
    ∑ a, tw e (euler x a) * der s (idx e a) h x = if s = e then wirtingerDeriv e h x (eul x) else 0 := by
  rw [sum_tw_mul_der_eq_wirtinger, show du x (euler x) = 0 by ext; simp [du, euler], smul_zero]
  split_ifs
  exacts [rfl, wirtinger_zero_right e]

def horizontal (x : Point n) : Submodule ℂ (Idx n → ℂ) :=
  ⨅ e, LinearMap.ker (∑ a, tw e (euler x a) • LinearMap.proj (φ := fun _ => ℂ) (idx e a))

theorem mem_horizontal {v} : v ∈ horizontal x ↔ ∀ e, ∑ a, tw e (euler x a) * v (idx e a) = 0 := by simp [horizontal]

theorem der_mem (f : ContDiff ℝ ∞ h) (p : IsUnitScalingInvariant h) (s) : (der s · h x) ∈ horizontal x :=
  mem_horizontal.2 fun e => by rw [sum_euler, wirtinger_euler_eq_zero f p, ite_self]

theorem hessianMatrix_mem_horizontal (f : ContDiff ℝ ∞ h) (p : IsUnitScalingInvariant h) (a) : hessianMatrix h x a ∈ horizontal x := by
  have c (e v w) : wirtingerSecondDeriv a.isRight e h x v w = wirtingerDeriv e (fun y => wirtingerDeriv a.isRight h y v) x w := by
    rw [wirtinger_wirtinger f.contDiffAt (differentiableAt_const v), wirtingerSecondDeriv_symm f.contDiffAt]; simp
  have k (s) : (fun b : Idx n => wirtingerSecondDeriv a.isRight b.isRight h x (vec (!s) a x) (vec s b x)) ∈ horizontal x := by
    refine mem_horizontal.2 fun e => ?_
    simp only [c]
    refine (sum_euler s e _ x).trans (ite_eq_right_iff.2 ?_)
    rintro rfl
    have d : DifferentiableAt ℝ (eul (n := n)) x := by unfold eul; fun_prop
    have := wirtinger_wirtinger f.contDiffAt d a.isRight s (vec (!s) a x)
    have z : wirtingerDeriv (a.isRight != s) eul x (vec (!s) a x) = 0 := by
      rw [wirtinger_of_affine_on_line (u := eul (vec (!s) a x)) d fun t => by simp [eul, add_comm]]
      rcases s <;> rcases a with (a | a) | (a | a) <;> simp [eul, vec, slide]
    simpa [wirtinger_euler_eq_zero f p, z, c] using this.symm
  convert sub_mem (k true) (k false) using 1
  exact funext (curl_eq f _ _ x a)

def dil (x : Point n) (e : Bool) : (Idx n → ℂ) →ₗ[ℂ] ℂ := ∑ k, tw e (x.2.2 k) • LinearMap.proj (φ := fun _ => ℂ) (idx e (.inr k))

theorem dil_der (f : ContDiff ℝ ∞ h) (p : IsUnitScalingInvariant h) : dil x false (der false · h x) = dil x true (der true · h x) := by
  have k (e) : dil x e (der e · h x) = wirtingerDeriv e h x (0, 0, x.2.2) := by simpa [dil] using sum_tw_mul_der_eq_wirtinger e e (Sum.elim 0 x.2.2) h x
  have b := fderiv_phase_invariant f p x (c := 0) (d := I) (by simp)
  rw [zero_smul] at b
  simp [k, wirtingerDeriv, b]

theorem sum_tw_mul_eq_tw_mul_dil_of_horizontal {i k} (hi : x.2.1 i ≠ 0) (hk : x.2.2 k ≠ 0) {t c} (d : ∀ i k, du x t i k = c * (x.2.1 i * x.2.2 k))
    {v} (m : v ∈ horizontal x) (e) : ∑ a, tw e (t a) * v (idx e a) = tw e c * dil x e v := by
  obtain ⟨r, hr⟩ : ∃ r, t (.inl i) = r * x.2.1 i := ⟨_, (div_mul_cancel₀ _ hi).symm⟩
  unfold du at d
  have a (k) : t (.inr k) = (c - r) * x.2.2 k := mul_left_cancel₀ hi (by linear_combination d i k - x.2.2 k * hr)
  have b (i) : t (.inl i) = r * x.2.1 i := mul_left_cancel₀ hk (by linear_combination d i k - x.2.1 i * a k)
  have := mem_horizontal.1 m e
  simp [euler] at this
  simp [a, b, dil, mul_assoc, ← mul_sum]
  linear_combination tw e r * this

theorem kills_plane {i k} (hi : x.2.1 i ≠ 0) (hk : x.2.2 k ≠ 0) (t : Bool → Bool → Period n → ℂ)
    (z : ∀ h : Point n → ℂ, ContDiff ℝ ∞ h → IsUnitScalingInvariant h → ∑ s, ∑ e, ∑ a, tw e (t s e a) * der s (idx e a) h x = 0)
    (v : Bool → Idx n → ℂ) (m : ∀ s, v s ∈ horizontal x) (p : dil x false (v false) = dil x true (v true)) :
    ∑ s, ∑ e, ∑ a, tw e (t s e a) * v s (idx e a) = 0 := by
  simp only [sum_tw_mul_der_eq_wirtinger] at z
  have g (e i k v) : wirtingerDeriv e (fun y : Point n => y.1 i k) x v = if e then 0 else v.1 i k := wirtinger_of_affine_on_line (by fun_prop) (fun _ => rfl) e
  have u (e i k v) : wirtingerDeriv e (fun y : Point n => y.2.1 i * y.2.2 k) x v = if e then 0 else v.2.1 i * x.2.2 k + x.2.1 i * v.2.2 k := by
    rw [wirtingerDeriv_mul (by fun_prop) (by fun_prop), wirtinger_of_affine_on_line (u := v.2.2 k) (by fun_prop) (fun _ => rfl),
      wirtinger_of_affine_on_line (u := v.2.1 i) (by fun_prop) (fun _ => rfl)]
    split_ifs <;> ring
  have a (e i k) : du x (t (!e) e) i k = 0 * (x.2.1 i * x.2.2 k) := by
    have := z (fun y => tw e (y.1 i k)) (by fun_prop) fun _ _ _ _ => rfl
    simp only [wirtinger_tw, g] at this
    cases e <;> simpa [sign] using this
  have b (i k j l) : x.2.1 i * x.2.2 k * conj (du x (t true true) j l) + du x (t false false) i k * conj (x.2.1 j * x.2.2 l) = 0 := by
    have := z (fun y => y.2.1 i * y.2.2 k * tw true (y.2.1 j * y.2.2 l)) (by fun_prop) fun c d e y => by
      have := mul_conj' (c * d)
      rw [e] at this
      simp [rescale] at this ⊢
      linear_combination y.2.1 i * y.2.2 k * conj (y.2.1 j) * conj (y.2.2 l) * this
    simp only [wirtingerDeriv_mul (h := fun y : Point n => y.2.1 i * y.2.2 k) (k := fun y => tw true (y.2.1 j * y.2.2 l)) (x := x)
      (by fun_prop) (diff (by fun_prop)), wirtinger_tw, u] at this
    simpa [du] using this
  have ne := mul_ne_zero hi hk
  obtain ⟨c, hc⟩ : ∃ c, du x (t false false) i k = c * (x.2.1 i * x.2.2 k) := ⟨_, (div_mul_cancel₀ _ ne).symm⟩
  have b₂ (j l) : conj (du x (t true true) j l) = -c * conj (x.2.1 j * x.2.2 l) :=
    mul_left_cancel₀ ne (by linear_combination b i k j l - conj (x.2.1 j * x.2.2 l) * hc)
  have b₁ (j l) : du x (t false false) j l = c * (x.2.1 j * x.2.2 l) :=
    mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 ne) (by linear_combination b j l i k - x.2.1 j * x.2.2 l * b₂ i k)
  simp only [Fintype.sum_bool, sum_tw_mul_eq_tw_mul_dil_of_horizontal hi hk b₁ (m _), sum_tw_mul_eq_tw_mul_dil_of_horizontal hi hk (t := t true false) (a false) (m _),
    sum_tw_mul_eq_tw_mul_dil_of_horizontal hi hk (t := t false true) (a true) (m _),
    sum_tw_mul_eq_tw_mul_dil_of_horizontal hi hk (t := t true true) (c := -conj c) (fun j l => by simpa using congrArg conj (b₂ j l)) (m _), p]
  simp

variable (n) in
def Fn : Subalgebra ℝ (Point n → ℝ) where
  carrier := {h | ContDiff ℝ ∞ h ∧ IsUnitScalingInvariant h}
  mul_mem' a b := ⟨a.1.mul b.1, fun c d e x => congrArg₂ (· * ·) (a.2 c d e x) (b.2 c d e x)⟩
  add_mem' a b := ⟨a.1.add b.1, fun c d e x => congrArg₂ (· + ·) (a.2 c d e x) (b.2 c d e x)⟩
  algebraMap_mem' _ := ⟨contDiff_const, fun _ _ _ _ => rfl⟩

def cx (f : Fn n) (x : Point n) : ℂ := f.1 x

theorem smooth (f : Fn n) : ContDiff ℝ ∞ (cx f) := ofRealCLM.contDiff.comp f.2.1
theorem phase_invariant (f : Fn n) : IsUnitScalingInvariant (cx f) := fun c d e x => congrArg ofReal (f.2.2 c d e x)
theorem conj_complexify₂ (f : Fn n) (x) : conj (cx f x) = cx f x := conj_ofReal _
theorem complexify_add₃ (f g : Fn n) : cx (f + g) = fun x => cx f x + cx g x := funext fun _ => ofReal_add ..
theorem complexify_mul₃ (f g : Fn n) : cx (f * g) = fun x => cx f x * cx g x := funext fun _ => ofReal_mul ..
theorem complexify_smul (c : ℝ) (f : Fn n) : cx (c • f) = fun x => c * cx f x := funext fun _ => ofReal_mul ..

def derivLinearMap (x : Point n) (s : Bool) : Fn n →ₗ[ℝ] Idx n → ℂ where
  toFun f a := der s a (cx f) x
  map_add' f g := by simp only [complexify_add₃, der_add (smooth f) (smooth g)]; rfl
  map_smul' c f := by ext; simp [complexify_smul, der_const_mul (smooth f)]

def hessianLinearMap (x : Point n) : Fn n →ₗ[ℝ] Idx n → Idx n → ℂ where
  toFun f := hessianMatrix (cx f) x
  map_add' f g := by
    ext
    simp [curl, complexify_add₃, der_add (smooth f) (smooth g), der_add (contDiff_der (smooth f) _ _) (contDiff_der (smooth g) _ _)]; ring
  map_smul' c f := by ext; simp [curl, complexify_smul, der_const_mul (smooth f), der_const_mul (contDiff_der (smooth f) _ _)]; ring

theorem mem_span {i k} (hi : x.2.1 i ≠ 0) (hk : x.2.2 k ≠ 0) {a b} (ha : a ∈ horizontal x) (hb : b ∈ horizontal x)
    (e : dil x false a = dil x true b) : (a, b) ∈ Submodule.span ℂ (.range fun f => (derivLinearMap x false f, derivLinearMap x true f)) := by
  by_contra no
  obtain ⟨ψ, ne, z⟩ := Submodule.exists_le_ker_of_notMem no
  let t (s e : Bool) (a : Period n) := tw e (ψ (if s then (0, Pi.single (idx e a) 1) else (Pi.single (idx e a) 1, 0)))
  have r (v : Bool → Idx n → ℂ) : ψ (v false, v true) = ∑ s, ∑ e, ∑ a, tw e (t s e a) * v s (idx e a) := by
    simp only [t, tw_tw, bne_self_eq_false, tw_false, mul_comm (ψ _), ← smul_eq_mul, ← map_smul, ← map_sum]
    congr 1
    ext ((j | j) | (j | j)) <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, idx, Pi.single_apply]
  refine ne ((r (Bool.rec a b)).trans (kills_plane hi hk t (fun h f p => ?_) _ (Bool.rec ha hb) e))
  let part (L : ℂ →L[ℝ] ℝ) : Fn n := ⟨fun x => L (h x), L.contDiff.comp f, fun c d e x => congrArg L (p c d e x)⟩
  refine (r fun s a => der s a h x).symm.trans (z ?_)
  have : h = fun x => cx (part reCLM) x + I * cx (part imCLM) x := funext fun x => by simp [part, cx, mul_comm I]
  rw [this]
  simp only [der_add (smooth _) (contDiff_const.mul (smooth _)), der_const_mul (smooth _)]
  exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self (part reCLM)))
    (Submodule.smul_mem _ I (Submodule.subset_span (Set.mem_range_self (f := fun f => (derivLinearMap x false f, derivLinearMap x true f)) (part imCLM))))

def symbols {i k} (hi : x.2.1 i ≠ 0) (hk : x.2.2 k ≠ 0) : Symbols (Idx n) (Fn n) :=
  let v (e) : Idx n → ℂ := Pi.single (idx e (.inl i)) (tw e (x.2.1 i))⁻¹ + Pi.single (idx e (.inr k)) (tw e (x.2.2 k))⁻¹
  have d (e e') : dil x e (v e') = if e = e' then 1 else 0 := by split_ifs with h <;> simp [dil, v, Pi.single_apply, h, hk]
  have m (e) : v e ∈ horizontal x := mem_horizontal.2 fun e' => by
    by_cases h : e' = e <;> simp [v, Pi.single_apply, h, hi, hk, euler]
  { d₁ := derivLinearMap x false
    d₂ := derivLinearMap x true
    hess := hessianLinearMap x
    V := horizontal x
    phase := ⟨dil x false, -dil x true, v false, -v true, by simp [d], by simp [d], by simp [d], by simp [d]⟩
    e_mem := m _
    f_mem := neg_mem (m _)
    d₁_mem f := der_mem (smooth f) (phase_invariant f) _
    d₂_mem f := der_mem (smooth f) (phase_invariant f) _
    hess_mem f := hessianMatrix_mem_horizontal (smooth f) (phase_invariant f)
    skew _ _ _ := (neg_sub ..).symm
    plane f := add_neg_eq_zero.2 (dil_der (smooth f) (phase_invariant f))
    onto _ a _ b e := mem_span hi hk a b (add_neg_eq_zero.1 e)
    real f g p q := funext fun a => by
      have p : der false a (cx f) x + I * der false a (cx g) x = 0 := congrFun p a
      have q : der true a.swap (cx f) x + I * der true a.swap (cx g) x = 0 := congrFun q a.swap
      have r : der false a (cx f) x - I * der false a (cx g) x = 0 := (map_eq_zero (starRingEnd ℂ)).1 (by
        simp only [map_sub, map_mul, conj_der, conj_complexify₂, conj_I, Bool.not_false]
        linear_combination sign false * sign a.isRight * q)
      show der false a (cx f) x = 0
      linear_combination (p + r) / 2
    real_hess f g e := funext₂ fun a b => by
      have p (a b) : hessianMatrix (cx f) x a b + I * hessianMatrix (cx g) x a b = 0 := congrFun₂ e a b
      have r : hessianMatrix (cx f) x a b - I * hessianMatrix (cx g) x a b = 0 := (map_eq_zero (starRingEnd ℂ)).1 (by
        simp only [map_sub, map_mul, conj_hessianMatrix (smooth _) (conj_complexify₂ _), conj_I]
        linear_combination sign a.isRight * sign b.isRight * p a.swap b.swap)
      show hessianMatrix (cx f) x a b = 0
      linear_combination (p a b + r) / 2 }

end FormsAsCovers.Infinity.Norm
