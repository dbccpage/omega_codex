import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.FubiniStudyValues
import Gln.GaussianModel.Arakelov.EllipticCurve.Defs
import Mathlib.LinearAlgebra.CrossProduct

noncomputable section
namespace Arakelov.Hodge.Cubic
open ComplexConjugate Filter Topology GaussianVarieties Finset Matrix
open Ext (ι pair)
open scoped ContDiff ComplexOrder

abbrev V := Fin 3 → ℂ

def grad (x : V) : V := ![x 2 * x 2 - 3 * (x 0 * x 0), 2 * (x 1 * x 2), x 1 * x 1 + 2 * (x 0 * x 2)]

def form (x v : V) : ℂ := star (grad x) ⬝ᵥ x ⨯₃ v * (star (grad x) ⬝ᵥ grad x)⁻¹

variable {x v : V}

theorem grad_ne (n : x ≠ 0) : star (grad x) ⬝ᵥ grad x ≠ 0 := by
  contrapose! n; rw [dotProduct_star_self_eq_zero] at n; simp [grad] at n; ext i; fin_cases i <;> simp <;> grind

theorem grad_smul (t : ℂ) : grad (t • x) = (t * t) • grad x := by ext i; fin_cases i <;> simp [grad] <;> ring

@[fun_prop] theorem smooth_grad : ContDiff ℝ ∞ grad := contDiff_pi.2 fun i => by fin_cases i <;> simp [grad] <;> fun_prop

theorem smooth_cross (v : V) : ContDiff ℝ ∞ (· ⨯₃ v : V → V) := ((crossProduct.flip v).toContinuousLinearMap.restrictScalars ℝ).contDiff

theorem smooth_dot {f g : V → V} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => star (f x) ⬝ᵥ g x := by simp only [dotProduct, Pi.star_apply, RCLike.star_def]; fun_prop

theorem smooth_form (n : x ≠ 0) (v) : ContDiffAt ℝ ∞ (form · v) x :=
  (smooth_dot smooth_grad (smooth_cross v)).contDiffAt.mul ((smooth_dot smooth_grad smooth_grad).contDiffAt.inv (grad_ne n))

theorem cross_eq (n : x ≠ 0) (a : grad x ⬝ᵥ x = 0) (b : grad x ⬝ᵥ v = 0) : x ⨯₃ v = form x v • grad x := by
  have : star (grad x) ⨯₃ (grad x ⨯₃ (x ⨯₃ v)) = 0 := by simp [cross_cross_eq_smul_sub_smul' (grad x), dotProduct_comm x, a, b]
  rw [cross_cross_eq_smul_sub_smul', sub_eq_zero] at this
  rw [form, mul_comm, mul_smul, this, dotProduct_comm (grad x), inv_smul_smul₀ (grad_ne n)]

theorem exists_line (n : x ≠ 0) (a : grad x ⬝ᵥ x = 0) : ∃ t, x ⨯₃ t = grad x ∧ ∀ v, grad x ⬝ᵥ v = 0 → ∃ a b : ℂ, v = a • x + b • t := by
  have nz := mt dotProduct_star_self_eq_zero.1 n
  refine ⟨(star x ⬝ᵥ x)⁻¹ • grad x ⨯₃ star x, by simp [cross_cross_eq_smul_sub_smul', dotProduct_comm x, a, nz], fun v b => ⟨(star x ⬝ᵥ x)⁻¹ * star x ⬝ᵥ v, form x v, ?_⟩⟩
  rw [smul_comm, ← LinearMap.map_smul₂, ← cross_eq n a b, cross_cross_eq_smul_sub_smul, mul_smul, ← smul_add, dotProduct_comm v, add_sub_cancel, dotProduct_comm x, inv_smul_smul₀ nz]

theorem fderiv_form (n : x ≠ 0) (u v : V) : letI g := grad x; letI h := grad (x + u) - g - grad u
    fderiv ℝ (form · v) x u = (star h ⬝ᵥ x ⨯₃ v + star g ⬝ᵥ u ⨯₃ v - form x v * (star h ⬝ᵥ g + star g ⬝ᵥ h)) / star g ⬝ᵥ g := by
  have dot {f g : ℝ → V} {f' g'} (a : HasDerivAt f f' 0) (b : HasDerivAt g g' 0) : HasDerivAt (fun t => star (f t) ⬝ᵥ g t) (star f' ⬝ᵥ g 0 + star (f 0) ⬝ᵥ g') 0 :=
    (HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 a i).star.mul (hasDerivAt_pi.1 b i)).congr_deriv sum_add_distrib
  have line (a b c : V) : HasDerivAt (fun t : ℝ => a + t • (b + t • c)) b 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul (((hasDerivAt_id' _).smul_const c).const_add b)).const_add a
  have g : HasDerivAt (fun t : ℝ => grad (x + t • u)) (grad (x + u) - grad x - grad u) 0 := by
    convert line (grad x) _ (grad u) using 1; ext t i; fin_cases i <;> simp [grad] <;> ring
  have c : HasDerivAt (fun t : ℝ => (x + t • u) ⨯₃ v) (u ⨯₃ v) 0 := by convert line (x ⨯₃ v) _ 0 using 2; simp
  refine (((smooth_form n v).diff.hasFDerivAt.hasLineDerivAt u).unique ((dot g c).mul ((dot g g).inv (by simpa using grad_ne n)))).trans ?_
  simp only [zero_smul, add_zero, form, Pi.inv_apply]; ring

theorem fderiv_symm {u} (n : x ≠ 0) (a : grad x ⬝ᵥ x = 0) (b : grad x ⬝ᵥ u = 0) (c : grad x ⬝ᵥ v = 0) : fderiv ℝ (form · v) x u = fderiv ℝ (form · u) x v := by
  suffices u ⨯₃ v - form x v • (grad (x + u) - grad x - grad u) = v ⨯₃ u - form x u • (grad (x + v) - grad x - grad v) by
    replace := congr(star (grad x) ⬝ᵥ $this)
    simp only [fderiv_form n, cross_eq n a b, cross_eq n a c, dotProduct_smul, dotProduct_sub, smul_eq_mul] at this ⊢
    linear_combination this / star (grad x) ⬝ᵥ grad x
  obtain ⟨t, e, h⟩ := exists_line n a
  obtain ⟨p, q, rfl⟩ := h u b
  obtain ⟨r, s, rfl⟩ := h v c
  have f (p q : ℂ) : form x (p • x + q • t) = q := by simp [form, e, grad_ne n]
  rw [f, f]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, ← cross_anticomm x t, e]
  ext i; fin_cases i <;> simp [grad] <;> ring

abbrev S : Blocks := Curve.curve.blocks

def down : AmbientAffineSpace S →L[ℂ] V := .pi fun j => .proj ⟨(), j⟩

theorem down_ne {x} (h : x ∈ opens S) : down x ≠ 0 := Function.ne_iff.2 (h ())

theorem down_torus (t x) : down (torus t x) = t () • down x := rfl

theorem of_tangent {x v} (h : x ∈ locus S) (k : v ∈ tangent S x) : grad (down x) ⬝ᵥ down x = 0 ∧ grad (down x) ⬝ᵥ down v = 0 := by
  obtain ⟨a, b⟩ := (mem_tangent.1 ⟨h, k⟩).2 () _ rfl
  simp [Fin.sum_univ_three, grad, dotProduct, down] at a b ⊢
  exact ⟨by linear_combination 3 * a, by linear_combination b⟩

def cov (x : AmbientAffineSpace S) : AmbientAffineSpace S →L[ℂ] ℂ := LinearMap.toContinuousLinearMap ⟨⟨fun v => form (down x) (down v), by simp [form, add_mul]⟩, by simp [form, mul_assoc]⟩

theorem cov_apply (x v) : cov x v = form (down x) (down v) := rfl

abbrev w (x : AmbientAffineSpace S) := (cov x).restrictScalars ℝ

theorem smooth_down {f : V → ℂ} {x} (h : ContDiffAt ℝ ∞ f (down x)) : ContDiffAt ℝ ∞ (fun x => f (down x)) x := h.comp x (down.contDiff.restrict_scalars ℝ).contDiffAt

theorem smooth_w {x} (m : x ∈ opens S) : ContDiffAt ℝ ∞ w x := (contDiffOn_clm_apply (f := w)).2
  (fun v x m => by simpa only [ContinuousLinearMap.coe_restrictScalars', cov_apply] using (smooth_down (smooth_form (down_ne m) (down v))).contDiffWithinAt) |>.contDiffAt (isOpen_opens.mem_nhds m)

theorem pure : res (ι <| w ·) ∈ type S 1 0 := mem_type.2 fun z => .trans (congrArg res (funext fun x =>
  (Ext.map_ι ..).trans ((congrArg ι (by ext; simp)).trans (map_smul ι _ (w x))))) (map_smul res _ (ι <| w ·))

theorem mem_closed : res (ι <| w ·) ∈ closed S := by
  obtain ⟨β, b, e⟩ : ∃ β, Basic β ∧ ∀ x ∈ opens S, β x = ι (w x) := by
    refine ⟨_, .sum (s := univ) fun k => (Basic.fn (f := fun x => w x ((frame S).ξ k x)) ⟨fun x m => (isOpen_opens.eventually_mem m.1).mono fun x m =>
      (smooth_w m).clm_apply (((frame S).ξ k).contDiff.restrict_scalars ℝ).contDiffAt, fun {t} n x => ?_⟩).mul (.df ((frame S).smooth k)), fun x m => ?_⟩
    · have := n ()
      have : conj (t ()) ≠ 0 := by simpa
      simp [Frame.comm, cov_apply, down_torus, form, grad_smul]; field_simp
    · rw [(frame S).expand m (w x) (by simp [cov_apply, down_torus, form])]; simp [fn_apply]
  refine ⟨β, ⟨b, ?_⟩, res_congr fun x m => e x m.1⟩
  rw [res_congr fun x m => d_congr ((isOpen_opens.eventually_mem m.1).mono e)]
  refine ext_values (d_ofDegree (fun _ => ι_degree _) fun x m => (smooth_ι (smooth_w m.1)).diff) (zero_mem _) fun x v t => ?_
  have der {f : V → ℂ} (h : ContDiffAt ℝ ∞ f (down x)) (u) : fderiv ℝ (fun x => f (down x)) x u = fderiv ℝ f (down x) (down u) :=
    DFunLike.congr_fun (h.diff.hasFDerivAt.comp x (down.hasFDerivAt.restrictScalars ℝ)).fderiv u
  rw [t.value_res, pair_d_ι (smooth_w t.1.1), map_zero, sub_eq_zero]
  simp only [ContinuousLinearMap.coe_restrictScalars', cov_apply, der (smooth_form (down_ne t.1.1) _)]
  exact fderiv_symm (down_ne t.1.1) (of_tangent t.1 (t.2 0)).1 (of_tangent t.1 (t.2 0)).2 (of_tangent t.1 (t.2 1)).2

theorem nonempty : (locus S).Nonempty := ⟨fun s => (![0, 1, 0] : V) s.2, ((mem_tangent (S := S) (v := 0)).2 ⟨fun _ => ⟨(1 : Fin 3), one_ne_zero⟩, by rintro _ _ rfl; simp⟩).1⟩

theorem exists_form : ∃ X : Factor, X.d = 1 ∧ letI S := X.blocks
    (locus S).Nonempty ∧ ∃ a ∈ closed S, a ∈ type S 1 0 ∧ ∃ (f : _) (c : ℂ), Smooth f ∧ (∀ x ∈ locus S, 0 < (f x).re) ∧ res (fn f) * fubini () = c • (a * a.bar) := by
  refine ⟨Curve.curve, rfl, nonempty, _, mem_closed, pure,
    fun x => (star (down x) ⬝ᵥ down x) ^ 2 * (star (grad (down x)) ⬝ᵥ grad (down x))⁻¹, .I / (2 * Real.pi), ⟨fun x m => ?_, fun {t} n x => ?_⟩, fun x m => ?_, ?_⟩
  · exact (isOpen_opens.eventually_mem m.1).mono fun x m => smooth_down (f := fun x => (star x ⬝ᵥ x) ^ 2 * (star (grad x) ⬝ᵥ grad x)⁻¹)
      (((smooth_dot (f := fun x => x) (g := fun x => x) (by fun_prop) (by fun_prop)).pow 2).contDiffAt.mul ((smooth_dot smooth_grad smooth_grad).contDiffAt.inv (grad_ne (down_ne m))))
  · have := n ()
    have : conj (t ()) ≠ 0 := by simpa
    simp [down_torus, grad_smul]; field_simp
  · exact (Complex.pos_iff.1 (mul_pos (pow_pos (dotProduct_star_self_pos_iff.2 (down_ne m.1)) 2)
      (inv_pos.2 ((dotProduct_star_self_nonneg _).lt_of_ne' (grad_ne (down_ne m.1)))))).1
  refine ext_values (S := S) (n := 2) (by rw [mem_ofDegree, map_mul, Form.scale_fn, mem_ofDegree.1 (fubini_spec _).1, mul_smul_comm])
    (Submodule.smul_mem _ _ (by simpa using type_le_ofDegree (type_mul pure (bar_type pure)))) fun x v t => ?_
  have nz := mt dotProduct_star_self_eq_zero.1 (down_ne t.1.1)
  have met (i j) : metric (S := S) () x (v i) (v j) = star (down x ⨯₃ down (v i)) ⬝ᵥ down x ⨯₃ down (v j) / (star (down x) ⬝ᵥ down x) ^ 2 := by
    simp only [metric, show ∀ u v, herm (S := S) () u v = star (down u) ⬝ᵥ down v from fun _ _ => rfl]
    field_simp; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  have mul (f a) : t.value (res (fn f) * a) = f x * t.value a := by induction a; rw [← map_mul, t.value_res, t.value_res]; simp [fn_apply]
  rw [mul, (fubini_spec _).2, map_smul, Form.bar_res, ← map_mul res, t.value_res]
  simp [met, fun i => cross_eq (down_ne t.1.1) (of_tangent t.1 (t.2 i)).1 (of_tangent t.1 (t.2 i)).2, show ∀ w (v : AmbientAffineSpace S), Ext.const (Ext.contract v (ι w)) = w v from pair_ι, w, cov_apply]
  have := grad_ne (down_ne t.1.1)
  field_simp

end Arakelov.Hodge.Cubic
