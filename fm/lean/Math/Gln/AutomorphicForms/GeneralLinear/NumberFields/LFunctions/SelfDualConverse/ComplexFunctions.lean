import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.Steps

open NumberField Filter Topology RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.QuarticTwistFamilies.ComplexFunctionTransfer
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

variable {C : Type} [CommRing C] [TopologicalSpace C] [Fn C] {Ψ : C ≃+* ℂ}

theorem der_iff (k : Iso Ψ) (hi : ∀ x, Ψ (Fn.inv x) = (Ψ x)⁻¹) {f : C → C} {g : ℂ → ℂ} (h : ∀ x, Ψ (f x) = g (Ψ x)) (d s : C) :
    Der f d s ↔ HasDerivAt g (Ψ d) (Ψ s) := by
  let H : C ≃ₜ ℂ := ⟨Ψ.toEquiv, k.1, k.2⟩
  have e : map Ψ (𝓝[≠] (0 : C)) = 𝓝[≠] 0 := (H.map_punctured_nhds_eq 0).trans (congrArg (fun x : ℂ => 𝓝[≠] x) (map_zero Ψ))
  rw [hasDerivAt_iff_tendsto_slope_zero, ← e, tendsto_map'_iff]
  refine H.isInducing.tendsto_nhds_iff.trans (tendsto_congr fun t => ?_)
  show Ψ (Fn.inv t * (f (s + t) + -f s)) = (Ψ t)⁻¹ * (g (Ψ s + Ψ t) - g (Ψ s))
  rw [map_mul, map_add, map_neg, hi, h, h, map_add, sub_eq_add_neg]

omit [Fn C] in
theorem nonneg (k : Iso Ψ) (x : C) : Nonneg x ↔ ∃ r : ℝ, 0 ≤ r ∧ Ψ x = r :=
  ⟨fun h => (nonneg_iff _).1 (nonneg_map Ψ k.1 h), fun h => by simpa using nonneg_map Ψ.symm k.2 ((nonneg_iff _).2 h)⟩
omit [Fn C] in
theorem pos (k : Iso Ψ) (x : C) : Pos x ↔ ∃ r : ℝ, 0 < r ∧ Ψ x = r :=
  (and_congr Ψ.map_ne_zero_iff.symm ((nonneg k x).trans (nonneg_iff _).symm)).trans (pos_iff _)
omit [Fn C] in
theorem real (k : Iso Ψ) {x : C} (h : Nonneg (x * x)) : ∃ r : ℝ, Ψ x = r := by
  obtain ⟨r, h0, e⟩ := (nonneg k _).1 h
  rw [map_mul] at e
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at a b
  refine ⟨(Ψ x).re, Complex.ext rfl (by_contra fun n => ?_)⟩
  have n : (Ψ x).im ≠ 0 := n
  have c : (Ψ x).re = 0 := (mul_eq_zero.1 (by linarith : (Ψ x).re * (Ψ x).im = 0)).resolve_right n
  rw [c] at a
  have := mul_self_pos.2 n
  linarith

theorem eq_exp {g : ℂ → ℂ} (h0 : g 0 = 1) (h : ∀ s, HasDerivAt g (g s) s) (s : ℂ) : g s = Complex.exp s := by
  have d (s : ℂ) : HasDerivAt (fun s => g s * Complex.exp (-s)) 0 s := by
    have := (h s).mul (hasDerivAt_neg' s).cexp
    exact this.congr_deriv (by ring)
  have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) s 0
  rw [h0, neg_zero, Complex.exp_zero, one_mul, Complex.exp_neg] at e
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero s)).1 e

theorem dic {c : Fin 2 → C} (h : IsFn c) (k : Iso Ψ) (hI : Ψ Fn.i = Complex.I) : Dic Ψ := by
  have hi (x : C) : Ψ (Fn.inv x) = (Ψ x)⁻¹ := by
    by_cases e : x = 0
    · rw [e, show Fn.inv (0 : C) = 0 from h.inv.1, map_zero, inv_zero]
    · exact eq_inv_of_mul_eq_one_right ((map_mul Ψ _ _).symm.trans ((congrArg Ψ (h.inv.2 x e)).trans (map_one Ψ)))
  have hr (x : C) : Ψ (Fn.re x) = (Ψ x).re ∧ Ψ (Fn.im x) = (Ψ x).im := by
    obtain ⟨a, ha⟩ := real k (h.re x).1
    obtain ⟨b, hb⟩ := real k (h.re x).2.1
    have e : Ψ x = Ψ (Fn.re x + Fn.i * Fn.im x) := congrArg Ψ (h.re x).2.2
    rw [map_add, map_mul, hI, ha, hb] at e
    rw [ha, hb, e]
    simp
  have hc (x : C) : Ψ (cj x) = starRingEnd ℂ (Ψ x) := by
    show Ψ (Fn.re x + -(Fn.i * Fn.im x)) = _
    rw [map_add, map_neg, map_mul, hI, (hr x).1, (hr x).2]
    exact Complex.ext (by simp) (by simp)
  have he (x : C) : Ψ (Fn.exp x) = Complex.exp (Ψ x) := by
    have := eq_exp (g := fun z => Ψ (Fn.exp (Ψ.symm z))) (by rw [map_zero, show Fn.exp (0 : C) = 1 from h.exp.1, map_one]) (fun s => by
      have := (der_iff k hi (g := fun z => Ψ (Fn.exp (Ψ.symm z))) (fun x => by rw [Ψ.symm_apply_apply]) _ _).1 (h.exp.2 (Ψ.symm s))
      rwa [Ψ.apply_symm_apply] at this) (Ψ x)
    rwa [Ψ.symm_apply_apply] at this
  have hs (x y : C) (a b : ℝ) (p : Ψ x = a) (q : Ψ y = b) : Ψ (y + -x) = (b - a : ℝ) := by
    rw [map_add, map_neg, p, q, Complex.ofReal_sub, sub_eq_add_neg]
  refine ⟨k, hI, hi, fun x => (hr x).1, fun x => (hr x).2, fun x => ?_, hc, fun t s r r0 e => ?_, pos k, fun x y a b p q => ?_, fun x y a b p q => ?_,
    fun f g e => ?_⟩
  · obtain ⟨r, r0, e⟩ := (nonneg k _).1 (h.nrm x).1
    have p : Ψ (Fn.nrm x * Fn.nrm x) = Ψ (x * cj x) := congrArg Ψ (h.nrm x).2
    rw [map_mul, map_mul, hc, e, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_inj, sq] at p
    rw [e, (mul_self_inj r0 (norm_nonneg _)).1 p]
  · obtain ⟨p, q⟩ := h.log t ((pos k t).2 ⟨r, r0, e⟩)
    have p : (Ψ (Fn.log t)).im = 0 := Complex.ofReal_eq_zero.1 ((hr _).2.symm.trans ((congrArg Ψ p).trans (map_zero Ψ)))
    have q : Complex.exp (Ψ (Fn.log t)) = r := (he _).symm.trans ((congrArg Ψ q).trans e)
    show Ψ (Fn.exp (Fn.log t * s)) = _
    rw [he, map_mul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 r0.ne'), ← q,
      Complex.log_exp (by rw [p]; exact neg_neg_of_pos Real.pi_pos) (by rw [p]; exact Real.pi_pos.le)]
  · refine (nonneg k _).trans ?_
    rw [hs x y a b p q, ← sub_nonneg]
    exact ⟨fun ⟨r, u, v⟩ => u.trans_eq (Complex.ofReal_injective v).symm, fun u => ⟨_, u, rfl⟩⟩
  · refine (pos k _).trans ?_
    rw [hs x y a b p q, ← sub_pos]
    exact ⟨fun ⟨r, u, v⟩ => u.trans_eq (Complex.ofReal_injective v).symm, fun u => ⟨_, u, rfl⟩⟩
  · refine ⟨fun H s => ?_, fun H s => ⟨Ψ.symm (deriv g (Ψ s)), (der_iff k hi e _ _).2 ?_⟩⟩
    · obtain ⟨s, rfl⟩ := Ψ.surjective s
      obtain ⟨d, hd⟩ := H s
      exact ((der_iff k hi e _ _).1 hd).differentiableAt
    · rw [Ψ.apply_symm_apply]
      exact (H _).hasDerivAt

theorem isFn : IsFn ![1, Complex.I] where
  toIsComplex := Top.cx_holds₃.1
  i := rfl
  inv := ⟨inv_zero, fun _ => mul_inv_cancel₀⟩
  re x := ⟨(nonneg_iff _).2 ⟨_, mul_self_nonneg x.re, (Complex.ofReal_mul _ _).symm⟩, (nonneg_iff _).2 ⟨_, mul_self_nonneg x.im, (Complex.ofReal_mul _ _).symm⟩,
    (Complex.re_add_im x).symm.trans (congrArg ((x.re : ℂ) + ·) (mul_comm _ _))⟩
  nrm x := ⟨(nonneg_iff _).2 ⟨_, norm_nonneg x, rfl⟩, by
    have e : cj x = starRingEnd ℂ x := show (x.re : ℂ) + -(Complex.I * x.im) = _ from Complex.ext (by simp) (by simp)
    show (‖x‖ : ℂ) * ‖x‖ = x * cj x
    rw [e, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]⟩
  exp := ⟨Complex.exp_zero, fun s => (der_iff (Ψ := .refl ℂ) ⟨continuous_id, continuous_id⟩ (fun _ => rfl) (g := Complex.exp) (fun _ => rfl) _ _).2 (Complex.hasDerivAt_exp s)⟩
  log t h := ⟨by
    obtain ⟨r, r0, rfl⟩ := (pos_iff t).1 h
    show (((Complex.log r).im : ℝ) : ℂ) = 0
    rw [← Complex.ofReal_log r0.le, Complex.ofReal_im, Complex.ofReal_zero], Complex.exp_log h.1⟩

end ComplexFunctionTransfer
open GeneralLinearForms.RamanujanBridge ComplexFunctionTransfer in
theorem s_fn : St_fn := by
  refine ⟨isFn, fun C _ _ _ c h => ?_⟩
  obtain ⟨Ψ, k⟩ := Top.cxU_holds C c h.toIsComplex
  have e : Ψ Fn.i * Ψ Fn.i = Complex.I * Complex.I := by
    rw [← map_mul, h.i, show c 1 * c 1 = -1 from h.sq, map_neg, map_one, Complex.I_mul_I]
  obtain e | e := mul_self_eq_mul_self_iff.1 e
  · exact ⟨Ψ, dic h k e⟩
  · refine ⟨Ψ.trans (starRingAut : RingAut ℂ), dic h ⟨Complex.continuous_conj.comp k.1, k.2.comp Complex.continuous_conj⟩ ?_⟩
    show starRingEnd ℂ (Ψ Fn.i) = _
    rw [e, map_neg, Complex.conj_I, neg_neg]

end GeneralLinearForms.QuarticTwistFamilies
