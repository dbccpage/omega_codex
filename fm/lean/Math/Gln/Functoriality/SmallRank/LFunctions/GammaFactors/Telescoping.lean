import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_charTwist_of_iso reidx_charTwist_iso iso_of good_charTwist supercuspidal_charTwist)
open AutomorphicRepresentationsGL.Red (du th)
variable {x : Pt} {n m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {a b c : Cl x} {χ χ' : Chr x} {S T U : Multiset (Cl x)} {ψ : AddChar x.K Circle} {L : List (Cl x)}
variable {f g h f' g' : ℂ → ℂ}
theorem ev_cod {p : ℂ → Prop} : (∀ᶠ s in codiscrete ℂ, p s) ↔ ∀ z, ∀ᶠ s in 𝓝[≠] z, p s := by
  simp [Filter.Eventually, codiscrete, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
theorem meromorphicEq_iff : MeromorphicEq f g ↔ ∀ z, f =ᶠ[𝓝[≠] z] g := ev_cod
theorem MeromorphicEq.rfl : MeromorphicEq f f := EventuallyEq.rfl
theorem MeromorphicEq.of_eq (e : ∀ s, f s = g s) : MeromorphicEq f g := Eventually.of_forall e
theorem MeromorphicEq.symm (e : MeromorphicEq f g) : MeromorphicEq g f := EventuallyEq.symm e
theorem MeromorphicEq.trans (e : MeromorphicEq f g) (e' : MeromorphicEq g h) : MeromorphicEq f h := EventuallyEq.trans e e'
instance : Trans MeromorphicEq MeromorphicEq MeromorphicEq := ⟨MeromorphicEq.trans⟩
theorem MeromorphicEq.mul (e : MeromorphicEq f g) (e' : MeromorphicEq f' g') : MeromorphicEq (fun s => f s * f' s) fun s => g s * g' s := EventuallyEq.mul e e'
theorem MeromorphicEq.div (e : MeromorphicEq f g) (e' : MeromorphicEq f' g') : MeromorphicEq (fun s => f s / f' s) fun s => g s / g' s := EventuallyEq.div e e'
theorem MeromorphicEq.inv (e : MeromorphicEq f g) : MeromorphicEq (fun s => (f s)⁻¹) fun s => (g s)⁻¹ := EventuallyEq.inv e
theorem MeromorphicEq.pow (e : MeromorphicEq f g) (k : ℕ) : MeromorphicEq (fun s => f s ^ k) fun s => g s ^ k := e.mono fun s h => by simp only [h]
theorem MeromorphicEq.prod {I : Type*} (t : Finset I) {F G : I → ℂ → ℂ} (e : ∀ i ∈ t, MeromorphicEq (F i) (G i)) :
    MeromorphicEq (fun s => ∏ i ∈ t, F i s) fun s => ∏ i ∈ t, G i s :=
  ((eventually_all_finset t).2 e).mono fun s h => Finset.prod_congr _root_.rfl h
theorem MeromorphicEq.mprod {I : Type*} (t : Multiset I) {F G : I → ℂ → ℂ} (e : ∀ i ∈ t, MeromorphicEq (F i) (G i)) :
    MeromorphicEq (fun s => (t.map fun i => F i s).prod) fun s => (t.map fun i => G i s).prod := by
  induction t using Multiset.induction_on with
  | empty => exact .rfl
  | cons a t ih => simpa using (e a (by simp)).mul (ih fun i m => e i (by simp [m]))
theorem cod_homeo (φ : ℂ ≃ₜ ℂ) : Tendsto φ (codiscrete ℂ) (codiscrete ℂ) := fun A hA => ev_cod.2 fun z =>
  (tendsto_nhdsWithin_iff.2 ⟨(φ.continuous.tendsto z).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun s hs e => hs (φ.injective e)⟩ : Tendsto φ (𝓝[≠] z) (𝓝[≠] (φ z))) (ev_cod.1 hA (φ z))
theorem MeromorphicEq.shift (e : MeromorphicEq f g) (z : ℂ) : MeromorphicEq (fun s => f (s + z)) fun s => g (s + z) := cod_homeo (.addRight z) e
theorem MeromorphicEq.refl (e : MeromorphicEq f g) (z : ℂ) : MeromorphicEq (fun s => f (z - s)) fun s => g (z - s) := cod_homeo (.subLeft z) e
theorem MeromorphicEq.order (e : MeromorphicEq f g) (s) : meromorphicOrderAt f s = meromorphicOrderAt g s := meromorphicOrderAt_congr (meromorphicEq_iff.1 e s)
theorem MeromorphicEq.eq_of_cont (e : MeromorphicEq f g) (c : Continuous f) (c' : Continuous g) : f = g := funext fun z =>
  tendsto_nhds_unique_of_eventuallyEq (c.tendsto z |>.mono_left nhdsWithin_le_nhds) (c'.tendsto z |>.mono_left nhdsWithin_le_nhds)
    (meromorphicEq_iff.1 e z)
def IsMeromorphicNowhereLocallyZero (f : ℂ → ℂ) : Prop := MeromorphicOn f Set.univ ∧ ∀ s, meromorphicOrderAt f s ≠ ⊤
theorem IsMeromorphicNowhereLocallyZero.at (h : IsMeromorphicNowhereLocallyZero f) (s) : MeromorphicAt f s := h.1 s trivial
theorem isMeromorphicNowhereLocallyZero_iff : IsMeromorphicNowhereLocallyZero f ↔ ∀ s, MeromorphicAt f s ∧ ∀ᶠ z in 𝓝[≠] s, f z ≠ 0 :=
  ⟨fun h s => ⟨h.at s, (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h.at s)).1 (h.2 s)⟩,
    fun h => ⟨fun s _ => (h s).1, fun s => (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h s).1).2 (h s).2⟩⟩
theorem IsMeromorphicNowhereLocallyZero.ne (h : IsMeromorphicNowhereLocallyZero f) : ∀ᶠ s in codiscrete ℂ, f s ≠ 0 := ev_cod.2 fun s => (isMeromorphicNowhereLocallyZero_iff.1 h s).2
theorem IsMeromorphicNowhereLocallyZero.congr (h : IsMeromorphicNowhereLocallyZero f) (e : MeromorphicEq f g) : IsMeromorphicNowhereLocallyZero g :=
  ⟨fun s _ => (h.at s).congr (meromorphicEq_iff.1 e s), fun s => e.order s ▸ h.2 s⟩
theorem isMeromorphicNowhereLocallyZero_const {c : ℂ} (h : c ≠ 0) : IsMeromorphicNowhereLocallyZero fun _ => c := isMeromorphicNowhereLocallyZero_iff.2 fun s => ⟨.const _ _, .of_forall fun _ => h⟩
theorem IsMeromorphicNowhereLocallyZero.mul (h : IsMeromorphicNowhereLocallyZero f) (h' : IsMeromorphicNowhereLocallyZero g) : IsMeromorphicNowhereLocallyZero fun s => f s * g s := isMeromorphicNowhereLocallyZero_iff.2 fun s =>
  ⟨(h.at s).mul (h'.at s), ((isMeromorphicNowhereLocallyZero_iff.1 h s).2.and (isMeromorphicNowhereLocallyZero_iff.1 h' s).2).mono fun _ k => mul_ne_zero k.1 k.2⟩
theorem IsMeromorphicNowhereLocallyZero.inv (h : IsMeromorphicNowhereLocallyZero f) : IsMeromorphicNowhereLocallyZero fun s => (f s)⁻¹ := isMeromorphicNowhereLocallyZero_iff.2 fun s =>
  ⟨(h.at s).inv, (isMeromorphicNowhereLocallyZero_iff.1 h s).2.mono fun _ k => inv_ne_zero k⟩
theorem IsMeromorphicNowhereLocallyZero.div (h : IsMeromorphicNowhereLocallyZero f) (h' : IsMeromorphicNowhereLocallyZero g) : IsMeromorphicNowhereLocallyZero fun s => f s / g s := by simpa only [div_eq_mul_inv] using h.mul h'.inv
theorem IsMeromorphicNowhereLocallyZero.mprod {I : Type*} (t : Multiset I) {F : I → ℂ → ℂ} (e : ∀ i ∈ t, IsMeromorphicNowhereLocallyZero (F i)) :
    IsMeromorphicNowhereLocallyZero fun s => (t.map fun i => F i s).prod := by
  induction t using Multiset.induction_on with
  | empty => simpa using isMeromorphicNowhereLocallyZero_const one_ne_zero
  | cons a t ih => simpa using (e a (by simp)).mul (ih fun i m => e i (by simp [m]))
theorem IsMeromorphicNowhereLocallyZero.prod {I : Type*} (t : Finset I) {F : I → ℂ → ℂ} (e : ∀ i ∈ t, IsMeromorphicNowhereLocallyZero (F i)) : IsMeromorphicNowhereLocallyZero fun s => ∏ i ∈ t, F i s :=
  IsMeromorphicNowhereLocallyZero.mprod t.val e
theorem order_shift (f : ℂ → ℂ) (z s : ℂ) : meromorphicOrderAt (fun s => f (s + z)) s = meromorphicOrderAt f (s + z) :=
  meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (g := (· + z)) (by fun_prop) (by simp)
theorem order_refl (f : ℂ → ℂ) (z s : ℂ) : meromorphicOrderAt (fun s => f (z - s)) s = meromorphicOrderAt f (z - s) :=
  meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (g := (z - ·)) (by fun_prop) (by simp [deriv_const_sub])
theorem IsMeromorphicNowhereLocallyZero.shift (h : IsMeromorphicNowhereLocallyZero f) (z : ℂ) : IsMeromorphicNowhereLocallyZero fun s => f (s + z) :=
  ⟨fun s _ => (h.at _).comp_analyticAt (g := (· + z)) (by fun_prop), fun s => order_shift f z s ▸ h.2 _⟩
theorem IsMeromorphicNowhereLocallyZero.refl (h : IsMeromorphicNowhereLocallyZero f) (z : ℂ) : IsMeromorphicNowhereLocallyZero fun s => f (z - s) :=
  ⟨fun s _ => (h.at _).comp_analyticAt (g := (z - ·)) (by fun_prop), fun s => order_refl f z s ▸ h.2 _⟩
theorem IsMeromorphicNowhereLocallyZero.order_mul (h : IsMeromorphicNowhereLocallyZero f) (h' : IsMeromorphicNowhereLocallyZero g) (s) :
    meromorphicOrderAt (fun s => f s * g s) s = meromorphicOrderAt f s + meromorphicOrderAt g s :=
  meromorphicOrderAt_mul (h.at s) (h'.at s)
theorem MeromorphicEq.cancel_left (k : IsMeromorphicNowhereLocallyZero h) (e : MeromorphicEq (fun s => h s * f s) fun s => h s * g s) : MeromorphicEq f g :=
  (k.ne.and e).mono fun _ p => mul_left_cancel₀ p.1 p.2
theorem MeromorphicEq.cancel_right (k : IsMeromorphicNowhereLocallyZero h) (e : MeromorphicEq (fun s => f s * h s) fun s => g s * h s) : MeromorphicEq f g :=
  (k.ne.and e).mono fun _ p => mul_right_cancel₀ p.1 p.2
theorem isMeromorphicNowhereLocallyZero_of_entire (d : Differentiable ℂ f) {z} (h : f z ≠ 0) : IsMeromorphicNowhereLocallyZero f := isMeromorphicNowhereLocallyZero_iff.2 fun s =>
  ⟨(d.analyticAt s).meromorphicAt, ev_cod.1 (AnalyticOnNhd.preimage_zero_mem_codiscrete (fun s _ => d.analyticAt s) h) s⟩
@[simp] theorem multisetGamma_zero_left : multisetGammaFactor 0 T ψ = fun _ => 1 := funext fun s => by simp [multisetGammaFactor]
@[simp] theorem multisetGamma_zero_right : multisetGammaFactor S 0 ψ = fun _ => 1 := funext fun s => by simp [multisetGammaFactor]
theorem multisetGamma_add_left : multisetGammaFactor (S + T) U ψ = fun s => multisetGammaFactor S U ψ s * multisetGammaFactor T U ψ s := funext fun s => by simp [multisetGammaFactor]
theorem multisetGamma_add_right : multisetGammaFactor U (S + T) ψ = fun s => multisetGammaFactor U S ψ s * multisetGammaFactor U T ψ s := funext fun s => by
  simp [multisetGammaFactor, Multiset.prod_map_mul]
@[simp] theorem multisetGamma_singleton : multisetGammaFactor {a} {b} ψ = gam a b ψ := funext fun s => by simp [multisetGammaFactor]
theorem multisetGamma_cons_left : multisetGammaFactor (a ::ₘ S) T ψ = fun s => multisetGammaFactor {a} T ψ s * multisetGammaFactor S T ψ s := by
  rw [← Multiset.singleton_add, multisetGamma_add_left]
theorem multisetGamma_cons_right : multisetGammaFactor S (a ::ₘ T) ψ = fun s => multisetGammaFactor S {a} ψ s * multisetGammaFactor S T ψ s := by
  rw [← Multiset.singleton_add, multisetGamma_add_right]
theorem multisetGamma_sum_left {I : Type*} (t : Multiset I) (F : I → Multiset (Cl x)) :
    multisetGammaFactor (t.map F).sum T ψ = fun s => (t.map fun i => multisetGammaFactor (F i) T ψ s).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [multisetGamma_add_left, ih]
theorem multisetGamma_sum_right {I : Type*} (t : Multiset I) (F : I → Multiset (Cl x)) :
    multisetGammaFactor S (t.map F).sum ψ = fun s => (t.map fun i => multisetGammaFactor S (F i) ψ s).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [multisetGamma_add_right, ih]
theorem multisetGamma_nsmul_left (k : ℕ) : multisetGammaFactor (k • S) T ψ = fun s => multisetGammaFactor S T ψ s ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [succ_nsmul, multisetGamma_add_left, ih, pow_succ]
theorem eq_of_sub_shift_eq_of_bounded_support₂ {f g : ℂ → ℤ} (hf : ∃ B : ℝ, ∀ s, f s ≠ 0 → |s.re| ≤ B) (hg : ∃ B : ℝ, ∀ s, g s ≠ 0 → |s.re| ≤ B)
    (e : ∀ s, f s - f (s - 1) = g s - g (s - 1)) : f = g := funext fun s => by
  obtain ⟨B, hf⟩ := hf
  obtain ⟨C, hg⟩ := hg
  have k : ∀ j : ℕ, f s - g s = f (s - j) - g (s - j) := fun j => by
    induction j with
    | zero => simp
    | succ j ih => have := e (s - j); rw [sub_sub] at this; push_cast; omega
  obtain ⟨j, hj⟩ := exists_nat_gt (s.re + max B C)
  have := k j
  have l1 := le_max_left B C
  have l2 := le_max_right B C
  rw [not_imp_comm.1 (hf (s - j)) fun h => by have := neg_le_of_abs_le h; simp at this; linarith,
    not_imp_comm.1 (hg (s - j)) fun h => by have := neg_le_of_abs_le h; simp at this; linarith] at this
  omega
theorem eq_of_sub_shift_eq_of_bounded_support {f g : ℂ → ℕ} (hf : ∃ B : ℝ, ∀ s, f s ≠ 0 → |s.re| ≤ B) (hg : ∃ B : ℝ, ∀ s, g s ≠ 0 → |s.re| ≤ B)
    (e : ∀ s, (f s : ℤ) - f (s - 1) = g s - g (s - 1)) : f = g := funext fun s => by
  exact_mod_cast congrFun (eq_of_sub_shift_eq_of_bounded_support₂ (f := fun s => f s) (g := fun s => g s) (by simpa using hf) (by simpa using hg) e) s
end BaseChangeAndInduction
