import Mathlib

namespace PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement

open MvPolynomial Filter Topology

abbrev V : Type := Fin 3 → ℂ

def IsSmoothCubic (P : MvPolynomial (Fin 3) ℂ) : Prop :=
  P.IsHomogeneous 3 ∧ ∀ x : V, x ≠ 0 → eval x P = 0 → ∃ i, eval x (pderiv i P) ≠ 0

def X (P : MvPolynomial (Fin 3) ℂ) : Type :=
  {p : Projectivization ℂ V // eval p.rep P ≠ 0}

variable {P : MvPolynomial (Fin 3) ℂ}

def Over (p : X P) (x : V) : Prop :=
  ∃ hx : x ≠ 0, p.1 = Projectivization.mk ℂ x hx

def IsHolomorphicSelfMap (f : X P → X P) : Prop :=
  ∀ (p : X P) (x : V), Over p x → ∃ F : V → V, ∀ᶠ y in 𝓝 x,
    DifferentiableAt ℂ F y ∧ ∀ q : X P, Over q y → Over (f q) (F y)

theorem IsHolomorphicSelfMap.id : IsHolomorphicSelfMap (fun p : X P => p) := fun _ _ _ =>
  ⟨fun y => y, Eventually.of_forall fun _ => ⟨differentiableAt_id, fun _ h => h⟩⟩

theorem IsHolomorphicSelfMap.comp {f g : X P → X P} (hg : IsHolomorphicSelfMap g) (hf : IsHolomorphicSelfMap f) : IsHolomorphicSelfMap (fun p => g (f p)) := by
  intro p x hx
  obtain ⟨F, hF⟩ := hf p x hx
  have h0 := hF.self_of_nhds
  obtain ⟨G, hG⟩ := hg (f p) (F x) (h0.2 p hx)
  refine ⟨fun y => G (F y), ?_⟩
  filter_upwards [hF, h0.1.continuousAt.eventually hG] with y h1 h2
  exact ⟨h2.1.comp y h1.1, fun q hq => h2.2 _ (h1.2 q hq)⟩

def Aut (P : MvPolynomial (Fin 3) ℂ) : Subgroup (Equiv.Perm (X P)) where
  carrier := {f | IsHolomorphicSelfMap f ∧ IsHolomorphicSelfMap f.symm}
  mul_mem' := fun ha hb => ⟨ha.1.comp hb.1, hb.2.comp ha.2⟩
  one_mem' := ⟨IsHolomorphicSelfMap.id, IsHolomorphicSelfMap.id⟩
  inv_mem' := fun ha => ⟨ha.2, ha.1⟩

def LinearStatement : Prop :=
  ∀ P : MvPolynomial (Fin 3) ℂ, IsSmoothCubic P → ∀ f ∈ Aut P, ∃ A : V ≃ₗ[ℂ] V,
    (∀ x : V, eval (A x) P = eval x P) ∧ ∀ (p : X P) (x : V), Over p x → Over (f p) (A x)

def FiniteStatement : Prop :=
  ∀ P : MvPolynomial (Fin 3) ℂ, IsSmoothCubic P → Finite (Aut P)

theorem over_rep (p : X P) : Over p p.1.rep :=
  ⟨p.1.rep_nonzero, p.1.mk_rep.symm⟩

theorem Over.unique {p q : X P} {x : V} (hp : Over p x) (hq : Over q x) : p = q :=
  Subtype.ext (hp.2.trans hq.2.symm)

theorem Over.smul {p : X P} {x : V} (h : Over p x) {a : ℂ} (ha : a ≠ 0) : Over p (a • x) :=
  ⟨smul_ne_zero ha h.1, h.2.trans ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a, rfl⟩).symm⟩

theorem Over.exists_smul {p : X P} {x y : V} (hx : Over p x) (hy : Over p y) :
    ∃ a : ℂ, a ≠ 0 ∧ y = a • x := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ hy.1 hx.1).1 (hy.2.symm.trans hx.2)
  refine ⟨a, ?_, ha.symm⟩
  rintro rfl
  exact hy.1 (by rw [← ha, zero_smul])

theorem eval_smul_of_homogeneous {n : ℕ} (hP : P.IsHomogeneous n) (a : ℂ) (x : V) :
    eval (a • x) P = a ^ n * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i, d i = n := by
    have := hP (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h]
  ring

theorem exists_over_iff {n : ℕ} (hP : P.IsHomogeneous n) (x : V) :
    (∃ p : X P, Over p x) ↔ x ≠ 0 ∧ eval x P ≠ 0 := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨a, ha, rfl⟩ := (over_rep p).exists_smul hp
    refine ⟨hp.1, ?_⟩
    rw [eval_smul_of_homogeneous hP]
    exact mul_ne_zero (pow_ne_zero _ ha) p.2
  · rintro ⟨h0, h⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x h0
    refine ⟨⟨Projectivization.mk ℂ x h0, ?_⟩, h0, rfl⟩
    rw [← ha, Units.smul_def, eval_smul_of_homogeneous hP]
    exact mul_ne_zero (pow_ne_zero _ a.ne_zero) h

theorem smooth_iff : IsSmoothCubic P ↔
    P.IsHomogeneous 3 ∧ ∀ x : V, x ≠ 0 → ∃ i, eval x (pderiv i P) ≠ 0 := by
  refine and_congr_right fun hP => ⟨fun h x hx => ?_, fun h x hx _ => h x hx⟩
  by_contra hn
  push Not at hn
  have e := congrArg (eval x) hP.sum_X_mul_pderiv
  simp [hn] at e
  obtain ⟨i, hi⟩ := h x hx e
  exact hi (hn i)

def chart (i : Fin 3) (a : Fin 2 → ℂ) : V := Fin.insertNth i 1 a

def HolChart (f : X P → X P) : Prop :=
  ∀ (p : X P) (i j : Fin 3) (a c : Fin 2 → ℂ), Over p (chart i a) → Over (f p) (chart j c) →
    ∃ G : (Fin 2 → ℂ) → (Fin 2 → ℂ), ∀ᶠ b in 𝓝 a, DifferentiableAt ℂ G b ∧
      ∀ q : X P, Over q (chart i b) → Over (f q) (chart j (G b))

theorem chart_differentiable (i : Fin 3) : Differentiable ℂ (chart i) := by
  rw [differentiable_pi]
  intro j
  refine Fin.succAboveCases i ?_ (fun m => ?_) j
  · simp [chart]
  · simpa [chart] using differentiable_apply m

theorem chart_div {x : V} {i : Fin 3} (h : x i ≠ 0) :
    chart i (fun m => x (i.succAbove m) / x i) = (x i)⁻¹ • x := by
  funext j
  refine Fin.succAboveCases i ?_ (fun m => ?_) j
  · simp [chart, h]
  · simp [chart, div_eq_inv_mul]

theorem div_differentiableAt {x : V} {i : Fin 3} (h : x i ≠ 0) :
    DifferentiableAt ℂ (fun (y : V) (m : Fin 2) => y (i.succAbove m) / y i) x := by
  rw [differentiableAt_pi]
  intro m
  simp only [div_eq_mul_inv]
  exact (differentiableAt_apply (𝕜 := ℂ) _ x).mul ((differentiableAt_apply (𝕜 := ℂ) i x).inv h)

theorem hol_iff_chart (f : X P → X P) : IsHolomorphicSelfMap f ↔ HolChart f := by
  constructor
  · intro hf p i j a c ha hc
    obtain ⟨F, hF⟩ := hf p _ ha
    have h0 := hF.self_of_nhds
    have hj : F (chart i a) j ≠ 0 := by
      obtain ⟨t, ht, h⟩ := hc.exists_smul (h0.2 p ha)
      rw [h]
      simpa [chart] using ht
    have hj' : ∀ᶠ y in 𝓝 (chart i a), F y j ≠ 0 :=
      ((continuous_apply j).continuousAt.comp h0.1.continuousAt).eventually_ne hj
    refine ⟨fun b m => F (chart i b) (j.succAbove m) / F (chart i b) j, ?_⟩
    filter_upwards [(chart_differentiable i).continuous.continuousAt.eventually (hF.and hj')]
      with b hb
    have hd := (div_differentiableAt hb.2).comp b (hb.1.1.comp b (chart_differentiable i b))
    refine ⟨hd, fun q hq => ?_⟩
    rw [chart_div hb.2]
    exact (hb.1.2 q hq).smul (inv_ne_zero hb.2)
  · intro hf p x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (f p).1.rep_nonzero
    obtain ⟨G, hG⟩ := hf p i j _ _ (chart_div hi ▸ hx.smul (inv_ne_zero hi))
      (chart_div hj ▸ (over_rep (f p)).smul (inv_ne_zero hj))
    refine ⟨fun y => chart j (G fun m => y (i.succAbove m) / y i), ?_⟩
    filter_upwards [(div_differentiableAt hi).continuousAt.eventually hG,
      (continuous_apply i).continuousAt.eventually_ne hi] with y h1 h2
    exact ⟨(chart_differentiable j _).comp y (h1.1.comp y (div_differentiableAt h2)),
      fun q hq => h1.2 q (chart_div h2 ▸ hq.smul (inv_ne_zero h2))⟩

theorem exists_induced {n : ℕ} (hP : P.IsHomogeneous n) (A : V ≃ₗ[ℂ] V)
    (hA : ∀ x : V, eval (A x) P = eval x P) :
    ∃ f : X P → X P, IsHolomorphicSelfMap f ∧ ∀ (p : X P) (x : V), Over p x → Over (f p) (A x) := by
  have h : ∀ p : X P, ∃ q : X P, Over q (A p.1.rep) := fun p =>
    (exists_over_iff hP _).2 ⟨by simpa using p.1.rep_nonzero, by rw [hA]; exact p.2⟩
  choose f hf using h
  have key : ∀ (p : X P) (x : V), Over p x → Over (f p) (A x) := by
    intro p x hx
    obtain ⟨a, ha, rfl⟩ := (over_rep p).exists_smul hx
    rw [map_smul]
    exact (hf p).smul ha
  exact ⟨f, fun p x _ => ⟨A, Eventually.of_forall fun y =>
    ⟨A.toContinuousLinearEquiv.differentiableAt, fun q hq => key q y hq⟩⟩, key⟩

theorem linear_mem {n : ℕ} (hP : P.IsHomogeneous n) (A : V ≃ₗ[ℂ] V)
    (hA : ∀ x : V, eval (A x) P = eval x P) :
    ∃ f ∈ Aut P, ∀ (p : X P) (x : V), Over p x → Over (f p) (A x) := by
  obtain ⟨f, hf, hf'⟩ := exists_induced hP A hA
  obtain ⟨g, hg, hg'⟩ := exists_induced hP A.symm fun x => by rw [← hA, A.apply_symm_apply]
  refine ⟨⟨f, g, fun p => ?_, fun p => ?_⟩, ⟨hf, hg⟩, hf'⟩
  · exact Over.unique (by simpa using hg' _ _ (hf' _ _ (over_rep p))) (over_rep p)
  · exact Over.unique (by simpa using hf' _ _ (hg' _ _ (over_rep p))) (over_rep p)

noncomputable def fermat : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3

theorem fermat_smooth : IsSmoothCubic fermat := by
  refine ⟨((isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _)).add
    (isHomogeneous_X_pow _ _), fun x hx _ => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine ⟨i, ?_⟩
  fin_cases i <;> simpa [fermat, Derivation.leibniz_pow, pderiv_X] using hi

theorem fermat_nontrivial : ∃ f ∈ Aut fermat, f ≠ 1 := by
  obtain ⟨f, hf, h⟩ := linear_mem fermat_smooth.1
    (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap (0 : Fin 3) 1)) fun x => by
      have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      simp [fermat, LinearMap.funLeft_apply, h2, add_comm]
  refine ⟨f, hf, ?_⟩
  rintro rfl
  obtain ⟨p, hp⟩ := (exists_over_iff fermat_smooth.1 ![1, 0, 0]).2
    ⟨by simp, by simp [fermat]⟩
  obtain ⟨a, -, ha⟩ := hp.exists_smul (h p _ hp)
  simpa [LinearMap.funLeft_apply] using congrFun ha 1

theorem triangle_infinite :
    Infinite (Aut (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2)) := by
  have hP : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 :=
    ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).mul (isHomogeneous_X ℂ 2)
  have h := fun t : ℂˣ => linear_mem hP
    (LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (![t, t⁻¹, 1] i)) fun x => by
      simp [LinearEquiv.smulOfUnit, Units.smul_def]
      left
      field_simp
  choose f hf hf' using h
  obtain ⟨p, hp⟩ := (exists_over_iff hP ![1, 1, 1]).2 ⟨by simp, by simp⟩
  have : Infinite ℂˣ := Infinite.of_injective
    (fun n : ℕ => Units.mk0 ((n : ℂ) + 1) (Nat.cast_add_one_ne_zero n)) fun a b hab => by
      simpa using hab
  refine Infinite.of_injective (fun t : ℂˣ => (⟨f t, hf t⟩ : Aut _)) fun s t hst => ?_
  have e : f s = f t := congrArg Subtype.val hst
  obtain ⟨a, -, ha⟩ := (hf' s p _ hp).exists_smul (e ▸ hf' t p _ hp)
  have h2 := congrFun ha 2
  have h0 := congrFun ha 0
  simp [LinearEquiv.smulOfUnit, Units.smul_def] at h2 h0
  ext
  rw [h0, ← h2, one_mul]

end PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement
