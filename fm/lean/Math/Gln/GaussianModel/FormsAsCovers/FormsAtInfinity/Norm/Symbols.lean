import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.HessianRelations
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.FockAnticommutation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open ExteriorAlgebra Complex TensorProduct

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def by₁ : (κ → ℂ) →ₗ[ℂ] Module.End ℂ (ExteriorFockSpace κ) := Fintype.linearCombination ℂ fun a => (wedge a).toLinearMap

theorem by₁_apply (v : κ → ℂ) (w) : by₁ v w = ∑ a, v a • wedge a w := by simp [by₁, Fintype.linearCombination_apply]

def by₂ (M : κ → κ → ℂ) (w : ExteriorFockSpace κ) : ExteriorFockSpace κ := ∑ a, ∑ b, (2⁻¹ * M a b) • wedge a (wedge b w)

def cross : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) →ₗ[ℂ] κ → κ → ℂ :=
  LinearMap.mk₂ ℂ (fun a b i j => a i * b j - a j * b i) (by intros; ext; simp; ring) (by intros; ext; simp; ring)
    (by intros; ext; simp; ring) (by intros; ext; simp; ring)

theorem sum_wedge_wedge (M : κ → κ → ℂ) (w) : ∑ a, ∑ b, M a b • wedge a (wedge b w) = by₂ (fun a b => M a b - M b a) w := by
  have e : ∑ a, ∑ b, M b a • wedge a (wedge b w) = -∑ a, ∑ b, M a b • wedge a (wedge b w) := by
    rw [Finset.sum_comm]; simp only [← Finset.sum_neg_distrib, ← smul_neg, ← ExteriorFockSpace.wedge_wedge]
  simp only [by₂, mul_smul, sub_smul, ← Finset.smul_sum, Finset.sum_sub_distrib, e]
  module

variable (κ) in
theorem exists_exterior : ∃ J : ExteriorFockSpace κ →ₗ[ℂ] ExteriorAlgebra ℂ (κ → ℂ), J exteriorUnit = 1 ∧ ∀ v w, J (by₁ v w) = ι ℂ v * J w := by
  let F := ExteriorAlgebra.lift ℂ (A := Module.End ℂ (ExteriorFockSpace κ)) ⟨by₁, fun v => LinearMap.ext fun w => by
    simp only [Module.End.mul_apply, by₁_apply (κ := κ) v (by₁ v w)]
    simp only [by₁_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, sum_wedge_wedge]
    simp [by₂, mul_comm]⟩
  let T := F.toLinearMap.flip exteriorUnit
  have one : T 1 = exteriorUnit := congrArg (· exteriorUnit) F.map_one
  have step (v x) : T (ι ℂ v * x) = by₁ v (T x) := by
    show F _ _ = _
    rw [map_mul, lift_ι_apply]; rfl
  have onto : Function.Surjective T := fun w => by
    refine ExteriorFockSpace.induction (P := (· ∈ LinearMap.range T)) w ⟨1, one⟩ (fun _ _ => add_mem) (fun c _ => Submodule.smul_mem _ c) ?_
    rintro a _ ⟨x, rfl⟩
    exact ⟨ι ℂ (Pi.single a 1) * x, by simp [step, by₁]⟩
  obtain ⟨b⟩ : Nonempty (Module.Basis (Finset κ) ℂ (ExteriorAlgebra ℂ (κ → ℂ))) :=
    let _ := LinearOrder.lift' _ (Fintype.equivFin κ).injective; ⟨(Pi.basisFun ℂ κ).ExteriorAlgebra⟩
  have := Module.Finite.of_basis b
  let E := LinearEquiv.ofBijective T ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card])).2 onto, onto⟩
  exact ⟨E.symm, E.symm_apply_eq.2 one.symm, fun v w => E.symm_apply_eq.2 ((step _ _).trans (congrArg _ (E.apply_symm_apply w))).symm⟩

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem exists_factor {U A : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup A] [Module ℝ A] (s : W →ₗ[ℝ] U) (c : W →ₗ[ℝ] A)
    (h : ∀ f, s f = 0 → c f = 0) : ∃ γ : U →ₗ[ℝ] A, ∀ f, γ (s f) = c f := by
  obtain ⟨g, e⟩ := ((LinearMap.ker s).liftQ s le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  exact ⟨(LinearMap.ker s).liftQ c h ∘ₗ g, fun f => congrArg ((LinearMap.ker s).liftQ c h) (LinearMap.congr_fun e (Submodule.Quotient.mk f))⟩

theorem exists_complex {U A : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [AddCommGroup A] [Module ℂ A]
    [Module ℝ A] [IsScalarTower ℝ ℂ A] (s : W →ₗ[ℝ] U) (c : W →ₗ[ℝ] A) (h : ∀ f g, s f + I • s g = 0 → c f = 0) :
    ∃ β : U →ₗ[ℂ] A, ∀ f, β (s f) = c f := by
  obtain ⟨γ, e⟩ := exists_factor (s.coprod (I • s)) (c ∘ₗ .fst ℝ W W) fun p => h p.1 p.2
  have k {M : Type _} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M] (r : ℝ) (u : M) : (r : ℂ) • u = r • u :=
    algebraMap_smul ℂ r u
  have t (a b : ℝ) (u : U) : γ ((a + b * I) • u) = (a : ℂ) • γ u + (b : ℂ) • γ (I • u) := by
    rw [add_smul, mul_smul, k, k, map_add, map_smul, map_smul, ← algebraMap_smul ℂ a, ← algebraMap_smul ℂ b]; rfl
  refine ⟨⟨⟨fun u => γ u - I • γ (I • u), fun u v => by simp only [smul_add, map_add]; abel⟩, fun z u => ?_⟩, fun f => ?_⟩
  · have p := t z.re z.im u
    have q := t (-z.im) z.re u
    rw [re_add_im] at p
    rw [show ((-z.im : ℝ) + z.re * I : ℂ) = I * z by apply Complex.ext <;> simp, mul_smul] at q
    simp only [p, q, RingHom.id_apply]
    match_scalars <;> apply Complex.ext <;> simp
  · have p := e (f, 0)
    have q := e (0, f)
    simp at p q
    simp [p, q]

variable (κ W) in
structure Symbols where
  (d₁ d₂ : W →ₗ[ℝ] κ → ℂ)
  hess : W →ₗ[ℝ] κ → κ → ℂ
  V : Submodule ℂ (κ → ℂ)
  phase : Phase (κ → ℂ)
  e_mem : phase.e ∈ V
  f_mem : phase.f ∈ V
  d₁_mem (h) : d₁ h ∈ V
  d₂_mem (h) : d₂ h ∈ V
  hess_mem (h a) : hess h a ∈ V
  skew (h a b) : hess h b a = -hess h a b
  plane (h) : phase.l (d₁ h) + phase.m (d₂ h) = 0
  onto : ∀ a ∈ V, ∀ b ∈ V, phase.l a + phase.m b = 0 → (a, b) ∈ Submodule.span ℂ (.range fun h => (d₁ h, d₂ h))
  real (f g) : d₁ f + I • d₁ g = 0 → d₂ f + I • d₂ g = 0 → d₁ f = 0
  real_hess (f g) : hess f + I • hess g = 0 → hess f = 0

namespace Symbols

variable (S : Symbols κ W)

def prod (l : List W) : ExteriorFockSpace κ := l.foldr (fun h => by₂ (S.hess h)) exteriorUnit

omit [Fintype κ] [DecidableEq κ] in
theorem exists_pair {p} (h : p ∈ Submodule.span ℂ (.range fun h => (S.d₁ h, S.d₂ h))) :
    ∃ f g, p.1 = S.d₁ f + I • S.d₁ g ∧ p.2 = S.d₂ f + I • S.d₂ g := by
  induction h using Submodule.closure_induction with
  | zero => exact ⟨0, 0, by simp⟩
  | add p q _ _ h k =>
    obtain ⟨⟨f, g, a, b⟩, f', g', c, d⟩ := And.intro h k
    exact ⟨f + f', g + g', by simp [a, c]; abel, by simp [b, d]; abel⟩
  | smul_mem c _ h =>
    obtain ⟨h, rfl⟩ := h
    refine ⟨c.re • h, c.im • h, ?_, ?_⟩ <;> ext a <;> apply Complex.ext <;> simp [sub_eq_add_neg]

attribute [-instance] Module.complexToReal Algebra.complexToReal

structure Maps {A : Type*} [CommRing A] [Algebra ℂ A] (cl L : W → A) where
  B : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) →ₗ[ℂ] A
  (L₁ L₂ : (κ → ℂ) →ₗ[ℂ] A)
  (Φ Ψ₁ Ψ₂ : ExteriorFockSpace κ →ₗ[ℂ] A)
  two (a b w) : Φ (by₁ a (by₁ b w)) = B a b * Φ w
  odd₁ : ∀ a ∈ S.V, S.phase.l a = 0 → ∀ w, Ψ₁ (by₁ a w) = L₁ a * Φ w
  odd₂ : ∀ a ∈ S.V, S.phase.m a = 0 → ∀ w, Ψ₂ (by₁ a w) = L₂ a * Φ w
  pair (q) : ∀ a ∈ S.V, ∀ b ∈ S.V, S.hess q = cross a b → B a b = cl q
  line (h) : L₁ (S.d₁ h) + L₂ (S.d₂ h) = L h
  even (l) : Φ (S.prod l) = (l.map cl).prod
  odd (l) : l ≠ [] → ∀ h, Ψ₁ (by₁ (S.d₁ h) (S.prod l)) + Ψ₂ (by₁ (S.d₂ h) (S.prod l)) = L h * (l.map cl).prod

theorem nonempty_maps {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra ℝ A] [IsScalarTower ℝ ℂ A] (cl L : W →ₗ[ℝ] A)
    (flat : ∀ h, S.hess h = 0 → cl h = 0) (still : ∀ h, S.d₁ h = 0 → L h = 0)
    (sq : ∀ h, ∃ q, S.hess q = cross (S.d₁ h) (S.d₂ h) ∧ cl q ^ 2 = 0 ∧ L h * cl q = 0) :
    Nonempty (S.Maps cl L) := by
  obtain ⟨β, hβ⟩ := exists_complex S.hess cl fun f g e => flat f (S.real_hess f g e)
  obtain ⟨Λ, hΛ⟩ := exists_complex (S.d₁.prod S.d₂) L fun f g e => still f (S.real f g (congrArg Prod.fst e) (congrArg Prod.snd e))
  obtain ⟨L₁, L₂, hL⟩ : ∃ L₁ L₂ : (κ → ℂ) →ₗ[ℂ] A, ∀ h, L₁ (S.d₁ h) + L₂ (S.d₂ h) = L h :=
    ⟨Λ ∘ₗ .inl .., Λ ∘ₗ .inr .., fun h => by simp [← hΛ, ← map_add]⟩
  obtain ⟨π, mem, fix⟩ : ∃ π : (κ → ℂ) →ₗ[ℂ] κ → ℂ, (∀ v, π v ∈ S.V) ∧ ∀ v ∈ S.V, π v = v := by
    obtain ⟨g, e⟩ := S.V.subtype.exists_leftInverse_of_injective S.V.ker_subtype
    exact ⟨S.V.subtype ∘ₗ g, fun v => (g v).2, fun v m => congrArg Subtype.val (LinearMap.congr_fun e ⟨v, m⟩)⟩
  have rel (h) : β (cross (S.d₁ h) (S.d₂ h)) ^ 2 = 0 ∧ (L₁ (S.d₁ h) + L₂ (S.d₂ h)) * β (cross (S.d₁ h) (S.d₂ h)) = 0 := by
    obtain ⟨q, e, k⟩ := sq h
    rwa [← e, hβ, hL]
  have all (a b) (h : S.phase.l (π a) + S.phase.m (π b) = 0) :
      β (cross (π a) (π b)) ^ 2 = 0 ∧ (L₁ (π a) + L₂ (π b)) * β (cross (π a) (π b)) = 0 := by
    obtain ⟨f, g, (p : π a = _), (q : π b = _)⟩ := S.exists_pair (S.onto _ (mem a) _ (mem b) h)
    have r₁ := rel (f + g); have r₂ := rel (f - g); have r₃ := rel (f + g + g); have r₄ := rel (f - g - g)
    have i : algebraMap ℂ A I ^ 2 = -1 := by rw [← map_pow, I_sq]; simp
    have e : β (cross (π a) (π b)) = β (cross (S.d₁ f) (S.d₂ f)) - β (cross (S.d₁ g) (S.d₂ g)) +
        algebraMap ℂ A I * (β (cross (S.d₁ f) (S.d₂ g)) + β (cross (S.d₁ g) (S.d₂ f))) := by
      simp only [p, q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      simp only [Algebra.smul_def]
      linear_combination β (cross (S.d₁ g) (S.d₂ g)) * i
    rw [e, p, q]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply] at r₁ r₂ r₃ r₄ ⊢
    simp only [Algebra.smul_def]
    generalize algebraMap ℂ A I = j at i
    refine ⟨cancel_nat 12 ?_, cancel_nat 2 ?_⟩
    · linear_combination 24 * ((rel f).1 + (rel g).1) - 6 * (r₁.1 + r₂.1) + j * (10 * (r₁.1 - r₂.1) - 2 * (r₃.1 - r₄.1)) +
        12 * (β (cross (S.d₁ f) (S.d₂ g)) + β (cross (S.d₁ g) (S.d₂ f))) ^ 2 * i
    · linear_combination 4 * (rel f).2 - r₁.2 - r₂.2 + j * (r₁.2 - r₂.2 - 4 * (rel g).2) +
        2 * (L₁ (S.d₁ g) + L₂ (S.d₂ g)) * (β (cross (S.d₁ f) (S.d₂ g)) + β (cross (S.d₁ g) (S.d₂ f))) * i
  let P : Phase (κ → ℂ) := ⟨S.phase.l ∘ₗ π, S.phase.m ∘ₗ π, S.phase.e, S.phase.f, by simp [fix _ S.e_mem, S.phase.le],
    by simp [fix _ S.e_mem, S.phase.me], by simp [fix _ S.f_mem, S.phase.lf], by simp [fix _ S.f_mem, S.phase.mf]⟩
  let B := (cross.compl₁₂ π π).compr₂ β
  obtain ⟨Φ, Ψ₁, Ψ₂, one, e₁, e₂, two, three⟩ := P.exists_maps B (fun a => by
    show β _ = 0
    convert β.map_zero; ext; simp [cross, mul_comm]) (L₁ ∘ₗ π) (L₂ ∘ₗ π) (fun a b h => (all a b h).1) fun a b h => (all a b h).2
  have hess (h) : ∑ a, ∑ b, (2⁻¹ * S.hess h a b) • B (Pi.single a 1) (Pi.single b 1) = cl h := by
    have row (a j) : ∑ b, S.hess h a b * π (Pi.single b 1) j = S.hess h a j := by
      conv_rhs => rw [← fix _ (S.hess_mem h a), ← (Pi.basisFun ℂ κ).sum_repr (S.hess h a)]
      simp only [map_sum, map_smul]; simp
    have both (i j) : ∑ a, ∑ b, S.hess h a b * (π (Pi.single a 1) i * π (Pi.single b 1) j) = S.hess h i j := by
      simp only [mul_left_comm (S.hess h _ _), ← Finset.mul_sum, row]
      simp only [S.skew h j, neg_mul, Finset.sum_neg_distrib, mul_comm (π _ i), row]
    simp only [← hβ, B, LinearMap.compr₂_apply, ← β.map_smul, ← map_sum]
    congr 1; ext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    simp only [cross, LinearMap.compl₁₂_apply, LinearMap.mk₂_apply, mul_sub (S.hess h _ _), Finset.sum_sub_distrib, both, S.skew h i j]
    ring
  obtain ⟨J, vac, step⟩ := exists_exterior κ
  have step₂ (M w) : J (by₂ M w) = ∑ a, ∑ b, (2⁻¹ * M a b) • (ι ℂ (Pi.single a 1) * (ι ℂ (Pi.single b 1) * J w)) := by
    simp [← step, by₂, by₁]
  have even (l : List W) : Φ (J (S.prod l)) = (l.map cl).prod := by
    induction l with
    | nil => exact (congrArg Φ vac).trans one
    | cons h l ih =>
      show Φ (J (by₂ _ (S.prod l))) = cl h * (l.map cl).prod
      simp only [step₂, map_sum, map_smul, two, ih, ← hess h, Finset.sum_mul, smul_mul_assoc]
  refine ⟨B, L₁ ∘ₗ π, L₂ ∘ₗ π, Φ ∘ₗ J, Ψ₁ ∘ₗ J, Ψ₂ ∘ₗ J, by simp [step, two],
    fun a m z w => (congrArg Ψ₁ (step a w)).trans (e₁ a (by simpa [P, fix a m]) _),
    fun a m z w => (congrArg Ψ₂ (step a w)).trans (e₂ a (by simpa [P, fix a m]) _),
    fun q a m b n e => by simp [B, fix a m, fix b n, ← e, hβ], fun h => by simp [fix _ (S.d₁_mem h), fix _ (S.d₂_mem h), hL], even, fun l ne f => ?_⟩
  obtain ⟨h, l, rfl⟩ := List.exists_cons_of_ne_nil ne
  have t := three (S.d₁ f) (S.d₂ f) (by simp [P, fix _ (S.d₁_mem f), fix _ (S.d₂_mem f), S.plane])
  simp only [LinearMap.comp_apply, fix _ (S.d₁_mem f), fix _ (S.d₂_mem f), hL] at t
  show Ψ₁ (J (by₁ _ (by₂ _ (S.prod l)))) + Ψ₂ (J (by₁ _ (by₂ _ (S.prod l)))) = L f * (cl h * (l.map cl).prod)
  rw [step, step, step₂]
  simp only [← hess h, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul, ← Finset.sum_add_distrib,
    ← smul_add, t, even]

end Symbols

end FormsAsCovers.Infinity.Norm
