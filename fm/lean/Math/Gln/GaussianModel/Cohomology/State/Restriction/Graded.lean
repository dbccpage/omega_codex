import Gln.GaussianModel.Cohomology.State.Restriction.Resolutions
import Gln.GaussianModel.Cohomology.Window.Test
import Gln.GaussianModel.Cohomology.Rank.RealDimension
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Data.Sym.Card

noncomputable section
namespace GaussianCohomology.State.Restrict
open Angles MvPolynomial TensorProduct Function Matrix Module
variable {k R : Type} [Field k] [Ring R] [Algebra k R] {r D n : ℕ} {s t L : ℤ}

variable (k r) in
abbrev Poly := MvPolynomial (Fin (r + 1)) k

variable (k r) in
abbrev forms : ℤ → Submodule k (Poly k r) := weightedHomogeneousSubmodule k fun _ => (1 : ℤ)

theorem weight_eq (d : Fin (r + 1) →₀ ℕ) : d.weight (fun _ => (1 : ℤ)) = (d.weight 1 : ℕ) := by simp [Finsupp.weight_apply]

theorem forms_nat (d : ℕ) : forms k r d = homogeneousSubmodule _ k d := by
  ext; simp only [mem_weightedHomogeneousSubmodule, mem_homogeneousSubmodule, IsHomogeneous, IsWeightedHomogeneous, weight_eq, Nat.cast_inj]

theorem forms_neg (h : t < 0) : forms k r t = ⊥ :=
  eq_bot_iff.2 fun p m => MvPolynomial.ext _ _ fun d => by_contra fun c => by have := m c; rw [weight_eq] at this; omega

theorem finrank_forms (d : ℕ) : finrank k (forms k r d) = (r + d).choose r := by
  rw [forms_nat, homogeneousSubmodule_eq_finsupp_supported]
  refine (finrank_eq_nat_card_basis (basisRestrictSupport k _)).trans ((Nat.card_congr (Sym.equivNatSum _ d).symm).trans ?_)
  simpa [Sym.card_sym_eq_choose] using Nat.choose_symm_add.symm

instance : Module.Finite k (forms k r t) := by
  obtain h | h := lt_or_ge t 0
  · rw [forms_neg h]; infer_instance
  · lift t to ℕ using h
    exact finite_of_finrank_pos (by rw [finrank_forms]; exact Nat.choose_pos (by omega))

structure Grading (Z : WindowAlgebraModule k R (Poly k r)) where
  deg : ℤ → Submodule R Z
  [finite (t : ℤ) : Module.Finite R (deg t)]
  act_mem {p z} {s d t : ℤ} : p ∈ forms k r d → z ∈ deg s → s + d = t → Z.act p z ∈ deg t

namespace Grading
attribute [instance] finite
variable {Y Z : WindowAlgebraModule k R (Poly k r)} (f : Grading Y) (g : Grading Z) (F : Resolution k r D) {π : Y →ₗ[R] Z}

def Chain (t : ℤ) (u : F.ι n → Z) : Prop := ∀ a, u a ∈ g.deg (t + F.twist a)

def Bounds (t : ℤ) (u : F.ι n → Z) : Prop := ∃ w, g.Chain F t w ∧ Z.mat (F.d n) w = u

def Exact (n : ℕ) (t : ℤ) : Prop := ∀ u, g.Chain F t u → Z.mat (F.d n) u = 0 → g.Bounds F t u

structure Covers (π : Y →ₗ[R] Z) (L : ℤ) : Prop where
  hom : Y.IsHom Z π
  map {t : ℤ} : t ≤ L → (f.deg t).map π = g.deg t

def ker [RegularRing R] [Projective R Z] (h : Y.IsHom Z π) : Grading Y where
  deg t := f.deg t ⊓ π.ker
  finite t := by rw [← Submodule.map_comap_subtype, ← LinearMap.ker_comp]; infer_instance
  act_mem p z e := ⟨f.act_mem p z.1 e, h.ker _ _ z.2⟩

variable {f g F}

theorem Chain.mat {u} (h : g.Chain F t u) : g.Chain F t (Z.mat (F.d n) u) := fun b => by
  rw [Z.mat_apply]; exact sum_mem fun a _ => g.act_mem (F.homogeneous n a b) (h a) (by ring)

theorem exact_of_bot (h : ∀ a : F.ι (n + 1), g.deg (t + F.twist a) = ⊥) : g.Exact F n t := fun u c _ =>
  ⟨0, fun _ => zero_mem _, funext fun a => by simpa [h, eq_comm] using c a⟩

namespace Covers
variable (c : f.Covers g π L) (l : t + D ≤ L)
include c l

theorem lift {u : F.ι n → Z} (h : g.Chain F t u) : ∃ y, f.Chain F t y ∧ (fun a => π (y a)) = u := by
  choose y m e using fun a => (c.map (by have := F.twist_le a; omega)).ge (h a)
  exact ⟨y, m, funext e⟩

variable [RegularRing R] [Projective R Z]

theorem bounds {u : F.ι n → Y} (h : f.Bounds F t u) (z : ∀ a, π (u a) = 0) (e : g.Exact F n t) : (f.ker c.hom).Bounds F t u := by
  obtain ⟨w, m, rfl⟩ := h
  obtain ⟨x, h, q⟩ := e (fun a => π (w a)) (fun a => (c.map (by have := F.twist_le a; omega)).le ⟨_, m a, rfl⟩) (by ext; simp [← c.hom.mat, z])
  obtain ⟨y, h', rfl⟩ := c.lift l h
  exact ⟨w - Y.mat (F.d _) y, fun a => ⟨sub_mem (m a) (h'.mat a), by simp [c.hom.mat, q]⟩, by simp [Y.mat_mat, F.sq]⟩

theorem exact (a : f.Exact F n t) (b : g.Exact F (n + 1) t) : (f.ker c.hom).Exact F n t := fun u m z =>
  c.bounds l (a u (fun i => (m i).1) z) (fun i => (m i).2) b

end Covers
end Grading

variable (U : Type) [AddCommGroup U] [Module R U] [Module k U] [IsScalarTower k R U]

section
variable (M : Type) [AddCommGroup M] [Module k M] [Module.Finite k M]

variable (k R) in
def copies : U ⊗[k] M ≃ₗ[R] (Fin (finrank k M) → U) :=
  (AlgebraTensorModule.congr (.refl R U) (finBasis k M).repr).trans ((finsuppScalarRight k R U _).trans (Finsupp.linearEquivFunOnFinite ..))

scoped instance instFiniteTensorProduct [Module.Finite R U] : Module.Finite R (U ⊗[k] M) := .equiv (copies k R U M).symm

theorem rdim_tensor_eq_mul_finrank [Norm R] [Neumann R] [Module.Finite R U] : rdim R (U ⊗[k] M) = rdim R U * finrank k M := by
  simp [realModuleDim_congr (copies k R U M), mul_comm]

end

variable (k R r) in
abbrev free : WindowAlgebraModule k R (Poly k r) where
  carrier := U ⊗[k] Poly k r
  act := AlgebraTensorModule.lTensor R U ∘ₗ LinearMap.mul k _
  act_one z := z.inductionOn (by simp) fun _ _ a b => by rw [map_add, a, b]
  act_mul _ _ z := z.inductionOn (by simp [mul_assoc, mul_left_comm]) fun _ _ a b => by simp only [map_add, a, b]

variable [Module.Finite R U] {m : ℤ}

variable (k R r) in
def freeDeg (m : ℤ) : Grading (free k R r U) where
  deg t := (AlgebraTensorModule.lTensor R U (forms k r (t - m)).subtype).range
  act_mem := by
    rintro p _ s d _ h ⟨z, rfl⟩ rfl
    exact z.inductionOn (fun u q => ⟨u ⊗ₜ ⟨p * q, by rw [add_sub_right_comm, mul_comm]; exact IsWeightedHomogeneous.mul q.2 h⟩, rfl⟩)
      fun _ _ a b => by simp only [map_add]; exact add_mem a b

variable {U}

theorem tmul_mem (u : U) {p} (h : p ∈ forms k r (t - m)) : u ⊗ₜ p ∈ (freeDeg k R r U m).deg t := ⟨u ⊗ₜ ⟨p, h⟩, rfl⟩

@[elab_as_elim] theorem free_induction {P : U ⊗[k] Poly k r → Prop} {z} (h : z ∈ (freeDeg k R r U m).deg t)
    (tmul : ∀ u, ∀ p ∈ forms k r (t - m), P (u ⊗ₜ p)) (add : ∀ x y, P x → P y → P (x + y)) : P z := by
  obtain ⟨z, rfl⟩ := h
  exact z.inductionOn (fun u p => tmul u p p.2) fun _ _ a b => by rw [map_add]; exact add _ _ a b

def slice (φ : Dual k U) : U ⊗[k] Poly k r →ₗ[k] Poly k r := TensorProduct.lift (LinearMap.lsmul k _ ∘ₗ φ)

@[simp] theorem slice_tmul (φ : Dual k U) (u) (p : Poly k r) : slice φ (u ⊗ₜ p) = φ u • p := rfl

theorem slice_mem (φ : Dual k U) {z} (h : z ∈ (freeDeg k R r U m).deg t) : slice φ z ∈ forms k r (t - m) :=
  free_induction h (fun _ _ => Submodule.smul_mem _ _) fun _ _ a b => by rw [map_add]; exact add_mem a b

theorem eventually_slice {ι : Type} (β : Basis ι k U) (z : U ⊗[k] Poly k r) : ∀ᶠ s in .atTop, ∑ i ∈ s, β i ⊗ₜ slice (β.coord i) z = z := by
  refine z.inductionOn (fun u p => (Filter.eventually_ge_atTop (β.repr u).support).mono fun s l => ?_) fun _ _ a b => ?_
  · simp only [slice_tmul, ← smul_tmul, ← sum_tmul]
    exact congrArg (· ⊗ₜ[k] p) (((β.repr u).sum_of_support_subset l (fun i c => c • β i) (by simp)).symm.trans (β.linearCombination_repr u))
  · filter_upwards [a, b] with s a b; simp [tmul_add, Finset.sum_add_distrib, a, b]

variable {F : Resolution k r D}

theorem free_bounds {u} (c : (freeDeg k R r U m).Chain F t u) (h : ∀ φ, ∃ w, w ᵥ* F.d n = fun b => slice φ (u b)) : (freeDeg k R r U m).Bounds F t u := by
  let β := Basis.ofVectorSpace k U
  let _ := weightedGradedAlgebra k fun _ : Fin (r + 1) => (1 : ℤ)
  obtain ⟨s, e⟩ := (Filter.eventually_all.2 fun b => eventually_slice β (u b)).exists
  choose w h using h
  refine ⟨∑ i ∈ s, fun a => β i ⊗ₜ (DirectSum.decompose (forms k r) (w (β.coord i) a) (t + F.twist a - m)).1, fun a => ?_, funext fun b => ?_⟩
  · rw [Finset.sum_apply]; exact sum_mem fun i _ => tmul_mem _ (Subtype.prop _)
  · rw [← e b, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← DirectSum.decompose_of_mem_same (forms k r) (slice_mem _ (c b)), ← congrFun (h _) b, WindowAlgebraModule.mat_apply, ← GradedRing.proj_apply, vecMul, dotProduct, map_sum, tmul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show t + F.twist b - m = t + F.twist a - m + (F.twist b - F.twist a) by ring, GradedRing.proj_apply,
      DirectSum.coe_decompose_mul_add_of_right_mem (forms k r) (F.homogeneous n a b), mul_comm]; rfl

theorem free_exact (h : ∀ u, (∀ a, u a ∈ forms k r (t + F.twist a - m)) → u ᵥ* F.d n = 0 → ∃ w, w ᵥ* F.d (n + 1) = u) : (freeDeg k R r U m).Exact F n t := by
  refine fun u c z => free_bounds c fun φ => h _ (fun a => slice_mem φ (c a)) (funext fun b => ?_)
  have (p) (z : U ⊗[k] Poly k r) : slice φ ((free k R r U).act p z) = slice φ z * p := z.inductionOn (by simp [mul_comm p]) fun _ _ a b => by simp only [map_add, a, b, add_mul]
  simpa only [WindowAlgebraModule.mat_apply, map_sum, this, Pi.zero_apply, map_zero, vecMul, dotProduct] using congr(slice φ ($z b))

end GaussianCohomology.State.Restrict
