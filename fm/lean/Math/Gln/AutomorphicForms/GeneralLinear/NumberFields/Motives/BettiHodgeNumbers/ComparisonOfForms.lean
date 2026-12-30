import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Steps
import Mathlib.Analysis.Real.Pi.Irrational

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers.Iso
open Arakelov Arakelov.Hodge ComplexConjugate Filter Topology GaussianVarieties Finset Arakelov.Statement
open Ext (ι pair)
open scoped ContDiff
variable {X : Factor} {n : ℕ}

theorem exists_form {β : Ambient X.blocks} (b : Basic β) (m) : ∃ α : DiffForm X m, IsForm α ∧
    ∀ x v (t : Tangent x v), extDeriv α x v = (tangent_iff.1 t).value (res (Hodge.d β)) := by
  obtain ⟨χ, smooth, inv, one, zero⟩ := exists_cutoff isOpen_setOfPred_eventually_nhds fun _ => b.near
  let L := (ContinuousAlternatingMap.compContinuousLinearMapCLM up.toContinuousLinearMap).comp ((toAlt (E := AmbientAffineSpace X.blocks) m).toContinuousLinearMap.restrictScalars ℝ)
  obtain ⟨α, e⟩ : ∃ α : DiffForm X m, α = fun x => χ (up x) • L (β (up x)) := ⟨_, rfl⟩
  have val (x v) : α x v = χ (up x) • pair (.ofFn (up ∘ v)) (β (up x)) := by simp [e, L]
  have basic (x) (t : ℂ) (n : t ≠ 0) (c : _ → ℂ) (v) : α (t • x) (fun i => t • v i + c i • x) = α x v := by
    rw [val, val, ← b.invariant (t := fun _ => t) (fun _ => n) (fun i _ => c i / t) (x := up x) (v := up ∘ v), ← inv (fun _ => t) (up x) fun _ => n]
    refine congrArg (fun v => _ • pair (.ofFn v) _) (funext₂ fun i s => ?_)
    change t * v i s.2 + c i * x s.2 = t * (v i s.2 + c i / t * x s.2); field_simp
  have form : IsForm α := ⟨fun x n => ContDiffAt.contDiffWithinAt (by
    obtain ⟨t, nt, u⟩ := exists_unit (up_opens.2 n)
    have : ContDiffAt ℝ ∞ α (t () • x) := by
      by_cases m : ∀ᶠ y in 𝓝 (up (t () • x)), ContDiffAt ℝ ∞ β y
      · exact e ▸ ((smooth _ (up_opens.2 (smul_ne_zero (nt ()) n))).smul (L.contDiff.comp_contDiffAt _ m.self_of_nhds)).comp _ up.contDiff.contDiffAt
      · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (((up.continuous.tendsto _).eventually (zero _ m u)).mono fun y z => by ext; simp [val, z])
    exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM (t () • .id ℝ _)).contDiff.comp_contDiffAt x (this.comp x (by fun_prop))).congr_of_eventuallyEq
      (.of_forall fun y => by ext v; simpa using! (basic y _ (nt ()) 0 v).symm)), fun x _ => basic x⟩
  have near {x} (m : up x ∈ locus X.blocks) : ∀ᶠ y in 𝓝 x, ∀ v, pair (.ofFn (up ∘ v)) (β (up y)) = α y v :=
    ((up.continuous.tendsto _).eventually (one _ m)).mono fun y z => by simp [val, z]
  refine ⟨α, form, fun x v t => ?_⟩
  have s := tangent_iff.1 t
  rw [← extDeriv_eq (form.1.contDiffAt (isOpen_compl_singleton.mem_nhds t.1)).diff (b.smooth s.1).diff (near s.1), ← s.value_res]

variable (tan : ∀ n x (v : Fin n → X.Var → ℂ), Tangent x v ↔ DeRham.Tangent (KahlerHodge.cone X) x v)
include tan

theorem null_iff {α : DiffForm X n} : DeRham.IsZeroOnTangents (KahlerHodge.cone X) α ↔ ∀ x v, Tangent x v → α x v = 0 := by simp only [DeRham.IsZeroOnTangents, tan]

theorem pure_iff {p q} {α : DiffForm X n} : DeRham.IsClosedOfBidegree (KahlerHodge.cone X) p q α ↔ IsPure p q α := by
  simp only [DeRham.IsClosedOfBidegree, DeRham.Closed, IsPure, tan, and_assoc, DeRham.IsZeroOnTangents]; rfl

theorem closed_of {α : DiffForm X n} {β} (c : DeRham.Closed (KahlerHodge.cone X) α) (s : Same α β) : res β ∈ closed X.blocks :=
  ⟨β, ⟨s.1, (s.d c.1).unique agrees_zero ((null_iff tan).1 c.2)⟩, rfl⟩

theorem exact_iff {α : DiffForm X n} {a} (s : Agrees α a) : a ∈ Hodge.exact X.blocks ↔ DeRham.Exact (KahlerHodge.cone X) α := by
  cases n with
  | zero =>
    refine ⟨fun ⟨γ, _, e⟩ => (null_iff tan).2 fun x v t => ?_, fun h => s.unique agrees_zero ((null_iff tan).1 h) ▸ zero_mem _⟩
    rw [← s.2 t, ← e]
    simp [Hodge.d]
  | succ m =>
    refine ⟨fun ⟨γ, b, e⟩ => ?_, fun ⟨δ, f, h⟩ => ?_⟩
    · obtain ⟨δ, f, v⟩ := exists_form b m
      exact ⟨δ, f, (null_iff tan).2 fun x w t => by simp [v x w t, e, s.2 t]⟩
    · obtain ⟨γ, r⟩ := exists_same (α := δ) f
      exact ⟨γ, r.1, (r.d f).unique s fun x v t => (sub_eq_zero.1 (by simpa using (null_iff tan).1 h x v t)).symm⟩

omit tan

theorem exists_parts {S : Blocks} {a : Form S} (h : a ∈ Submodule.span ℂ {b | b ∈ closed S ∧ ∃ p q, p + q = n ∧ b ∈ type S p q}) :
    ∃ c : ℕ → Form S, (∀ p, Pure p (n - p) (c p)) ∧ a = ∑ p ∈ range (n + 1), c p := by
  induction h using Submodule.span_induction with
  | mem b h =>
    obtain ⟨c, p, q, rfl, t⟩ := h
    refine ⟨Pi.single p b, fun r => ?_, by simp [Pi.single_apply]⟩
    by_cases e : r = p
    · subst e; simpa using ⟨c, t⟩
    · rw [Pi.single_eq_of_ne e]; exact ⟨zero_mem _, zero_mem _⟩
  | zero => exact ⟨0, fun _ => ⟨zero_mem _, zero_mem _⟩, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨c, k, rfl⟩ := a
    obtain ⟨c', l, rfl⟩ := b
    exact ⟨c + c', fun p => ⟨add_mem (k p).1 (l p).1, add_mem (k p).2 (l p).2⟩, by simp [sum_add_distrib]⟩
  | smul t _ _ a =>
    obtain ⟨c, k, rfl⟩ := a
    exact ⟨t • c, fun p => ⟨Subalgebra.smul_mem _ (k p).1 _, Submodule.smul_mem _ _ (k p).2⟩, by simp [smul_sum]⟩

theorem eq_zero_of_types {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ℂˣ → Module.End ℂ V) (y : ℕ → V)
    (h : ∀ p z, A z (y p) = (z.val ^ p * conj z.val ^ (n - p)) • y p) (s : ∑ p ∈ range (n + 1), y p = 0) : ∀ p ∈ range (n + 1), y p = 0 := by
  let z : ℂˣ := .mk0 (Complex.exp Complex.I) (Complex.exp_ne_zero _)
  let μ (p : ℕ) : ℂ := Complex.exp ((2 * p - n) * Complex.I)
  have inj : Function.Injective μ := fun p q e => by
    obtain ⟨k, e⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have e : ((p : ℝ) - q) = k * Real.pi := by have := congrArg Complex.im e; simp at this; linarith
    by_contra ne
    have : k ≠ 0 := by rintro rfl; exact ne (by simpa [sub_eq_zero] using e)
    exact (irrational_pi.intCast_mul this).ne_int (p - q) (by push_cast; exact e.symm)
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 ((A z).eigenspaces_iSupIndep.comp inj) _ y (fun p m => ?_) s
  refine Module.End.mem_eigenspace_iff.2 ((h p z).trans (congrArg (· • _) ?_))
  simp only [z, μ, Units.val_mk0, ← Complex.exp_conj, Complex.conj_I, ← Complex.exp_nat_mul, ← Complex.exp_add]
  rw [Nat.cast_sub (by simpa [Nat.lt_succ_iff] using m)]; congr 1; ring

section
open GaussianVarieties.Weil MvPolynomial Matrix
variable [Algebra Qbar ℂ] {M : Matrix X.Var X.Var Qbar} {f : obj X ⟶ obj X}

def linMap (M : Matrix X.Var X.Var ℂ) : AmbientAffineSpace X.blocks →L[ℝ] AmbientAffineSpace X.blocks := up.toContinuousLinearMap ∘L DeRham.lin M ∘L up.symm.toContinuousLinearMap

def arrow (l : VarietiesAutomorphy.IsLin (obj X).e M f.map) : Arrow (obj X) (obj X) := ⟨f, linMap (M.map (algebraMap Qbar ℂ)), fun ⟨i, a⟩ =>
  ⟨∑ b, M a b • MvPolynomial.X ⟨i, b⟩, by
    rw [l.deg, AddEquiv.symm_apply_apply]
    exact sum_mem fun b _ => Submodule.smul_mem _ _ (isWeightedHomogeneous_X ..),
   by rw [map_sum]; simp only [map_smul]; exact (l.val i a).symm,
   fun x => by simp only [map_sum, aeval_X, Algebra.smul_def, map_mul, AlgHom.commutes]; rfl⟩⟩

theorem agrees_pull (l : VarietiesAutomorphy.IsLin (obj X).e M f.map) {α : DiffForm X n} {β} (s : Same α β) :
    Agrees (DeRham.pb (DeRham.lin (M.map (algebraMap Qbar ℂ))) α) ((arrow l).pull (res β)) := by
  refine ⟨by rw [mem_ofDegree, Arrow.pull, IsMap.scale_pull, id, mem_ofDegree.1 s.agrees.1, map_smul], fun {x v} t => ?_⟩
  have m := ((arrow l).isMap.maps _ (tangent_iff.1 t).1).1
  have nz : DeRham.lin (M.map (algebraMap Qbar ℂ)) x ≠ 0 := up_opens.1 m.1
  refine .trans ?_ (s.3 _ nz _)
  rw [Arrow.pull, IsMap.pull_res, Tangents.value_res, Hodge.pull_apply, Ext.pair_map, List.map_ofFn]
  change pair (.ofFn (fderiv ℝ (linMap _) _ ∘ _)) _ = _
  rw [ContinuousLinearMap.fderiv]
  rfl
end

end GeneralLinearForms.Link.BettiHodgeNumbers.Iso
