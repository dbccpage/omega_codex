import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.FubiniStudyValues
import Gln.GaussianModel.Arakelov.Statement.Hodge
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace Arakelov.Hodge
open ComplexConjugate Filter Topology GaussianVarieties Finset Arakelov.Statement
open Ext (ι pair)
open scoped ContDiff
variable {X : Factor} {m n : ℕ} {α : DiffForm X n} {β : Ambient X.blocks} {a b : Form X.blocks} {x : X.Var → ℂ}

def up : (X.Var → ℂ) ≃L[ℝ] AmbientAffineSpace X.blocks := LinearEquiv.toContinuousLinearEquiv
  { toFun x s := x s.2, invFun x j := x ⟨(), j⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }

theorem up_opens : up x ∈ opens _ ↔ x ≠ 0 := Unique.forall_iff.trans Function.ne_iff.symm

theorem up_tangent {v} : up x ∈ locus X.blocks ∧ up v ∈ tangent _ (up x) ↔ x ≠ 0 ∧ ∀ f ∈ X.eqs, f.aeval x = 0 ∧ along f x v = 0 :=
  mem_tangent.trans (up_opens.and Unique.forall_iff)

theorem up_locus : up x ∈ locus X.blocks ↔ x ≠ 0 ∧ ∀ f ∈ X.eqs, f.aeval x = 0 := by simpa [tangent, along] using up_tangent (x := x) (v := 0)

theorem tangent_iff {v : Fin n → _} : Tangent x v ↔ Tangents (up x) (up ∘ v) :=
  ⟨fun h => ⟨up_locus.2 ⟨h.1, fun f m => (h.2 f m).1⟩, fun i => (up_tangent.2 ⟨h.1, fun f m => (h.2 f m).imp_right (· i)⟩).2⟩,
    fun h => (up_locus.1 h.1).imp_right fun z f m => ⟨z f m, fun i => ((up_tangent.1 ⟨h.1, h.2 i⟩).2 f m).2⟩⟩

structure Agrees (α : DiffForm X n) (a : Form X.blocks) : Prop where
  degree : a ∈ ofDegree _ n
  value {x v} (t : Tangent x v) : (tangent_iff.1 t).value a = α x v

theorem Agrees.unique {α' : DiffForm X n} (h : Agrees α a) (k : Agrees α' b) (e : ∀ x v, Tangent x v → α x v = α' x v) : a = b :=
  ext_values h.1 k.1 fun x v t => have t := (tangent_iff (x := up.symm x) (v := up.symm ∘ v)).2 t; (h.2 t).trans ((e _ _ t).trans (k.2 t).symm)

theorem agrees_zero : Agrees (0 : DiffForm X n) 0 := ⟨zero_mem _, by simp⟩

structure Same (α : DiffForm X n) (β : Ambient X.blocks) : Prop where
  basic : Basic β
  degree (y) : β y ∈ degree _ n
  value : ∀ x ≠ 0, ∀ v, pair (.ofFn (up ∘ v)) (β (up x)) = α x v

theorem Same.agrees (h : Same α β) : Agrees α (res β) := ⟨res_ofDegree fun x _ => h.2 x, fun t => h.3 _ t.1 _⟩

theorem smooth_apply {s} (h : ContDiffOn ℝ ∞ α s) (v) : ContDiffOn ℝ ∞ (α · v) s := (ContinuousAlternatingMap.apply ℝ _ ℂ v).contDiff.comp_contDiffOn h

theorem exists_same (h : IsForm α) : ∃ β, Same α β := by
  classical
  induction n with
  | zero =>
    refine ⟨fn fun x => α (up.symm x) 0, .fn ⟨fun x m => (isOpen_opens.eventually_mem m.1).mono fun y m =>
      ((smooth_apply h.1 0).contDiffAt (isOpen_compl_singleton.mem_nhds ((up_opens (x := up.symm y)).1 m))).comp y up.symm.contDiff.contDiffAt, fun {t} n x => ?_⟩,
      fun x => fn_apply (x := x) ▸ Submodule.smul_mem _ _ one_degree, fun x _ v => by simp [fn_apply, Subsingleton.elim v 0]⟩
    change α (t () • up.symm x) 0 = _
    by_cases z : up.symm x = 0
    · rw [z, smul_zero]
    · convert h.2 _ z _ (n ()) 0 0
  | succ n ih =>
    let F := frame X.blocks
    let ξ (k x) := up.symm (F.ξ k (up x))
    have curry : ContDiffOn ℝ ∞ (fun x => (α x).curryLeft) {0}ᶜ := contDiffOn_clm_apply.2 fun v =>
      (IsBoundedLinearMap.contDiff (f := fun f : _ [⋀^Fin (n + 1)]→L[ℝ] ℂ => f.curryLeft v) (IsLinearMap.with_bound ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ‖v‖ fun f =>
        by simpa [mul_comm] using f.curryLeft.le_opNorm v)).comp_contDiffOn h.1
    choose β s using fun k => ih (α := fun x => (α x).curryLeft (ξ k x)) ⟨curry.clm_apply
      (up.symm.contDiff.comp (((F.ξ k).contDiff.restrict_scalars ℝ).comp up.contDiff)).contDiffOn, fun x z t nt c v => by
        refine .trans (congrArg (α (t • x)) (funext (Fin.cases ?_ fun _ => rfl))) (h.2 x z t nt (Fin.cons 0 c) (Fin.cons (ξ k x) v))
        exact (congrArg up.symm ((F.ξ k).map_smul t (up x))).trans (show t • ξ k x = _ by simp)⟩
    refine ⟨(n + 1 : ℂ)⁻¹ • ∑ k, (fun x => ι (fderiv ℝ (fun x => (F.g k x : ℂ)) x)) * β k, .smul (.sum fun k => .mul (.df (F.smooth k)) (s k).1) _,
      fun x => Submodule.smul_mem _ _ (by rw [Finset.sum_apply]; exact sum_mem fun k _ => ι_mul_degree _ ((s k).2 x)), fun x z v => ?_⟩
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, map_smul, map_sum, pair_ι_mul, F.fderiv_eq (up_opens.2 z)]
    rw [sum_comm, sum_eq_card_nsmul (b := α x v)]
    · simp [Nat.cast_add_one_ne_zero]
    intro i _
    obtain ⟨c, e⟩ := F.exists_vertical (up_opens.2 z) (up (v i))
    replace e : ∑ k, fderiv ℝ (F.g k) (up x) (up (v i)) • ξ k x + c () • x = v i := by simpa using! congrArg up.symm e
    rw [← h.2 x z 1 one_ne_zero (i.insertNth (-c ()) 0) v, show (fun j => _) = i.insertNth (∑ k, fderiv ℝ (F.g k) (up x) (up (v i)) • ξ k x) (i.removeNth v) from
      Fin.eq_insertNth_iff.2 ⟨by simpa [← sub_eq_add_neg] using (eq_sub_of_add_eq e).symm, funext (by simp [Fin.removeNth])⟩,
      ContinuousAlternatingMap.map_insertNth, ← ContinuousAlternatingMap.curryLeft_apply_apply, map_sum, ← mul_sum]
    simp [← (s _).3 x z, -ContinuousAlternatingMap.curryLeft_apply_apply]; rfl

theorem extDeriv_eq (d : DifferentiableAt ℝ α x) (s : DifferentiableAt ℝ β (up x)) (e : ∀ᶠ y in 𝓝 x, ∀ v, pair (.ofFn (up ∘ v)) (β (up y)) = α y v) (v) :
    pair (.ofFn (up ∘ v)) (Hodge.d β (up x)) = extDeriv α x v := by
  rw [pair_d s, extDeriv_apply d]
  refine sum_congr rfl fun i _ => ?_
  rw [← EventuallyEq.fderiv_eq (f₁ := (fun y => pair (.ofFn (up ∘ i.removeNth v)) (β y)) ∘ up) (e.mono fun _ h => h (i.removeNth v)), up.comp_right_fderiv]
  simp; rfl

theorem Same.d (h : Same α β) (f : IsForm α) : Agrees (extDeriv α) (res (d β)) := ⟨d_ofDegree h.2 fun _ m => (h.1.smooth m).diff, fun t =>
  extDeriv_eq (f.1.contDiffAt (isOpen_compl_singleton.mem_nhds t.1)).diff (h.1.smooth (tangent_iff.1 t).1).diff ((eventually_ne_nhds t.1).mono h.3) _⟩

theorem Tangents.value_scale {S} {x : AmbientAffineSpace S} {v : Fin n → _} (t : Tangents x v) (z : ℂ) : ∃ s : Tangents x (z • v), ∀ a, t.value (Form.scale z a) = s.value a :=
  ⟨⟨t.1, fun i f m => by simp [t.2 i f m]⟩, res_surjective.forall.2 fun _ => (Ext.pair_map ..).trans (by rw [List.map_ofFn]; rfl)⟩

theorem Agrees.type_iff {p q} (h : Agrees α a) : a ∈ type _ p q ↔ ∀ x v (z : ℂ), Tangent x v → α x (z • v) = z ^ p * conj z ^ q * α x v := by
  have key {x v} (t : Tangent x v) (z : ℂ) : (tangent_iff.1 t).value (Form.scale z a) = α x (z • v) :=
    ((tangent_iff.1 t).value_scale z).elim fun s e => (e a).trans (h.2 (v := z • v) (tangent_iff.2 s))
  refine mem_type.trans ⟨fun e x v z t => by rw [← key t, e, map_smul, h.2 t]; rfl, fun e z => ext_values ?_ (Submodule.smul_mem _ _ h.1) fun x v t => ?_⟩
  · rw [mem_ofDegree, Form.scale_scale, mul_comm, ← Form.scale_scale, mem_ofDegree.1 h.1, map_smul]
  have s := (tangent_iff (x := up.symm x) (v := up.symm ∘ v)).2 t
  exact (key s z).trans ((e _ _ z s).trans ((map_smul t.value ..).trans (congrArg _ (h.2 s))).symm)

theorem Same.pure {p q} (h : Same α β) (k : IsPure p q α) : res β ∈ closed _ ∧ res β ∈ type _ p q :=
  ⟨⟨β, ⟨h.1, (h.d k.2.1).unique agrees_zero k.2.2.1⟩, rfl⟩, h.agrees.type_iff.2 k.2.2.2⟩

theorem exists_cutoff {S : Blocks} {O} (o : IsOpen O) (le : locus S ⊆ O) : ∃ χ : AmbientAffineSpace S → ℝ, (∀ x ∈ opens S, ContDiffAt ℝ ∞ χ x) ∧ (∀ t x, (∀ i, t i ≠ 0) → χ (torus t x) = χ x) ∧
    (∀ x ∈ locus S, χ =ᶠ[𝓝 x] 1) ∧ ∀ x ∉ O, (∀ i, square x i = 1) → χ =ᶠ[𝓝 x] 0 := by
  have := fun i => (S.factor i).finite.fintype
  choose N hom using fun k : Σ i, (S.factor i).eqs => Factor.homogeneous _ k.2.2
  let P (k : Σ i, (S.factor i).eqs) : S.Poly ℂ := k.2.1.aeval fun j => .X ⟨k.1, j⟩
  let ρ (x : AmbientAffineSpace S) := ∑ k, ‖(P k).eval x ^ 2 * (square x k.1 ^ N k)⁻¹‖ ^ 2
  have smooth {x} (m : x ∈ opens S) : ContDiffAt ℝ ∞ ρ x := .sum fun k _ => .norm_sq ℂ (.mul (((contDiff_eval _).restrict_scalars ℝ).pow 2).contDiffAt
    (.inv (by unfold square; fun_prop) (pow_ne_zero _ (square_ne m _))))
  have zero {x} (m : x ∈ opens S) : ρ x = 0 ↔ x ∈ locus S := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).trans <|
    .trans (by simp only [Set.iUnion_subset_iff, Set.image_subset_iff]; simp [square_ne m, P, Set.subset_def, Sigma.forall]) ((and_iff_right m).trans (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval x)))).symm
  have unit {x : AmbientAffineSpace S} (h : ∀ i, square x i = 1) : x ∈ opens S := mem_opens (by simp [h])
  obtain ⟨ε, p, low⟩ := (isCompact_units.diff o).exists_forall_le' (a := 0) (fun x m => (smooth (unit m.1)).continuousAt.continuousWithinAt)
    fun x m => lt_of_le_of_ne' (by positivity) fun z => m.2 (le ((zero (unit m.1)).1 z))
  have s {x} (m : x ∈ opens S) : ContDiffAt ℝ ∞ (fun x => 2 - 3 * (ρ x / ε)) x := by have := smooth m; fun_prop
  refine ⟨fun x => Real.smoothTransition (2 - 3 * (ρ x / ε)), fun x m => Real.smoothTransition.contDiff.comp_contDiffAt x (s m), fun t x n => ?_,
    fun x m => ((s m.1).continuousAt.eventually_const_le (by simp [(zero m.1).2 m])).mono fun _ => Real.smoothTransition.one_of_one_le,
    fun x n m => ((s (unit m)).continuousAt.eventually_le_const (by linarith [(one_le_div p).2 (low x ⟨m, n⟩)])).mono fun _ => Real.smoothTransition.zero_of_nonpos⟩
  suffices ρ (torus t x) = ρ x by simp only [this]
  refine sum_congr rfl fun k _ => congrArg (· ^ 2) ?_
  have := norm_ne_zero_iff.2 (n k.1)
  rw [eval_torus (Blocks.aeval_mem_forms (hom k)), Fintype.prod_eq_single k.1 fun _ n => by simp [n]]
  simp [square, mul_mul_mul_comm (t k.1), ← mul_sum, mul_pow, P]; field_simp

theorem exists_pure {p q} (h : a ∈ closed _) (k : a ∈ type _ p q) : ∃ α : DiffForm X (p + q), IsPure p q α ∧ Agrees α a := by
  obtain ⟨β, ⟨b, c⟩, rfl⟩ := h
  obtain ⟨χ, smooth, inv, one, zero⟩ := exists_cutoff isOpen_setOfPred_eventually_nhds fun _ => b.near
  let L := (ContinuousAlternatingMap.compContinuousLinearMapCLM up.toContinuousLinearMap).comp ((toAlt (E := AmbientAffineSpace X.blocks) (p + q)).toContinuousLinearMap.restrictScalars ℝ)
  obtain ⟨α, e⟩ : ∃ α : DiffForm X (p + q), α = fun x => χ (up x) • L (β (up x)) := ⟨_, rfl⟩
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
  have agrees : Agrees α (res β) := ⟨type_le_ofDegree k, fun t => (near (tangent_iff.1 t).1).self_of_nhds _⟩
  refine ⟨α, ⟨rfl, form, fun x v t => ?_, agrees.type_iff.1 k⟩, agrees⟩
  have s := tangent_iff.1 t
  rw [← extDeriv_eq (form.1.contDiffAt (isOpen_compl_singleton.mem_nhds t.1)).diff (b.smooth s.1).diff (near s.1), ← s.value_res, c, map_zero]

end Arakelov.Hodge
