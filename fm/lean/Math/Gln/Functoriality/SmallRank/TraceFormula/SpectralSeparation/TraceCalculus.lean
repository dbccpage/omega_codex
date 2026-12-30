import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Mathlib.Analysis.Normed.Lp.lpHolder
section
open scoped Topology InnerProductSpace ComplexConjugate
open Filter
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Sep
variable {E F E' F' ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
def Rep (u : ι → F) (w : ι → E) (T : E →L[ℂ] F) : Prop := Summable (fun i => ‖u i‖ ^ 2) ∧
  Summable (fun i => ‖w i‖ ^ 2) ∧ ∀ v, HasSum (fun i => ⟪w i, v⟫_ℂ • u i) (T v)
theorem s_mul {a b : ι → ℝ} (ha : Summable fun i => a i ^ 2) (hb : Summable fun i => b i ^ 2)
    (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i) : Summable fun i => a i * b i :=
  (ha.add hb).of_nonneg_of_le (fun i => mul_nonneg (a0 i) (b0 i)) fun i => by
    nlinarith [sq_nonneg (a i - b i), mul_nonneg (a0 i) (b0 i)]
theorem s_map {u : ι → E} (h : Summable fun i => ‖u i‖ ^ 2) (k : E →L[ℂ] F) : Summable fun i => ‖k (u i)‖ ^ 2 :=
  (h.mul_left (‖k‖ ^ 2)).of_nonneg_of_le (fun _ => by positivity) fun i => by
    rw [← mul_pow]; gcongr; exact k.le_opNorm _
theorem Rep.nn {u : ι → F} {w : ι → E} {T} (h : Rep u w T) : Summable fun i => ‖w i‖ * ‖u i‖ :=
  s_mul h.2.1 h.1 (fun _ => norm_nonneg _) fun _ => norm_nonneg _
theorem Rep.sm {u w : ι → E} {T} (h : Rep u w T) : Summable fun i => ⟪w i, u i⟫_ℂ :=
  .of_norm_bounded h.nn fun _ => norm_inner_le_norm _ _
theorem Rep.comp {u : ι → F} {w : ι → E} {T} (h : Rep u w T) (k : F →L[ℂ] F') (j : E' →L[ℂ] E) :
    Rep (fun i => k (u i)) (fun i => adjoint j (w i)) (k ∘L T ∘L j) := ⟨s_map h.1 k, s_map h.2.1 _, fun v => by
  simpa only [ContinuousLinearMap.adjoint_inner_left, map_smul] using! (h.2.2 (j v)).mapL k⟩
theorem Rep.left {u : ι → F} {w : ι → E} {T} (h : Rep u w T) (k : F →L[ℂ] F') :
    Rep (fun i => k (u i)) w (k ∘L T) := ⟨s_map h.1 k, h.2.1, fun v => by
  simpa only [map_smul] using! (h.2.2 v).mapL k⟩
theorem Rep.tr [Countable ι] {u w : ι → E} {T c} (h : Rep u w T) (hc : HasSum (fun i => ⟪w i, u i⟫_ℂ) c) :
    HasTr T c := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  have k : ∀ {M : Type} [AddCommMonoid M] [TopologicalSpace M] (φ : E → E → M) (a : M), φ 0 0 = 0 →
      HasSum (fun i => φ (u i) (w i)) a → HasSum (fun n => φ (Function.extend f u 0 n) (Function.extend f w 0 n)) a :=
    fun φ a h0 hs => (hf.hasSum_iff (fun n hn => by
      rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]; exact h0)).1 (by
      simpa only [Function.comp_def, hf.extend_apply] using hs)
  exact ⟨_, _, (k (fun x _ => ‖x‖ ^ 2) _ (by simp) h.1.hasSum).summable,
    (k (fun _ x => ‖x‖ ^ 2) _ (by simp) h.2.1.hasSum).summable,
    fun v => k (fun x y => ⟪y, v⟫_ℂ • x) _ (by simp) (h.2.2 v), k (fun x y => ⟪y, x⟫_ℂ) _ (by simp) hc⟩
theorem rep_of {T : E →L[ℂ] E} {c} (h : HasTr T c) :
    ∃ u w : ℕ → E, Rep u w T ∧ HasSum (fun i => ⟪w i, u i⟫_ℂ) c :=
  let ⟨u, w, a, b, c, d⟩ := h; ⟨u, w, ⟨a, b, c⟩, d⟩
theorem s_dbl {κ : Type} {b : κ → E} (hb : Orthonormal ℂ b) {u : ι → E} (h : Summable fun i => ‖u i‖ ^ 2) :
    Summable fun p : ι × κ => ‖⟪b p.2, u p.1⟫_ℂ‖ ^ 2 :=
  (summable_prod_of_nonneg fun _ => by positivity).2 ⟨fun i => hb.inner_products_summable (u i),
    h.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) fun i => hb.tsum_inner_products_le (u i)⟩
theorem tr_basis {κ : Type} (b : HilbertBasis κ ℂ E) {T : E →L[ℂ] E} {c} (h : HasTr T c) :
    HasSum (fun k => ⟪b k, T (b k)⟫_ℂ) c := by
  obtain ⟨u, w, h, hc⟩ := rep_of h
  have s : Summable fun p : ℕ × κ => ⟪w p.1, b p.2⟫_ℂ * ⟪b p.2, u p.1⟫_ℂ :=
    .of_norm_bounded (s_mul (s_dbl b.orthonormal h.2.1) (s_dbl b.orthonormal h.1) (fun _ => norm_nonneg _)
      fun _ => norm_nonneg _) fun p => by rw [norm_mul, norm_inner_symm]
  have e := hc.unique (s.hasSum.prod_fiberwise fun i => b.hasSum_inner_mul_inner (w i) (u i))
  rw [e]
  refine ((Equiv.prodComm κ ℕ).hasSum_iff.2 s.hasSum).prod_fiberwise fun k => ?_
  simpa only [innerSL_apply_apply, inner_smul_right] using! (h.2.2 (b k)).mapL (innerSL ℂ (b k))
theorem uniq {T : E →L[ℂ] E} {c c'} (h : HasTr T c) (h' : HasTr T c') : c = c' :=
  let ⟨_, b, _⟩ := exists_hilbertBasis ℂ E; (tr_basis b h).unique (tr_basis b h')
theorem summable_sumType_of_inl_inr {κ : Type} {f : ι ⊕ κ → ℝ} (h1 : Summable fun i => f (.inl i)) (h2 : Summable fun i => f (.inr i)) :
    Summable f := (HasSum.sum h1.hasSum h2.hasSum).summable
theorem lin {T T' : E →L[ℂ] E} {c c'} (a : ℂ) (h : HasTr T c) (h' : HasTr T' c') :
    HasTr (a • T + T') (a * c + c') := by
  obtain ⟨u, w, h, hc⟩ := rep_of h
  obtain ⟨u', w', h', hc'⟩ := rep_of h'
  refine Rep.tr (u := Sum.elim (fun i => a • u i) u') (w := Sum.elim w w') ⟨?_, ?_, fun v => ?_⟩ ?_
  · exact summable_sumType_of_inl_inr (s_map h.1 (a • ContinuousLinearMap.id ℂ E)) h'.1
  · exact summable_sumType_of_inl_inr h.2.1 h'.2.1
  · refine HasSum.sum ?_ (h'.2.2 v)
    simpa only [smul_comm a] using! (h.2.2 v).const_smul a
  · refine HasSum.sum ?_ hc'
    simpa only [← inner_smul_right] using! hc.mul_left a
theorem rect (j : F →L[ℂ] E) (k : E →L[ℂ] F) {T : E →L[ℂ] E} {c} (h : HasTr T c) :
    ∃ c', HasTr (k ∘L T ∘L j) c' ∧ HasTr (j ∘L k ∘L T) c' := by
  obtain ⟨u, w, h, -⟩ := rep_of h
  have h2 := (h.left k).left j
  refine ⟨_, (h.comp k j).tr ?_, h2.tr h2.sm.hasSum⟩
  simpa only [ContinuousLinearMap.adjoint_inner_left] using h2.sm.hasSum
theorem cyc (Q : E →L[ℂ] E) {T : E →L[ℂ] E} {c} (h : HasTr T c) : ∃ c', HasTr (Q * T) c' ∧ HasTr (T * Q) c' :=
  let ⟨c', a, b⟩ := rect Q (ContinuousLinearMap.id ℂ E) h; ⟨c', b, a⟩
theorem cpt {T : E →L[ℂ] E} {c} (h : HasTr T c) : IsCompactOperator T := by
  obtain ⟨u, w, h, -⟩ := rep_of h
  have s : Summable fun i => (innerSL ℂ (w i)).smulRight (u i) :=
    .of_norm_bounded h.nn fun i => by simp
  have e : ∑' i, (innerSL ℂ (w i)).smulRight (u i) = T := ContinuousLinearMap.ext fun v =>
    (s.hasSum.mapL (ContinuousLinearMap.apply ℂ E v)).unique (h.2.2 v)
  refine isCompactOperator_of_tendsto (e ▸ s.hasSum) (.of_forall fun t => ?_)
  refine Finset.sum_induction _ (fun A : E →L[ℂ] E => IsCompactOperator A) (fun _ _ a b => a.add b)
    isCompactOperator_zero fun i _ => ?_
  exact (isCompactOperator_of_locallyCompactSpace_rng (ContinuousLinearMap.toSpanSingleton ℂ (u i))).comp_clm
    (innerSL ℂ (w i))
theorem str {T : E →L[ℂ] E} {c} (h : HasTr T c) : HasTr (star T) (conj c) := by
  obtain ⟨u, w, h, hc⟩ := rep_of h
  refine Rep.tr (u := w) (w := u) ⟨h.2.1, h.1, fun v => ?_⟩ ?_
  · have s : Summable fun i => ⟪u i, v⟫_ℂ • w i := .of_norm_bounded (h.nn.mul_right ‖v‖) fun i => by
      rw [norm_smul, mul_assoc, mul_comm]; gcongr; exact norm_inner_le_norm _ _
    convert s.hasSum using 1
    refine ext_inner_right ℂ fun x => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have a := (h.2.2 x).mapL (innerSL ℂ v)
    have b := (s.hasSum.mapL (innerSL ℂ x)).star
    simp only [innerSL_apply_apply, inner_smul_right, RCLike.star_def, map_mul, inner_conj_symm] at a b
    exact a.unique (by simpa only [mul_comm] using b)
  · simpa only [RCLike.star_def, inner_conj_symm] using hc.star
theorem fin (T : E →L[ℂ] E) [FiniteDimensional ℂ (LinearMap.range (T : E →ₗ[ℂ] E))] :
    HasTr T (finiteRankTrace₃ (T : E →ₗ[ℂ] E)) := by
  let e := stdOrthonormalBasis ℂ (LinearMap.range (T : E →ₗ[ℂ] E))
  refine Rep.tr (u := fun i => (e i).1) (w := fun i => adjoint T (e i).1)
    ⟨.of_finite, .of_finite, fun v => ?_⟩ ?_
  · convert hasSum_fintype _ using 1
    have := congrArg Subtype.val (e.sum_repr' ⟨T v, v, rfl⟩)
    simpa [ContinuousLinearMap.adjoint_inner_left] using this.symm
  · convert hasSum_fintype _ using 1
    rw [finiteRankTrace₃, LinearMap.trace_eq_sum_inner _ e]
    simp only [ContinuousLinearMap.adjoint_inner_left]; rfl
theorem lim {T : E →L[ℂ] E} {c} {Q : ℕ → E →L[ℂ] E} {Q' : E →L[ℂ] E} {t : ℕ → ℂ} {t'} {b : ℝ} (h : HasTr T c)
    (hb : ∀ m, ‖Q m‖ ≤ b) (hQ : ∀ v, Tendsto (fun m => Q m v) atTop (𝓝 (Q' v))) (ht : ∀ m, HasTr (Q m * T) (t m))
    (ht' : HasTr (Q' * T) t') : Tendsto t atTop (𝓝 t') := by
  obtain ⟨u, w, h, -⟩ := rep_of h
  have e : ∀ {Q : E →L[ℂ] E} {t}, HasTr (Q * T) t → t = ∑' i, ⟪w i, Q (u i)⟫_ℂ := fun {Q _} a =>
    uniq a ((h.left Q).tr (h.left Q).sm.hasSum)
  rw [e ht', show t = _ from funext fun m => e (ht m)]
  refine tendsto_tsum_of_dominated_convergence (h.nn.mul_left b) (fun i => tendsto_const_nhds.inner (hQ _))
    (.of_forall fun m i => (norm_inner_le_norm _ _).trans ?_)
  rw [mul_left_comm]; gcongr
  exact ((Q m).le_opNorm _).trans (by gcongr; exact hb m)
theorem pos {T : E →L[ℂ] E} {c} (h : HasTr (star T * T) c) : 0 ≤ c.re ∧ c.im = 0 ∧ (c = 0 → T = 0) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ E
  have a := tr_basis b h
  simp only [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at a
  have r : HasSum (fun k => ‖T (b k)‖ ^ 2) c.re := by
    simpa [← Complex.ofReal_pow] using Complex.hasSum_re a
  have i : HasSum (fun _ : s => (0 : ℝ)) c.im := by
    simpa only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_im] using Complex.hasSum_im a
  refine ⟨r.nonneg fun _ => by positivity, i.unique hasSum_zero, fun c0 => ?_⟩
  rw [c0, Complex.zero_re, hasSum_zero_iff_of_nonneg fun _ => by positivity] at r
  ext v
  have := (b.hasSum_repr v).mapL T
  simp only [map_smul, show ∀ k, T (b k) = 0 from fun k => by simpa using congrFun r k, smul_zero] at this
  exact this.unique hasSum_zero
end SimpleTraceFormula.Sep
namespace SimpleTraceFormula
open SimpleTraceFormula.Sep
theorem traceCalculus_holds : TraceCalculus := fun _ _ _ _ => ⟨fun _ _ _ => uniq, fun _ _ _ _ => lin, fun _ Q _ => cyc Q,
  fun _ _ h => ⟨cpt h, str h⟩, fun T _ => fin T, fun _ _ _ _ _ _ _ => lim, fun _ _ => pos,
  fun _ _ _ _ j k _ _ => rect j k⟩
end SimpleTraceFormula
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate
open Filter
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Sep
open LocalHarmonicAnalysis SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] (X : URep G)
instance isoC (π : UnitaryContinuousRep G) : CompleteSpace (Iso X π) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
theorem iso_mem {π : UnitaryContinuousRep G} (j : BoundedIntertwiners X π (MonoidHom.id G)) (u) : j.1 u ∈ Iso X π :=
  Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem j ⟨u, rfl⟩)
theorem iso_le {π : UnitaryContinuousRep G} {W : Submodule ℂ π.E} (c : IsClosed (W : Set π.E))
    (h : ∀ j : BoundedIntertwiners X π (MonoidHom.id G), ∀ u, j.1 u ∈ W) : Iso X π ≤ W :=
  Submodule.topologicalClosure_minimal _ (iSup_le fun j => by rintro _ ⟨u, rfl⟩; exact h j u) c
theorem iso_map {π π' : UnitaryContinuousRep G} (B : π.E →L[ℂ] π'.E) (h : ∀ j : BoundedIntertwiners X π (MonoidHom.id G), ∀ u, B (j.1 u) ∈ Iso X π') :
    ∀ x ∈ Iso X π, B x ∈ Iso X π' :=
  iso_le X (W := (Iso X π').comap B.toLinearMap) ((Submodule.isClosed_topologicalClosure _).preimage B.continuous) h
theorem isotypicProj_mem (π : UnitaryContinuousRep G) (x) : IsotypicProjection₂ X π x ∈ Iso X π := (Iso X π).starProjection_apply_mem x
theorem isotypicProj_eq_self {π : UnitaryContinuousRep G} {x} (h : x ∈ Iso X π) : IsotypicProjection₂ X π x = x := Submodule.starProjection_eq_self_iff.2 h
theorem norm_isotypicProj_le_one (π : UnitaryContinuousRep G) : ‖IsotypicProjection₂ X π‖ ≤ 1 := (Iso X π).starProjection_norm_le
theorem iso_int {π π' : UnitaryContinuousRep G} (B : π.E →L[ℂ] π'.E) (h : ∀ g y, B (π.ρ g y) = π'.ρ g (B y)) :
    ∀ x ∈ Iso X π, B x ∈ Iso X π' := iso_map X B fun j u =>
  iso_mem X ⟨B ∘L j.1, fun g u => (congrArg B (j.2 g u)).trans (h g _)⟩ u
theorem isotypicProj_intertwiner_apply {π π' : UnitaryContinuousRep G} (B : π.E →L[ℂ] π'.E) (h : ∀ g y, B (π.ρ g y) = π'.ρ g (B y)) (y) :
    IsotypicProjection₂ X π' (B y) = B (IsotypicProjection₂ X π y) :=
  Submodule.eq_starProjection_of_mem_orthogonal (iso_int X B h _ (isotypicProj_mem X π y)) (by
    rw [← map_sub, Submodule.mem_orthogonal]
    intro u hu
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal _ _).1 ((Iso X π).sub_starProjection_mem_orthogonal y) _
      (iso_int X (adjoint B) (fun g => adj_tw B _ _ (h g)) u hu))
theorem commute_isotypicProj_of_commute_action (π : UnitaryContinuousRep G) (B : π.E →L[ℂ] π.E) (h : ∀ g, Commute B (π.L g)) : Commute B (IsotypicProjection₂ X π) :=
  ContinuousLinearMap.ext fun y =>
    (isotypicProj_intertwiner_apply X B (fun g y => congrArg (fun T : π.E →L[ℂ] π.E => T y) (h g).eq) y).symm
theorem commute_action_isotypicProj (π : UnitaryContinuousRep G) (g) : Commute (π.L g) (IsotypicProjection₂ X π) :=
  have c : π.IsClosedInvariant (Iso X π) := ⟨Submodule.isClosed_topologicalClosure _, fun g => iso_map X (π.L g) fun j u => by
    have := iso_mem X j (X.ρ g u); rwa [j.2 g u] at this⟩
  ContinuousLinearMap.ext fun y => (c.proj g y).symm
theorem L_norm (π : UnitaryContinuousRep G) (g) : ‖π.L g‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
  rw [π.L_apply, LinearIsometryEquiv.norm_map, one_mul]
theorem amp {ι : Type} (π : ι → UnitaryContinuousRep G) (u w : ∀ i, (π i).E) (hu : Summable fun i => ‖u i‖ ^ 2)
    (hw : Summable fun i => ‖w i‖ ^ 2) (h : ∀ g, HasSum (fun i => ⟪w i, (π i).ρ g (u i)⟫_ℂ) 0) :
    HasSum (fun i => ⟪w i, IsotypicProjection₂ X (π i) (u i)⟫_ℂ) 0 := by
  classical
  let U : lp (fun i => (π i).E) 2 := ⟨u, memℓp_gen (by simpa using hu)⟩
  let W : lp (fun i => (π i).E) 2 := ⟨w, memℓp_gen (by simpa using hw)⟩
  let L := fun g => lp.mapCLM 2 (fun i => (π i).L g) zero_le_one fun i => L_norm (π i) g
  let P := lp.mapCLM 2 (fun i => IsotypicProjection₂ X (π i)) zero_le_one fun i => norm_isotypicProj_le_one X (π i)
  have La : ∀ g x i, L g x i = (π i).ρ g (x i) := fun _ _ _ => rfl
  have Pa : ∀ x i, P x i = IsotypicProjection₂ X (π i) (x i) := fun _ _ => rfl
  have Lm : ∀ g k x, L g (L k x) = L (g * k) x := fun g k x => lp.ext (funext fun i => ((π i).mul g k _).symm)
  have Lj : ∀ g x y, ⟪L g x, y⟫_ℂ = ⟪x, L g⁻¹ y⟫_ℂ := fun g x y => by
    simp only [lp.inner_eq_tsum, La, UnitaryContinuousRep.adj]
  let C := (Submodule.span ℂ (Set.range fun g => L g U)).topologicalClosure
  have cc : IsClosed (C : Set (lp (fun i => (π i).E) 2)) := Submodule.isClosed_topologicalClosure _
  have := cc.completeSpace_coe
  have o : ∀ g, L g U ∈ C := fun g => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, rfl⟩)
  have ci : ∀ g, ∀ x ∈ C, L g x ∈ C := fun g =>
    Submodule.topologicalClosure_minimal (t := C.comap (L g).toLinearMap) _ (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩; show L g (L k U) ∈ C; rw [Lm]; exact o _)) (cc.preimage (L g).continuous)
  have QL : ∀ g y, C.starProjection (L g y) = L g (C.starProjection y) := fun g =>
    proj_comm C (L g) (ci g) fun x hx => (Submodule.mem_orthogonal' _ _).2 fun v hv => by
      rw [Lj]; exact (Submodule.mem_orthogonal' _ _).1 hx _ (ci _ v hv)
  have sg : ∀ (A : ∀ i, (π i).E →L[ℂ] (π i).E) hA j x, lp.mapCLM 2 A zero_le_one hA (lp.single 2 j x) =
      lp.single 2 j (A j x) := fun A hA j x => lp.ext (funext fun i => by
    show A i (lp.single (E := fun i => (π i).E) 2 j x i) = _
    by_cases e : i = j
    · subst e; simp
    · simp [Pi.single_eq_of_ne e])
  have QP : C.starProjection ∘L P = P ∘L C.starProjection :=
    lp.ext_continuousLinearMap (by simp) fun j => ContinuousLinearMap.ext fun x => lp.ext (funext fun i => by
      have := isotypicProj_intertwiner_apply X (lp.evalCLM ℂ _ 2 i ∘L C.starProjection ∘L lp.singleContinuousLinearMap ℂ (fun i => (π i).E) 2 j)
        (fun g y => by
          show C.starProjection (lp.single 2 j ((π j).L g y)) i = _
          rw [← sg (fun i => (π i).L g) fun i => L_norm (π i) g]
          exact congrArg (fun z : lp (fun i => (π i).E) 2 => z i) (QL g _)) x
      show C.starProjection (P (lp.single 2 j x)) i = _
      rw [sg]; exact this.symm)
  have UC : U ∈ C := by
    have e : L 1 U = U := lp.ext (funext fun i => (π i).one _)
    exact e ▸ o 1
  have WC : C ≤ LinearMap.ker (innerSL ℂ W).toLinearMap :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩; exact (lp.hasSum_inner W (L k U)).unique (h k))) (ContinuousLinearMap.isClosed_ker _)
  have e : C.starProjection (P U) = P U :=
    (congrArg (fun T => T U) QP).trans (congrArg P (Submodule.starProjection_eq_self_iff.2 UC))
  have z : ⟪W, P U⟫_ℂ = 0 := WC (e ▸ C.starProjection_apply_mem _)
  exact z ▸ lp.hasSum_inner W (P U)
theorem hs_sum {ι κ : Type} {f : ι ⊕ κ → ℂ} {a b} (h1 : HasSum (fun i => f (.inl i)) a)
    (h2 : HasSum (fun i => f (.inr i)) b) : HasSum f (a + b) := HasSum.sum h1 h2
def two (π π' : UnitaryContinuousRep G) : ℕ ⊕ ℕ → UnitaryContinuousRep G
  | .inl _ => π
  | .inr _ => π'
def directSumVectorFamily {π π' : UnitaryContinuousRep G} (u : ℕ → π.E) (u' : ℕ → π'.E) : ∀ i, (two π π' i).E
  | .inl i => u i
  | .inr i => u' i
theorem isotypic_trace_sum_eq_zero {π π' : UnitaryContinuousRep G} {u w : ℕ → π.E} {u' w' : ℕ → π'.E} (hu : Summable fun i => ‖u i‖ ^ 2)
    (hw : Summable fun i => ‖w i‖ ^ 2) (hu' : Summable fun i => ‖u' i‖ ^ 2) (hw' : Summable fun i => ‖w' i‖ ^ 2)
    (t : G → ℂ) (h : ∀ g, HasSum (fun i => ⟪w i, π.L g (u i)⟫_ℂ) (t g))
    (h' : ∀ g, HasSum (fun i => ⟪w' i, π'.L g (u' i)⟫_ℂ) (-t g)) {c c'}
    (a : HasSum (fun i => ⟪w i, IsotypicProjection₂ X π (u i)⟫_ℂ) c) (a' : HasSum (fun i => ⟪w' i, IsotypicProjection₂ X π' (u' i)⟫_ℂ) c') :
    0 = c + c' := by
  have := amp X (two π π') (directSumVectorFamily u u') (directSumVectorFamily w w') (summable_sumType_of_inl_inr hu hu') (summable_sumType_of_inl_inr hw hw') fun g => by
    rw [← add_neg_cancel (t g)]
    exact hs_sum (h g) (h' g)
  refine this.unique (hs_sum ?_ ?_)
  · exact a
  · exact a'
theorem rep_hs {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {u w : ℕ → E}
    {T : E →L[ℂ] E} (r : Rep u w T) {Q : E →L[ℂ] E} {c} (a : HasTr (Q * T) c) :
    HasSum (fun i => ⟪w i, Q (u i)⟫_ℂ) c := by
  rw [uniq a ((r.left Q).tr (r.left Q).sm.hasSum)]; exact (r.left Q).sm.hasSum
theorem exists_common_trace_isotypicProj_mul (π π' : UnitaryContinuousRep G) (T : π.E →L[ℂ] π.E) (T' : π'.E →L[ℂ] π'.E) (t : G → ℂ)
    (h : ∀ g, HasTr (π.L g * T) (t g) ∧ HasTr (π'.L g * T') (t g)) :
    ∃ c, HasTr (IsotypicProjection₂ X π * T) c ∧ HasTr (IsotypicProjection₂ X π' * T') c := by
  have o : ∀ π : UnitaryContinuousRep G, π.L 1 = 1 := fun π => ContinuousLinearMap.ext π.one
  obtain ⟨h1, h1'⟩ := h 1
  rw [o, one_mul] at h1 h1'
  obtain ⟨u, w, r, -⟩ := rep_of h1
  obtain ⟨u', w', r', -⟩ := rep_of h1'
  obtain ⟨c, a⟩ := (r.left (IsotypicProjection₂ X π)).sm
  obtain ⟨c', a'⟩ := (r'.left (IsotypicProjection₂ X π')).sm
  have e := isotypic_trace_sum_eq_zero X (w' := fun i => -w' i) r.1 r.2.1 r'.1 (by simpa only [norm_neg] using r'.2.1) t
    (fun g => rep_hs r (h g).1) (fun g => by simpa only [inner_neg_left] using (rep_hs r' (h g).2).neg) a
    (c' := -c') (by simpa only [inner_neg_left] using a'.neg)
  obtain rfl := add_neg_eq_zero.1 e.symm
  exact ⟨_, (r.left _).tr a, (r'.left _).tr a'⟩
end SimpleTraceFormula.Sep
end
end
