import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.RiemannRoch
later_mathlib

open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology EuclideanCone
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {O K k : Type} [CommRing O] [Field K] [Algebra O K] [Field k] {M : RankModule K}
  {σ : O →+* k} {N : RankModule k} (r : M.Reduction σ N)

namespace ValuedModule.Reduction

variable [Infinite K]

theorem app_le_comap_localParameter (x : Subbundle M) (s : OnePoint k) (e : ℕ) :
    r.app (x.sections e) ≤
      (r.app (x.sections (e + 1))).comap (mulMatrix (localParameter s) e (e + 1)) := by
  let T := (r.app (x.sections e)).hom (r.app (x.sections (e + 1)))
  have monomial (i t) (eq : localParameter t = (.X i : K[X,Y])) :
      mulMatrix (.X i) e (e + 1) ∈ T := by
    simpa [mulMatrix_map] using r.isLax.mem_hom (mulMatrix (.X i) e (e + 1))
      (by simp [mulMatrix_map, Sub.mem_hom, ← eq, ← x.isSaturatedAt_sections t e])
  have zero := monomial 0 (0 : K) (by simp [localParameter, evalLocalParameter])
  have infty := monomial 1 .infty rfl
  suffices mulMatrix (localParameter s) e (e + 1) ∈ T from fun f hf => Sub.mem_comap.2 (this f hf)
  cases s with
  | infty => exact infty
  | coe c =>
    convert T.sub_mem zero (T.smul_mem c infty)
    ext
    simp [mulMatrix_apply, evalLocalParameter, sub_mul]

variable [Infinite k]

theorem exists_subbundleHom : ∃ F : MetricLatticeHom (Subbundle M) (Subbundle N),
    ∀ e (A : M.Sub (Fin e)), span (r.app A) ≤ F (span A) := by
  refine exists_metricLatticeHom_of_sections mass_eq_one.le _
    (fun _ _ _ le => span_mono (r.isLax.monotone le))
    fun x hx => ?_
  let c (e) := r.app (x.sections e)
  have grows : Monotone fun e => span (c e) := monotone_nat_of_le_succ fun e =>
    span_le_span <| (eventually_cofinite_ne .infty).mono fun _ ne =>
      (Sub.map_mono _ (r.app_le_comap_localParameter x _ e)).trans (map_evalMatrix_comap_le ne _)
  have dim_values_le (e s) :
      dim ((c (e + 1)).map (evalMatrix s _)) ≤ dim (c (e + 1)) - dim (c e) := by
    grw [dim_eq_dim_comap_add_dim_map_evalMatrix s (c (e + 1)), ← r.app_le_comap_localParameter,
      add_sub_cancel_left]
  have upper (e) := calc val (span (c e))
    _ ≤ val (span (c (e + 1))) := val_mono (grows e.le_succ)
    _ ≤ dim (c (e + 1)) - dim (c e) := le_of_tendsto' (tendsto_val_span _) (dim_values_le e)
    _ = val (span (x.sections (e + 1))) := by
        simp [c, r.dim_app, val_span_eq_dim_sub (.of_forall x.isSaturatedAt_sections)]
    _ ≤ val x := val_mono (x.span_sections_le _)
  have lower (e) : dim (x.sections e) ≤ e * val (span (c e)) :=
    (r.dim_app _).ge.trans dim_le_mul_val_span
  exact val_iSup_eq_of_dim_sections_le hx grows lower upper

def subbundleHom : MetricLatticeHom (Subbundle M) (Subbundle N) := r.exists_subbundleHom.choose

theorem app_le_sections (x : Subbundle M) (e : ℕ) :
    r.app (x.sections e) ≤ (r.subbundleHom x).sections e :=
  (gc_span_sections e).le_u <| (r.exists_subbundleHom.choose_spec e _).trans
    (r.subbundleHom.mono (x.span_sections_le e))

theorem subbundleHom_const (S : M.Sub Unit) : r.subbundleHom (const M S) = const N (r.app S) := by
  have le : const N (r.app S) ≤ r.subbundleHom (const M S) := (gc_span_sections 1).l_le <| by
    grw [← r.app_le_sections, sections_const, r.app_pow]
  refine (eq_of_le_of_val_le le ?_).symm
  simp only [MetricLatticeHom.val_map, val_eq_dim, r.dim_app, le_refl]

theorem subbundleHom_mem {x : Subbundle M} (hx : x ∈ Subbundle.finiteDegree M) :
    r.subbundleHom x ∈ Subbundle.finiteDegree N :=
  BddAbove.range_mono _ (fun e => sub_le_sub (congrArg _ (r.subbundleHom.val_map x)).le
    ((r.dim_app _).ge.trans (dim_mono (r.app_le_sections x e)))) hx

variable {ξ : BundleFiltration M}

theorem hasFiniteDegreeSteps_map_subbundleHom (hξ : ξ.HasFiniteDegreeSteps) :
    HasFiniteDegreeSteps (ξ.map r.subbundleHom) :=
  ⟨hξ.isFinite.map _, fun a => r.subbundleHom_mem (hξ.stepsIn a)⟩

open ParabolicStructure in
theorem degree_le_degree_map {ι : Type} [Fintype ι] {D : ParabolicStructure M ι}
    {ν : ι ↪ OnePoint k}
    {b : ι → OnePoint O} (h : ∀ v, D.markedPoint v = (b v).map (algebraMap O K))
    (hν : ∀ v, ν v = (b v).map σ)
    (hξ : ξ.HasFiniteDegreeSteps) :
    D.degree ξ ≤ (D.reduceTo r ν).degree (ξ.map r.subbundleHom) := by
  set E := D.reduceTo r ν
  have step (x) (hx : x ∈ finiteDegree M) :
      D.degree (indicator x) ≤ E.degree (indicator (r.subbundleHom x)) := by
    have reduces (e) : dim (x.sections e ⊓ D.sections e) ≤
        dim ((r.subbundleHom x).sections e ⊓ E.sections e) := by
      grw [← r.dim_app, r.isLax.monotone.map_inf_le, r.app_le_sections, red_sections_le r h hν]
    have reduced := E.tendsto_sub_dim_inf_sections (r.subbundleHom_mem hx)
    rw [r.subbundleHom.val_map] at reduced
    exact (sub_le_sub_iff_left _).1 <| le_of_tendsto_of_tendsto' reduced
      (D.tendsto_sub_dim_inf_sections hx) fun e => sub_le_sub_left (reduces e) _
  rw [D.degree_eq_lovasz hξ.isFinite, E.degree_eq_lovasz (hξ.isFinite.map _), lovasz_map]
  exact hξ.isFinite.lovasz_mono (by simp [degree_indicator, MetricLatticeHom.map_bot])
    (by simp [E, degree_indicator, MetricLatticeHom.map_top, mean_weight_reduceTo])
    fun a => step _ (hξ.stepsIn a)

end ValuedModule.Reduction
