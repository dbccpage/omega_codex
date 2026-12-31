import Gln.ForMathlib.Analysis.TensorPowerTrick
import Gln.ForMathlib.Topology.Ultralimit
import Gln.ForMathlib.ValuedLattice.Closure
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Completion
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.Saturated

open Polynomial Filter Topology RankModule ValuedModule MetricLattice CompleteMetricLattice

noncomputable section

theorem Finset.sum_range_mul_div (f : ℕ → ℝ) (m n : ℕ) :
    ∑ i ∈ .range (m * n), f (i / m) = m * ∑ j ∈ .range n, f j := by
  rw [mul_comm m n]
  simpa [sum_range, Fintype.sum_prod_type, mul_sum] using!
    finProdFinEquiv.symm.sum_comp fun p : Fin n × Fin m => f p.1

namespace ParabolicBundle

variable {K : Type} [Field K] {M : RankModule K} [Infinite K] {s : OnePoint K} {e : ℕ}
  {A : M.Sub (Fin e)} {S : M.Sub Unit} {r : ℝ}

local notation "generic" => hyperfilter (OnePoint K)

def genericDim {ι : Type} [Fintype ι] (y : OnePoint K → M.Sub ι) : ℝ :=
  limUnder generic fun s => dim (y s)

theorem tendsto_dim {ι : Type} [Fintype ι] (y : OnePoint K → M.Sub ι) :
    Tendsto (fun s => dim (y s)) generic (𝓝 (genericDim y)) :=
  (generic).tendsto_limUnder_of_norm_le <| .of_forall fun _ =>
    (Real.norm_of_nonneg (dim_nonneg _)).trans_le (dim_mono le_top)

variable (M) in
def familyPremodule : Premodule K where
  Obj ι _ := OnePoint K → M.Sub ι
  hom y y' := ⨅ s, M.hom (y s) (y' s)
  mapSup y t y' s := (y s).mapSup t (y' s)
  infComap y t y' s := (y s).infComap t (y' s)
  val := genericDim
  nonempty _ _ := inferInstance
  one_mem := by simp [M.one_mem]
  mul_mem := by
    simp only [Submodule.mem_iInf]
    exact fun h h' s => M.mul_mem (h s) (h' s)
  mem_mapSup := by simp [Sub.mapSup, M.mem_mapSup, forall_and]
  mem_infComap := by simp [Sub.infComap, M.mem_infComap, forall_and]
  val_mono le := le_of_tendsto_of_tendsto' (tendsto_dim _) (tendsto_dim _) fun s =>
    M.val_mono ((Submodule.mem_iInf _).1 le s)
  modular y t y' := tendsto_nhds_unique ((tendsto_dim _).add (tendsto_dim _))
    (((tendsto_dim y).add (tendsto_dim y')).congr fun s => (M.modular (y s) t (y' s)).symm)

variable (M) in
abbrev GenericFibre : Type 1 := (familyPremodule M).completion.Sub Unit

def germ : LatticeHom (OnePoint K → M.Sub Unit) (GenericFibre M) where
  toFun := (familyPremodule M).toSub
  map_sup' y y' := by simpa [familyPremodule] using! (familyPremodule M).toSub_mapSup y y' 1
  map_inf' y y' := by simpa [familyPremodule] using! (familyPremodule M).toSub_infComap y y' 1

theorem tendsto_val_germ (y : _ → M.Sub Unit) :
    Tendsto (fun s => dim (y s)) generic (𝓝 (val (germ y))) :=
  (tendsto_dim y).trans_eq (congrArg 𝓝 ((familyPremodule M).val_toSub y).symm)

theorem val_germ {y : _ → M.Sub Unit} (eq : ∀ᶠ s in cofinite, dim (y s) = r) : val (germ y) = r :=
  tendsto_nhds_unique (tendsto_val_germ y)
    (tendsto_nhds_of_eventually_eq (hyperfilter_le_cofinite eq))

instance : CompleteMetricLattice (GenericFibre M) :=
  have dense : DenseRange germ := (familyPremodule M).denseRange_toSub Unit
  letI : BoundedOrder (GenericFibre M) :=
    { top := germ ⊤
      bot := germ ⊥
      le_top x := dense.induction_on x isClosed_Iic fun _ => OrderHomClass.mono germ le_top
      bot_le x := dense.induction_on x isClosed_Ici fun _ => OrderHomClass.mono germ bot_le }
  .ofBounded _ (val_germ (y := ⊥) (by simp [dim_bot]))

variable (M) in
def spanLattice : Sublattice (GenericFibre M) :=
  sInf {S | ∀ e (A : M.Sub (Fin e)), germ (A.map <| evalMatrix · e) ∈ S}

variable (A) in
theorem germ_mem_spanLattice : germ (A.map <| evalMatrix · e) ∈ spanLattice M :=
  Sublattice.mem_sInf.2 fun _ values => values e A

variable (M) in
def Subbundle : Type 1 := (spanLattice M).closure

namespace Subbundle

instance : CompleteMetricLattice (Subbundle M) :=
  have const (S) : germ (fun _ => S) ∈ spanLattice M := by
    simpa [map_evalMatrix_pow_one] using germ_mem_spanLattice (S.pow (Fin 1))
  .ofClosure _ (const ⊥) (const ⊤)

theorem mass_eq_one : mass (Subbundle M) = 1 := val_germ (y := ⊤) (by simp [dim_top])

variable (A) in
def span : Subbundle M := ⟨_, subset_closure (germ_mem_spanLattice A)⟩

variable {n : ℕ} {B : M.Sub (Fin n)} (x : Subbundle M) {x' : Subbundle M}

variable (A) in
theorem tendsto_val_span :
    Tendsto (fun s => dim (A.map (evalMatrix s e))) generic (𝓝 (val (span A))) :=
  tendsto_val_germ _

theorem span_le_span (le : ∀ᶠ s in cofinite, A.map (evalMatrix s e) ≤ B.map (evalMatrix s n)) :
    span A ≤ span B := by
  have val_le : val (span A) ≤ val (germ ((A.map <| evalMatrix · e) ⊓ (B.map <| evalMatrix · n))) :=
    le_of_tendsto_of_tendsto (tendsto_val_span A) (tendsto_val_germ _) <|
      hyperfilter_le_cofinite (le.mono fun _ le => dim_mono (le_inf le_rfl le))
  exact inf_eq_left.1 (eq_of_le_of_val_le inf_le_left (by simpa using! val_le))

@[gcongr] theorem span_mono {A' : M.Sub (Fin e)} (le : A ≤ A') : span A ≤ span A' :=
  span_le_span (.of_forall fun _ => Sub.map_mono _ le)

section Saturated

variable {c : ∀ e, M.Sub (Fin e)} (hc : ∀ᶠ s in cofinite, IsSaturatedAt c s)
include hc

theorem monotone_span : Monotone fun e => span (c e) := fun _ _ le =>
  let ⟨s, hs⟩ := hc.exists
  span_le_span ((eventually_cofinite_ne s).mono fun _ ne => hs.monotone_map_evalMatrix ne le)

theorem val_span_eq_dim_sub (e : ℕ) : val (span (c e)) = dim (c e) - dim (c (e - 1)) :=
  val_germ (hc.mono fun _ hs => hs.dim_map_evalMatrix e)

theorem dim_eq_sum_val_span (e : ℕ) : dim (c e) = ∑ j ∈ .range e, val (span (c (j + 1))) := by
  simpa [val_span_eq_dim_sub hc, dim_of_isEmpty] using! (Finset.sum_range_sub (dim <| c ·) e).symm

end Saturated

def sections (e : ℕ) : M.Sub (Fin e) := sSup {A | span A ≤ x}

theorem gc_span_sections (e : ℕ) : GaloisConnection span (sections (M := M) · e) := by
  have mono : Monotone (span : M.Sub (Fin e) → _) := fun _ _ => span_mono
  have gap (A B : M.Sub (Fin e)) (le : B ≤ A) : val (span A) - val (span B) ≤ 1 * (dim A - dim B) :=
    le_of_tendsto' ((tendsto_val_span A).sub (tendsto_val_span B)) fun s => by
      linarith [dim_map_add_dim_infKer (evalMatrix s e) A,
        dim_map_add_dim_infKer (evalMatrix s e) B,
        dim_mono (Sub.infKer_mono (t := evalMatrix s e) le)]
  have continuous : Continuous (span : M.Sub (Fin e) → _) :=
    (lipschitzWith_of_val_sub_le mono gap).continuous
  have sup (A B : M.Sub (Fin e)) : span (A ⊔ B) = span A ⊔ span B := by
    simp only [span, (Sub.gc_map_comap _).l_sup]
    exact Subtype.ext (germ.map_sup' ..)
  have bot : span (⊥ : M.Sub (Fin e)) = ⊥ := eq_bot_of_val_nonpos (val_germ (by simp [dim_bot])).le
  have counit (x : Subbundle M) : span (x.sections e) ≤ x := by
    rw [sections, sSup_eq_iSup']
    refine le_of_tendsto' ((continuous.tendsto _).comp (tendsto_finsetSup_iSup _)) fun t => ?_
    calc span (t.sup fun A => A.1) = t.sup fun A => span A.1 := t.apply_sup_eq_sup_comp span sup bot
      _ ≤ x := Finset.sup_le fun A _ => A.2
  exact fun A x => ⟨fun le => le_sSup le, fun le => (mono le).trans (counit x)⟩

variable (e) in
theorem span_sections_le : span (x.sections e) ≤ x := (gc_span_sections e).l_u_le x

variable (s) in
theorem isSaturatedAt_sections : IsSaturatedAt x.sections s := fun e => by
  let t := mulMatrix (localParameter s) e (e + 1)
  have divide : span ((x.sections (e + 1)).comap t) ≤ x := by
    grw [← x.span_sections_le (e + 1)]
    exact span_le_span ((eventually_cofinite_ne s).mono fun _ ne => map_evalMatrix_comap_le ne _)
  have multiply : span ((x.sections e).map t) ≤ x := by
    grw [← x.span_sections_le e]
    refine span_le_span (.of_forall fun _ => ?_)
    grw [Sub.map_map, evalMatrix_mul_mulMatrix (isHomogeneous_localParameter s), Sub.map_smul_le]
  exact le_antisymm (le_sSup divide) (Sub.map_le_iff_le_comap.1 (le_sSup multiply))

theorem monotone_span_sections : Monotone fun e => span (x.sections e) :=
  monotone_span (.of_forall x.isSaturatedAt_sections)

variable (s) in
theorem monotone_map_evalMatrix_sections : Monotone fun e => (x.sections e).map (evalMatrix s e) :=
  let ⟨t, ne⟩ := exists_ne s
  (x.isSaturatedAt_sections t).monotone_map_evalMatrix ne.symm

variable (s e) in
theorem dim_map_evalMatrix_sections :
    dim ((x.sections e).map (evalMatrix s e)) = val (span (x.sections e)) := by
  rw [val_span_eq_dim_sub (.of_forall x.isSaturatedAt_sections),
    (x.isSaturatedAt_sections s).dim_map_evalMatrix]

def sectionDeficit (e : ℕ) : ℝ := e * val x - dim (x.sections e)

theorem sectionDeficit_eq_sum :
    x.sectionDeficit e = ∑ j ∈ .range e, (val x - val (span (x.sections (j + 1)))) := by
  simp [sectionDeficit, dim_eq_sum_val_span (.of_forall x.isSaturatedAt_sections)]

theorem monotone_sectionDeficit : Monotone x.sectionDeficit := monotone_nat_of_le_succ fun e => by
  simp only [sectionDeficit_eq_sum, Finset.sum_range_succ]
  linarith [val_mono (x.span_sections_le (e + 1))]

theorem sectionDeficit_nonneg : 0 ≤ x.sectionDeficit e := by
  simpa [sectionDeficit_eq_sum (e := 0)] using x.monotone_sectionDeficit e.zero_le

theorem dim_le_mul_val_span : dim A ≤ e * val (span A) :=
  (dim_mono ((gc_span_sections e).le_u_l A)).trans (sub_nonneg.1 (span A).sectionDeficit_nonneg)

theorem sectionDeficit_sup_add_sectionDeficit_inf_le : (x ⊔ x').sectionDeficit e +
    (x ⊓ x').sectionDeficit e ≤ x.sectionDeficit e + x'.sectionDeficit e := by
  have join := dim_mono (M := M) ((gc_span_sections e).monotone_u.le_map_sup x x')
  simp only [sectionDeficit, (gc_span_sections e).u_inf]
  linear_combination join + e * val_sup_add_val_inf x x' - dim_sup_add_dim_inf
    (x.sections e) (x'.sections e)

variable (M) in
def finiteDegree : Sublattice (Subbundle M) where
  carrier := {x | BddAbove (.range x.sectionDeficit)}
  supClosed' x hx x' hx' := (hx.range_add hx').range_mono _ fun e => by
    grw [← sectionDeficit_sup_add_sectionDeficit_inf_le, ← (x ⊓ x').sectionDeficit_nonneg, add_zero]
  infClosed' x hx x' hx' := (hx.range_add hx').range_mono _ fun e => by
    grw [← sectionDeficit_sup_add_sectionDeficit_inf_le, ← (x ⊔ x').sectionDeficit_nonneg, zero_add]

theorem span_mem : span A ∈ finiteDegree M := by
  set x := span A
  have spans (j) (le : e ≤ j) : span (x.sections (j + 1)) = x :=
    (x.span_sections_le _).antisymm <|
      calc x = span (x.sections e) := ((gc_span_sections e).l_u_l_eq_l A).symm
        _ ≤ _ := x.monotone_span_sections (le.trans j.le_succ)
  refine (tendsto_atTop_of_eventually_const (x := x.sectionDeficit e) (i₀ := e)
    fun n le => ?_).bddAbove_range
  simp only [sectionDeficit_eq_sum]
  exact Finset.eventually_constant_sum (by simp +contextual [spans]) le

theorem dense_finiteDegree : Dense (finiteDegree M : Set (Subbundle M)) :=
  have le : spanLattice M ≤ (finiteDegree M).map (spanLattice M).closure.subtype :=
    sInf_le fun _ A => ⟨span A, span_mem, rfl⟩
  Subtype.dense_iff.2 (closure_mono le)

variable {x} in
theorem val_iSup_eq_of_dim_sections_le {L : Type*} [CompleteMetricLattice L]
    (hx : x ∈ finiteDegree M) {y : ℕ → L} (grows : Monotone y)
    (lower : ∀ e, dim (x.sections e) ≤ e * val (y e)) (upper : ∀ e, val (y e) ≤ val x) :
    val (⨆ e, y e) = val x := by
  apply (le_of_tendsto' ((continuous_val.tendsto _).comp (tendsto_atTop_iSup grows)) upper).antisymm
  exact le_of_forall_nat_mul_le_add fun e =>
    calc e * val x = dim (x.sections e) + x.sectionDeficit e := (add_sub_cancel ..).symm
      _ ≤ e * val (⨆ e, y e) + ⨆ e, x.sectionDeficit e := by
        grw [lower, val_mono (le_iSup y e), ← le_ciSup hx e]

theorem denseRange_span : DenseRange fun A : Σ e, M.Sub (Fin e) => span A.2 := by
  refine dense_closure.1 (dense_finiteDegree.mono fun x hx => ?_)
  have rank : val (⨆ e, span (x.sections e)) = val x :=
    val_iSup_eq_of_dim_sections_le hx x.monotone_span_sections (fun _ => dim_le_mul_val_span)
      fun e => val_mono (x.span_sections_le e)
  rw [← eq_of_le_of_val_le (iSup_le x.span_sections_le) rank.ge]
  exact mem_closure_of_tendsto (tendsto_atTop_iSup x.monotone_span_sections)
    (.of_forall fun e => ⟨⟨e, _⟩, rfl⟩)

theorem exists_metricLatticeHom_of_sections {L : Type*} [CompleteMetricLattice L]
    (mass_le : mass L ≤ 1) (g : ∀ e, M.Sub (Fin e) → L) (mono : ∀ e, Monotone (g e))
    (val_eq : ∀ x ∈ finiteDegree M, val (⨆ e, g e (x.sections e)) = val x) :
    ∃ F : MetricLatticeHom (Subbundle M) L, ∀ e A, g e A ≤ F (span A) := by
  obtain ⟨F, eq⟩ := MetricLatticeHom.exists_extension_of_dense dense_finiteDegree
    (fun _ _ le => iSup_mono fun e => mono e ((gc_span_sections e).monotone_u le))
    (mass_le.trans mass_eq_one.ge) val_eq
  refine ⟨F, fun e A => ?_⟩
  rw [eq _ span_mem]
  exact le_iSup_of_le e (mono e ((gc_span_sections e).le_u_l A))

variable (s) in
theorem exists_fibre : ∃ F : MetricLatticeHom (Subbundle M) (M.Sub Unit),
    ∀ e (A : M.Sub (Fin e)), A.map (evalMatrix s e) ≤ F (span A) := by
  refine exists_metricLatticeHom_of_sections
    (by simp) _ (fun _ _ _ => Sub.map_mono _) fun x hx => ?_
  have rank (e) : val ((x.sections e).map (evalMatrix s e)) = val (span (x.sections e)) :=
    x.dim_map_evalMatrix_sections s e
  exact val_iSup_eq_of_dim_sections_le hx (x.monotone_map_evalMatrix_sections s)
    (lower := fun e => rank e ▸ dim_le_mul_val_span)
    (upper := fun e => rank e ▸ val_mono (x.span_sections_le e))

variable (s) in
def fibre : MetricLatticeHom (Subbundle M) (M.Sub Unit) := (exists_fibre s).choose

theorem map_evalMatrix_le_fibre_span : A.map (evalMatrix s e) ≤ fibre s (span A) :=
  (exists_fibre s).choose_spec e A

variable (s e) in
theorem map_evalMatrix_sections_le : (x.sections e).map (evalMatrix s e) ≤ fibre s x :=
  map_evalMatrix_le_fibre_span.trans ((fibre s).mono (x.span_sections_le e))

variable (s) in
theorem dim_fibre : dim (fibre s x) = val x := (fibre s).val_map x

variable {x}

theorem fibre_span : fibre s (span A) = ((span A).sections e).map (evalMatrix s e) :=
  .symm <| eq_of_le_of_dim_le (map_evalMatrix_sections_le ..) <| by
    rw [dim_fibre, dim_map_evalMatrix_sections, (gc_span_sections e).l_u_l_eq_l]

variable (M) in
def const : MetricLatticeHom (M.Sub Unit) (Subbundle M) where
  toFun S := span (S.pow (Fin 1))
  monotone' _ _ le := span_le_span (by simp [map_evalMatrix_pow_one, le])
  val_map _ := val_germ (by simp [map_evalMatrix_pow_one, val_eq_dim])
  map_top := Subtype.ext <| congrArg germ <| funext (map_evalMatrix_pow_one ⊤)

theorem const_mem (S : M.Sub Unit) : const M S ∈ finiteDegree M := span_mem

theorem top_mem_finiteDegree : ⊤ ∈ finiteDegree M := (const M).map_top ▸ const_mem ⊤

theorem bot_mem : ⊥ ∈ finiteDegree M := (const M).map_bot ▸ const_mem ⊥

theorem sections_const (S : M.Sub Unit) : (const M S).sections e = S.pow (Fin e) := by
  have values : span (S.pow (Fin e)) ≤ const M S := span_le_span <| .of_forall fun s => by
    grw [map_evalMatrix_pow_one, Sub.map_pow_le, Sub.pow_unit]
  have dim_le : dim ((const M S).sections e) ≤ dim (S.pow (Fin e)) := by
    grw [sub_nonneg.1 (sectionDeficit_nonneg _), MetricLatticeHom.val_map, dim_pow,
      Fintype.card_fin, val_eq_dim]
  exact (eq_of_le_of_dim_le ((gc_span_sections e).le_u values) dim_le).symm

theorem fibre_const (S : M.Sub Unit) : fibre s (const M S) = S :=
  calc _ = ((const M S).sections 1).map (evalMatrix s 1) := fibre_span
    _ = S := by rw [sections_const, map_evalMatrix_pow_one]

variable (φ : RationalMap K)

def pullback : MetricLatticeHom (Subbundle M) (Subbundle M) :=
  let F : MetricLatticeHom (Subbundle M) (GenericFibre M) :=
    { toFun x := germ fun s => fibre (φ s) x
      monotone' _ _ le := OrderHomClass.mono germ fun _ => (fibre _).mono le
      val_map x := val_germ (.of_forall fun _ => x.dim_fibre _)
      map_top := congrArg germ (funext fun _ => (fibre _).map_top) }
  have mem (x) : F x ∈ (spanLattice M).closure :=
    denseRange_span.induction_on x (isClosed_closure.preimage F.continuous) fun ⟨e, A⟩ =>
      subset_closure <| by
        simpa only [F, fibre_span, map_evalMatrix_map_substitutionMatrix] using!
          germ_mem_spanLattice (((span A).sections e).map (φ.substitutionMatrix e))
  { toFun x := ⟨F x, mem x⟩
    monotone' := F.monotone'
    val_map := F.val_map
    map_top := Subtype.ext F.map_top }

theorem pullback_const : pullback φ (const M S) = const M S :=
  Subtype.ext <| congrArg germ <| funext fun s => by rw [fibre_const, map_evalMatrix_pow_one]

variable (x e) in
theorem map_substitutionMatrix_sections_le :
    (x.sections e).map (φ.substitutionMatrix e) ≤ (pullback φ x).sections _ :=
  (gc_span_sections _).le_u <| OrderHomClass.mono germ fun s =>
    (map_evalMatrix_map_substitutionMatrix φ s _).trans_le (map_evalMatrix_sections_le ..)

theorem fibre_pullback : fibre s (pullback φ x) = fibre (φ s) x := by
  refine denseRange_span.induction_on x
    (isClosed_eq ((fibre s).continuous.comp (pullback φ).continuous) (fibre _).continuous)
    fun ⟨e, A⟩ => ?_
  have le : fibre (φ s) (span A) ≤ fibre s (pullback φ (span A)) := by
    grw [fibre_span, ← map_evalMatrix_map_substitutionMatrix, map_substitutionMatrix_sections_le,
      map_evalMatrix_sections_le]
  exact (eq_of_le_of_val_le le (by simp only [MetricLatticeHom.val_map, le_rfl])).symm

variable (x e) in
theorem sectionDeficit_pullback_le :
    (pullback φ x).sectionDeficit e ≤ φ.degree * x.sectionDeficit e := by
  set y := pullback φ x
  set d := φ.degree
  have rank_le (i) : val (span (x.sections (i / d + 1))) ≤ val (span (y.sections (i + 1))) := by
    grw [← dim_map_evalMatrix_sections (φ .infty), ← dim_map_evalMatrix_sections .infty,
      ← map_evalMatrix_map_substitutionMatrix, map_substitutionMatrix_sections_le]
    exact dim_mono (y.monotone_map_evalMatrix_sections _ (Nat.succ_le_succ (Nat.mul_div_le i d)))
  calc y.sectionDeficit e ≤ y.sectionDeficit (d * e) :=
        y.monotone_sectionDeficit (Nat.le_mul_of_pos_left e φ.degree_pos)
    _ ≤ ∑ i ∈ .range (d * e), (val x - val (span (x.sections (i / d + 1)))) := by
        grw [sectionDeficit_eq_sum, ← rank_le, MetricLatticeHom.val_map]
    _ = d * x.sectionDeficit e := by rw [sectionDeficit_eq_sum, ← Finset.sum_range_mul_div]

theorem pullback_mem_finiteDegree (hx : x ∈ finiteDegree M) : pullback φ x ∈ finiteDegree M :=
  ⟨_, Set.forall_mem_range.2 fun e => (sectionDeficit_pullback_le ..).trans
    (mul_le_mul_of_nonneg_left (le_ciSup hx e) φ.degree.cast_nonneg)⟩

end Subbundle

variable (M) in
abbrev BundleFiltration : Type 1 := RealFiltration (Subbundle M)

end ParabolicBundle
