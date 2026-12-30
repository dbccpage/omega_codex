import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Filtration
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.Parabolic
import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.Subbundle

open Polynomial Filter Topology RankModule MetricLattice RealFiltration
open scoped NNReal

namespace ParabolicBundle

variable {K : Type} [Field K] {M N : RankModule K} {ι : Type} [Fintype ι]

variable (M ι) in
structure ParabolicStructure where
  markedPoint : ι ↪ OnePoint K
  weightedFlag : ι → M.Filtration
  jumpBound : ι → ℕ
  hasIntegerJumps : ∀ v, (weightedFlag v).HasIntegerJumps (jumpBound v)

namespace ParabolicStructure

variable (D : ParabolicStructure M ι)

def totalJumpBound : ℕ := ∑ v, D.jumpBound v

noncomputable def sections (e : ℕ) : M.Sub (Fin e) :=
  parabolicSections D.markedPoint D.weightedFlag (fun v => D.jumpBound v) e

abbrev withBounds {c : ι → ℕ} (le : ∀ v, D.jumpBound v ≤ c v) : ParabolicStructure M ι :=
  ⟨D.markedPoint, D.weightedFlag, c, fun v => (D.hasIntegerJumps v).mono (le v)⟩

section Reduction

variable {O k : Type} [CommRing O] [Algebra O K] [Field k] {σ : O →+* k} {N : RankModule k}
  (r : M.Reduction σ N) (ν : ι ↪ OnePoint k)

noncomputable def reduceTo : ParabolicStructure N ι :=
  ⟨ν, fun v => r.mapFiltration (D.weightedFlag v), D.jumpBound,
    fun v => (D.hasIntegerJumps v).map _⟩

variable {D}

omit [Fintype ι] in
theorem mean_weight_reduceTo (v : ι) :
    ((D.reduceTo r ν).weightedFlag v).mean = (D.weightedFlag v).mean :=
  RealFiltration.mean_map _ _

omit [Fintype ι] in
variable {ν} in
theorem red_sections_le {b : ι → OnePoint O} (h : ∀ v, D.markedPoint v = (b v).map (algebraMap O K))
    (hν : ∀ v, ν v = (b v).map σ) (e : ℕ) :
    r.app (D.sections e) ≤ (D.reduceTo r ν).sections e := by
  refine le_iInf fun v => (r.isLax.monotone (iInf_le _ v)).trans ?_
  simpa only [reduceTo, h, hν] using r.app_parabolicSectionsAt_le (b v)

end Reduction

theorem sections_eq_comap {m : ι → ℕ}
    (top : ∀ v, (D.weightedFlag v).step (D.jumpBound v - m v) = ⊤) (e : ℕ) : D.sections e =
      (ValuedModule.Sub.box fun c : Σ v, Fin (m v) =>
        (D.weightedFlag c.1).step (D.jumpBound c.1 - c.2)).comap
          (jointJetMatrix D.markedPoint m e) := by
  ext x
  rw [ValuedModule.Sub.mem_comap, ValuedModule.Sub.mem_box]
  refine ⟨fun hx c => jet_mem_of_mem_parabolicSectionsAt (RankModule.mem_iInf.1 hx c.1) c.2,
    fun hx => mem_parabolicSections.2 fun v j _ => ?_⟩
  rcases lt_or_ge j (m v) with hj | hj
  · exact hx ⟨v, j, hj⟩
  · exact (D.weightedFlag v).antitone_step (by gcongr) ((top v).ge (ValuedModule.Sub.mem_top _))

theorem sections_mem {𝒲 : M.toValuedModule.SubspaceFamily} (h𝒲 : 𝒲.IsClosedUnderMatrices)
    (top : ⊤ ∈ 𝒲 Unit) (hz : ∀ v, (D.weightedFlag v).StepsIn (𝒲 Unit)) (e : ℕ) :
    D.sections e ∈ 𝒲 (Fin e) := by
  rw [sections, parabolicSections, ← Finset.inf_univ_eq_iInf]
  exact h𝒲.finset_inf top _ fun v _ => h𝒲.comap_mem top _ (h𝒲.box_mem fun j => hz v _)

theorem eventually_isSaturatedAt_sections : ∀ᶠ s in cofinite, IsSaturatedAt D.sections s :=
  (Set.finite_range D.markedPoint).eventually_cofinite_notMem.mono fun _ =>
    isSaturatedAt_parabolicSections

theorem _root_.ParabolicBundle.dim_comap_jointJetMatrix (ν : ι ↪ OnePoint K) {m : ι → ℕ} {e : ℕ}
    (he : ∑ v, m v ≤ e) (B : M.Sub (Σ v, Fin (m v))) :
    dim (B.comap (jointJetMatrix ν m e)) = e - ∑ v, m v + dim B := by
  classical
  obtain ⟨w, onto⟩ := exists_jointJetMatrix_mul_eq_one ν he
  rw [ValuedModule.Sub.comap, dim_infComap, ValuedModule.Sub.map_top_of_mul_eq_one onto, top_sup_eq]
  simp [dim_top, add_sub_right_comm]

theorem dim_sections_of_two_mul_totalJumpBound_le {e : ℕ} (he : 2 * D.totalJumpBound ≤ e) :
    dim (D.sections e) = e - D.totalJumpBound + ∑ v, (D.weightedFlag v).mean := by
  have steps (v) : ∑ j : Fin (2 * D.jumpBound v),
    dim ((D.weightedFlag v).step (D.jumpBound v - j)) =
      D.jumpBound v + (D.weightedFlag v).mean := by
    simp [(D.hasIntegerJumps v).mean_eq_sum, Finset.sum_range, val_eq_dim]
  calc _ = e - ∑ v, 2 * D.jumpBound v + ∑ v, (D.jumpBound v + (D.weightedFlag v).mean) := by
        rw [D.sections_eq_comap (m := (2 * D.jumpBound ·))
            fun v => (D.hasIntegerJumps v).isBounded.top _ (by simp [two_mul]),
          dim_comap_jointJetMatrix _ ((Finset.mul_sum ..).ge.trans he), dim_box]
        simp only [Fintype.sum_sigma, steps]
    _ = _ := by
        simp [totalJumpBound, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

open Subbundle

variable [Infinite K]

theorem val_span_sections (e : ℕ) :
    val (span (D.sections e)) = dim (D.sections e) - dim (D.sections (e - 1)) :=
  val_span_eq_dim_sub D.eventually_isSaturatedAt_sections e

theorem fibre_span_sections {s : OnePoint K} (hs : s ∉ Set.range D.markedPoint) (e : ℕ) :
    fibre s (span (D.sections e)) = (D.sections e).map (evalMatrix s e) := by
  refine (eq_of_le_of_dim_le map_evalMatrix_le_fibre_span ?_).symm
  rw [dim_fibre, val_span_sections]
  exact ((isSaturatedAt_parabolicSections hs).dim_map_evalMatrix e).ge

theorem monotone_span_sections : Monotone fun e => span (D.sections e) :=
  monotone_span D.eventually_isSaturatedAt_sections

noncomputable def harderNarasimhanFiltration : BundleFiltration M :=
  ofInt (m := -D.totalJumpBound) (n := D.totalJumpBound + 1)
    (s := fun c => span (D.sections (D.totalJumpBound - c + 1).toNat))
    (anti := fun _ _ _ => D.monotone_span_sections (by omega))
    (top := CompleteMetricLattice.eq_top_of_mass_le <| by
      rw [show (D.totalJumpBound - -D.totalJumpBound + 1 : ℤ).toNat = 2 * D.totalJumpBound + 1 by omega,
        val_span_sections, D.dim_sections_of_two_mul_totalJumpBound_le (by omega),
        D.dim_sections_of_two_mul_totalJumpBound_le (by omega)]
      simp [Subbundle.mass_eq_one])
    (bot := CompleteMetricLattice.eq_bot_of_val_nonpos <| by
      rw [val_span_sections,
        show (D.totalJumpBound - (D.totalJumpBound + 1) + 1 : ℤ).toNat = 0 by omega, sub_self])

noncomputable def harderNarasimhanAt (s : OnePoint K) : M.Filtration :=
  D.harderNarasimhanFiltration.map (fibre s)

theorem hasIntegerJumps_harderNarasimhanFiltration :
    D.harderNarasimhanFiltration.HasIntegerJumps D.totalJumpBound := hasIntegerJumps_ofInt ..

theorem hasIntegerJumps_harderNarasimhanAt (s : OnePoint K) :
    (D.harderNarasimhanAt s).HasIntegerJumps D.totalJumpBound :=
  D.hasIntegerJumps_harderNarasimhanFiltration.map _

theorem step_harderNarasimhanFiltration (j : ℕ) :
    D.harderNarasimhanFiltration.step (D.totalJumpBound - j) = span (D.sections (j + 1)) :=
  congrArg (fun e => span (D.sections e)) (by simp)

theorem step_harderNarasimhanAt_of_notMem {s : OnePoint K} (hs : s ∉ Set.range D.markedPoint)
    (j : ℕ) : (D.harderNarasimhanAt s).step (D.totalJumpBound - j) = (D.sections (j + 1)).map
    (evalMatrix s _) := by
  rw [harderNarasimhanAt, step_map, step_harderNarasimhanFiltration, D.fibre_span_sections hs]

theorem dim_sections_eq_sum (s : OnePoint K) (e : ℕ) :
    dim (D.sections e) =
      ∑ j ∈ Finset.range e, dim ((D.harderNarasimhanAt s).step (D.totalJumpBound - j)) := by
  simp only [harderNarasimhanAt, step_map, step_harderNarasimhanFiltration, dim_fibre,
    dim_eq_sum_val_span D.eventually_isSaturatedAt_sections]

theorem mean_harderNarasimhanAt (s : OnePoint K) :
    (D.harderNarasimhanAt s).mean = ∑ v, (D.weightedFlag v).mean :=
  calc _ = dim (D.sections (2 * D.totalJumpBound)) - D.totalJumpBound := by
        simp [(D.hasIntegerJumps_harderNarasimhanAt s).mean_eq_sum, D.dim_sections_eq_sum s,
          val_eq_dim]
    _ = ∑ v, (D.weightedFlag v).mean := by
      rw [D.dim_sections_of_two_mul_totalJumpBound_le le_rfl]
      push_cast
      ring

theorem _root_.RealFiltration.HasIntegerJumps.smul_le {L : Type*} [CompleteMetricLattice L]
    {x y : RealFiltration L} {R : ℕ} (hx : x.HasIntegerJumps R) {c : ℝ≥0} (ne : c ≠ 0)
    (le : ∀ j : ℕ, x.step (R - j) ≤ y.step (c * (R - j))) : c • x ≤ y := fun a => by
  rw [step_smul ne]
  obtain high | low := lt_or_ge (R : ℝ) (a / c)
  · simp [hx.isBounded.bot _ high]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌈a / c⌉ + j = R := Int.le.dest (Int.ceil_le.2 (mod_cast low))
  have ceil_eq : (⌈a / c⌉ : ℝ) = R - j := eq_sub_of_add_eq (mod_cast hj)
  have level : a ≤ c * (R - j) :=
    (div_le_iff₀' (by positivity)).1 ((Int.le_ceil _).trans_eq ceil_eq)
  grw [← hx.step_ceil, ceil_eq, le, y.antitone_step level]

variable {e : ℕ} {c : ℝ}

theorem map_evalMatrix_le_step_harderNarasimhanAt (s : OnePoint K) (hc : c ≤ D.totalJumpBound - e) :
    (D.sections (e + 1)).map (evalMatrix s _) ≤ (D.harderNarasimhanAt s).step c :=
  have slope : ⌈c⌉ ≤ D.totalJumpBound - e := Int.ceil_le.2 (mod_cast hc)
  map_evalMatrix_le_fibre_span.trans ((fibre s).mono (D.monotone_span_sections (by omega)))

section Naturality

variable {κ : Type} [Fintype κ] (f : M.Hom N) {φ : RationalMap K} {j : κ → ι} {m : κ → ℕ}

variable (j m) in
noncomputable def comap (ν : κ ↪ OnePoint K) : ParabolicStructure N κ :=
  ⟨ν, fun w => (m w : ℝ≥0) • f.mapFiltration (D.weightedFlag (j w)), _,
    fun _ => ((D.hasIntegerJumps _).map _).natCast_smul _⟩

variable {ν : κ ↪ OnePoint K} (cover : φ.HasFibres ν D.markedPoint j m)
include cover

omit [Infinite K] in
theorem map_sections_le_sections_comap (i : ℕ) :
    (f.app (D.sections (i + 1))).map (φ.substitutionMatrix _) ≤
      (D.comap f j m ν).sections (φ.degree * i + 1) := by
  refine le_iInf fun w => ?_
  let D' := D.comap f j m ν
  let y := f.mapFiltration (D.weightedFlag (j w))
  let below := parabolicSectionsAt (D.markedPoint (j w)) y (D.jumpBound (j w)) (i + 1)
  have mapped : f.app (D.sections (i + 1)) ≤ below :=
    (red_sections_le f.toReduction (b := D.markedPoint)
      (by simp) (by simp) (i + 1)).trans (iInf_le _ _)
  calc (f.app (D.sections (i + 1))).map (φ.substitutionMatrix _)
    _ ≤ below.map (φ.substitutionMatrix _) := by grw [mapped]
    _ ≤ parabolicSectionsAt (ν w) ((m w : ℝ≥0) • y) (m w * D.jumpBound (j w)) _ :=
        map_substitutionMatrix_parabolicSectionsAt_le φ (cover.pos w) (cover.le_multiplicity w)
    _ = parabolicSectionsAt (D'.markedPoint w) (D'.weightedFlag w) (D'.jumpBound w) _ := by
        simp [D', comap, y]

theorem harderNarasimhanAt_comap (s) :
    (D.comap f j m ν).harderNarasimhanAt s =
      (φ.degree : ℝ≥0) • f.mapFiltration (D.harderNarasimhanAt (φ s)) := by
  set D' := D.comap f j m ν
  have mean_eq : ∑ w, (D'.weightedFlag w).mean = φ.degree * ∑ v, (D.weightedFlag v).mean := by
    simp [D', comap, mean_smul, f.mean_mapFiltration, ← cover.sum_eq]
  refine (eq_of_le_of_mean_le ?_
    (by simp [mean_smul, f.mean_mapFiltration, mean_harderNarasimhanAt, mean_eq])).symm
  refine ((D.hasIntegerJumps_harderNarasimhanAt _).map _).smul_le (by simp [φ.degree_pos.ne'])
    fun i => ?_
  let g (A : M.Sub (Fin (i + 1))) := (f.app A).map (φ.substitutionMatrix _)
  have values (A t) : (g A).map (evalMatrix t _) = f.app (A.map (evalMatrix (φ t) _)) := by
    rw [map_evalMatrix_map_substitutionMatrix, f.app_map]
  let Γ := D.sections (i + 1)
  let B := (span Γ).sections (i + 1)
  have span_le : span (g B) ≤ span (g Γ) :=
    span_le_span <| cover.eventually_notMem.mono fun t off => by
      rw [values, values, ← fibre_span, D.fibre_span_sections off]
  have level : φ.degree * (D.totalJumpBound - i : ℝ) = D'.totalJumpBound - (φ.degree * i : ℕ) := by
    simp [D', comap, totalJumpBound, cover.sum_eq (D.jumpBound ·), mul_sub]
  calc f.app (fibre (φ s) (D.harderNarasimhanFiltration.step (D.totalJumpBound - i)))
    _ = (g B).map (evalMatrix s _) := by rw [values, step_harderNarasimhanFiltration, fibre_span]
    _ ≤ fibre s (span (g B)) := map_evalMatrix_le_fibre_span
    _ ≤ fibre s (span (D'.sections (φ.degree * i + 1))) :=
        (fibre s).mono (span_le.trans (span_mono (D.map_sections_le_sections_comap f cover i)))
    _ = fibre s (D'.harderNarasimhanFiltration.step (φ.degree * (D.totalJumpBound - i))) := by
        rw [level, step_harderNarasimhanFiltration]

end Naturality

theorem stepsIn_harderNarasimhanAt_of_notMem {𝒲 : M.toValuedModule.SubspaceFamily}
    (h𝒲 : 𝒲.IsClosedUnderMatrices)
    (top : ⊤ ∈ 𝒲 Unit) (hz : ∀ v, (D.weightedFlag v).StepsIn (𝒲 Unit)) {s : OnePoint K}
    (hs : s ∉ Set.range D.markedPoint) : (D.harderNarasimhanAt s).StepsIn (𝒲 Unit) := by
  intro a
  change fibre s (span _) ∈ _
  rw [D.fibre_span_sections hs]
  exact h𝒲.map _ _ (D.sections_mem h𝒲 top hz _)

end ParabolicStructure

end ParabolicBundle
