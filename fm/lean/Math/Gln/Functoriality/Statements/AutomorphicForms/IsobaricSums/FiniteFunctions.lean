import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
section
open MeasureTheory Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.Sect1
section rf
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
def IsRightFiniteContinuous (F : X → ℂ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (c e : ι → X → ℂ), (∀ j, Continuous (e j)) ∧
  ∀ x k, F (x * k) = ∑ j, c j k * e j x
theorem IsRightFiniteContinuous.cont {F : X → ℂ} (h : IsRightFiniteContinuous F) : Continuous F := by
  obtain ⟨ι, _, c, e, he, h⟩ := h
  have : F = fun x => ∑ j, c j 1 * e j x := funext fun x => by rw [← h, mul_one]
  rw [this]; fun_prop
theorem IsRightFiniteContinuous.comp {Y : Type} [Group Y] [TopologicalSpace Y] {F : X → ℂ} (h : IsRightFiniteContinuous F) (q : Y →* X) (hq : Continuous q) :
    IsRightFiniteContinuous fun y => F (q y) := by
  obtain ⟨ι, _, c, e, he, h⟩ := h
  exact ⟨ι, inferInstance, fun j k => c j (q k), fun j x => e j (q x), fun j => (he j).comp hq,
    fun x k => by simp only [map_mul, h]⟩
theorem IsRightFiniteContinuous.const (z : ℂ) : IsRightFiniteContinuous fun _ : X => z :=
  ⟨Unit, inferInstance, fun _ _ => z, fun _ _ => 1, fun _ => continuous_const, fun x k => by simp⟩
theorem IsRightFiniteContinuous.plus {F F' : X → ℂ} (h : IsRightFiniteContinuous F) (h' : IsRightFiniteContinuous F') : IsRightFiniteContinuous fun x => F x + F' x := by
  obtain ⟨ι, _, c, e, he, h⟩ := h
  obtain ⟨ι', _, c', e', he', h'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim e e', ?_, fun x k => ?_⟩
  · rintro (j | j)
    exacts [he j, he' j]
  · simp [h, h', Fintype.sum_sum_type]
theorem IsRightFiniteContinuous.times {F F' : X → ℂ} (h : IsRightFiniteContinuous F) (h' : IsRightFiniteContinuous F') : IsRightFiniteContinuous fun x => F x * F' x := by
  obtain ⟨ι, _, c, e, he, h⟩ := h
  obtain ⟨ι', _, c', e', he', h'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun j k => c j.1 k * c' j.2 k, fun j x => e j.1 x * e' j.2 x,
    fun j => (he _).mul (he' _), fun x k => ?_⟩
  simp only [h, h', Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
theorem IsRightFiniteContinuous.star {F : X → ℂ} (h : IsRightFiniteContinuous F) : IsRightFiniteContinuous fun x => star (F x) := by
  obtain ⟨ι, _, c, e, he, h⟩ := h
  exact ⟨ι, inferInstance, fun j k => Star.star (c j k), fun j x => Star.star (e j x), fun j => (he j).star,
    fun x k => by simp [h]⟩
theorem isRightFiniteContinuous_entry {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι] (φ : 𝕜 →+* ℂ) (hφ : Continuous φ) (a b : ι) :
    IsRightFiniteContinuous fun g : GL ι 𝕜 => φ (g.val a b) :=
  ⟨ι, inferInstance, fun j k => φ (k.val j b), fun j x => φ (x.val a j),
    fun j => hφ.comp ((Units.continuous_val (M := Matrix ι ι 𝕜)).matrix_elem a j), fun x k => by
      simp [Matrix.mul_apply, mul_comm]⟩
variable [CompactSpace X]
theorem isRightFiniteContinuous_indicator_coset (U : Subgroup X) (hU : IsOpen (U : Set X)) (x₀ : X) : IsRightFiniteContinuous fun x => if x₀⁻¹ * x ∈ U then 1 else 0 := by
  have : Finite (X ⧸ U) := U.quotient_finite_of_isOpen hU
  have := Fintype.ofFinite (X ⧸ U)
  refine ⟨X ⧸ U, inferInstance, fun j k => if j = (k : X ⧸ U) then 1 else 0,
    fun j x => if x₀⁻¹ * (x * j.out) ∈ U then 1 else 0, fun j => ?_, fun x k => ?_⟩
  · have hc : IsClopen {x : X | x₀⁻¹ * (x * j.out) ∈ U} :=
      IsClopen.preimage ⟨U.isClosed_of_isOpen hU, hU⟩ (f := fun x : X => x₀⁻¹ * (x * j.out)) (by fun_prop)
    refine Continuous.if ?_ continuous_const continuous_const
    rw [hc.frontier_eq]; simp
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U k
    rw [hu, ← mul_assoc x, ← mul_assoc x₀⁻¹ (x * k)]
    simp only [U.mul_mem_cancel_right u.2]
variable (X) in
def algF : StarSubalgebra ℂ C(X, ℂ) where
  carrier := {F | IsRightFiniteContinuous F}
  mul_mem' h h' := IsRightFiniteContinuous.times h h'
  add_mem' h h' := IsRightFiniteContinuous.plus h h'
  algebraMap_mem' z := IsRightFiniteContinuous.const (X := X) z
  star_mem' h := IsRightFiniteContinuous.star h
theorem dense (sep : ∀ x y : X, x ≠ y → ∃ F, IsRightFiniteContinuous F ∧ F x ≠ F y) (σ : C(X, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F, IsRightFiniteContinuous F ∧ ∀ x, ‖F x - σ x‖ ≤ ε := by
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (algF X) fun x y hxy => by
    obtain ⟨F, hF, ne⟩ := sep x y hxy
    exact ⟨F, ⟨⟨F, hF.cont⟩, hF, rfl⟩, ne⟩
  have m : σ ∈ closure (algF X : Set C(X, ℂ)) := by
    have : σ ∈ (algF X).topologicalClosure := h ▸ StarSubalgebra.mem_top
    exact this
  obtain ⟨F, hF, d⟩ := Metric.mem_closure_iff.1 m ε hε
  refine ⟨F, hF, fun x => ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist x).trans d.le
theorem nonzero [T2Space X] (sep : ∀ x y : X, x ≠ y → ∃ F, IsRightFiniteContinuous F ∧ F x ≠ F y) {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (a : Z → ℂ) (ha : Continuous a) (ρ : Z → X) (hρ : Continuous ρ) (z₀ : Z) (h0 : a z₀ ≠ 0)
    (h1 : ∀ z, ρ z = ρ z₀ → a z = a z₀) : ∃ F, IsRightFiniteContinuous F ∧ ∫ z, a z * F (ρ z) ∂μ ≠ 0 := by
  have it : ∀ {g : Z → ℂ}, Continuous g → Integrable g μ := fun hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c0 : IsClosed (ρ '' {z | (a z / a z₀).re ≤ 0}) :=
    ((isClosed_le (by fun_prop) continuous_const).isCompact.image hρ).isClosed
  obtain ⟨σ, s0, s1, s2⟩ := exists_continuous_zero_one_of_isClosed c0 (isClosed_singleton (x := ρ z₀)) (by
    rw [Set.disjoint_singleton_right]
    rintro ⟨z, hz, e⟩
    simp only [Set.mem_ofPred_eq, h1 z e, div_self h0, one_re] at hz
    linarith)
  have pos : 0 < ∫ z, (a z / a z₀).re * σ (ρ z) ∂μ := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z₀) (by fun_prop)
      (HasCompactSupport.of_compactSpace _) (fun z => ?_) ?_
    · by_cases h : (a z / a z₀).re ≤ 0
      · simp [s0 ⟨z, h, rfl⟩]
      · exact mul_nonneg (not_le.1 h).le (s2 _).1
    · simp [div_self h0, s1 (Set.mem_singleton _)]
  have nz : ∫ z, a z * (σ (ρ z) : ℂ) ∂μ ≠ 0 := fun h => by
    have e : ∫ z, a z / a z₀ * (σ (ρ z) : ℂ) ∂μ = 0 := by
      simp only [div_mul_eq_mul_div, integral_div, h, zero_div]
    have := integral_re (𝕜 := ℂ) (μ := μ) (it (g := fun z => a z / a z₀ * (σ (ρ z) : ℂ)) (by fun_prop))
    rw [e] at this
    simp only [RCLike.re_to_complex, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_re] at this
    linarith
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC z₀ trivial)
  set η := ‖∫ z, a z * (σ (ρ z) : ℂ) ∂μ‖ with hη
  have η0 : 0 < η := norm_pos_iff.2 nz
  have D0 : 0 < C * μ.real Set.univ + 1 := by positivity
  obtain ⟨F, hF, d⟩ := dense sep ⟨fun x => (σ x : ℂ), by fun_prop⟩ (div_pos η0 D0)
  refine ⟨F, hF, fun h => ?_⟩
  have cF := hF.cont
  have b : ‖∫ z, (a z * F (ρ z) - a z * (σ (ρ z) : ℂ)) ∂μ‖ ≤ C * (η / (C * μ.real Set.univ + 1)) * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => by
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hC z trivial) (d _) (norm_nonneg _) C0)
  rw [integral_sub (it (by fun_prop)) (it (by fun_prop)), h, zero_sub, norm_neg, ← hη] at b
  have e : C * (η / (C * μ.real Set.univ + 1)) * μ.real Set.univ = η - η / (C * μ.real Set.univ + 1) := by
    field_simp; ring
  have := div_pos η0 D0
  linarith
end rf
end IsobaricSumTheory.Sect1
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory.Sect2
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.NumberFieldFlath (cA cA_jF_eq_self cA_jF_eq_one_of_ne mem_adelicCompact_iff_components jF_mem_KA_of_integral adelicGL_ext₃)
open IsobaricSumTheory.Sect1
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem continuous_finitePlaceComponent (v : Pl K) : Continuous (cA (n := n) v) := (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v).comp continuous_snd
abbrev AmbientProductGroup (n : ℕ) (S : Set (Pl K)) := ArchimedeanGL₃ K n × ∀ v : S, GL (Fin n) (AdelicSymplecticBasics.Fv K v.1)
def maxCompactToAmbient (n : ℕ) (S : Set (Pl K)) : StandardMaximalCompactAdelic K n →* AmbientProductGroup n S :=
  ((MonoidHom.fst _ _).prod (MonoidHom.pi fun v : S => cA v.1)).comp (StandardMaximalCompactAdelic K n).subtype
theorem maxCompactToAmbient_cont (S : Set (Pl K)) : Continuous (maxCompactToAmbient n S) :=
  (continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun v => (continuous_finitePlaceComponent v.1).comp continuous_subtype_val)
theorem maxCompactToAmbient_one {S : Set (Pl K)} {k : StandardMaximalCompactAdelic K n} : maxCompactToAmbient n S k = 1 ↔ k.1.1 = 1 ∧ ∀ v ∈ S, cA v k.1 = 1 := by
  rw [Prod.ext_iff, funext_iff]
  exact and_congr Iff.rfl ⟨fun h v hv => h ⟨v, hv⟩, fun h v => h v.1 v.2⟩
theorem compactSpace_maxCompact : CompactSpace (StandardMaximalCompactAdelic K n) := isCompact_iff_compactSpace.1 AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄
theorem compactSpace_range_maxCompactToAmbient (S : Set (Pl K)) : CompactSpace (maxCompactToAmbient n S).range := by
  have := compactSpace_maxCompact (K := K) (n := n)
  exact isCompact_iff_compactSpace.1 (isCompact_range (maxCompactToAmbient_cont S))
theorem sepX (S : Set (Pl K)) (x y : (maxCompactToAmbient n S).range) (h : x ≠ y) : ∃ F, IsRightFiniteContinuous F ∧ F x ≠ F y := by
  have := compactSpace_range_maxCompactToAmbient (n := n) S
  by_contra hc
  push Not at hc
  refine h (Subtype.ext (Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) (funext fun v => ?_)))
  · refine Units.ext (Matrix.ext fun a b => ofReal_injective ?_)
    exact hc _ ((isRightFiniteContinuous_entry ofRealHom continuous_ofReal a b).comp ((Pi.evalMonoidHom _ w).comp ((MonoidHom.fst _ _).comp
      ((MonoidHom.fst _ _).comp (maxCompactToAmbient n S).range.subtype)))
      ((continuous_apply w).comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))))
  · refine Units.ext (Matrix.ext fun a b => ?_)
    exact hc _ ((isRightFiniteContinuous_entry (RingHom.id ℂ) continuous_id a b).comp ((Pi.evalMonoidHom _ w).comp ((MonoidHom.snd _ _).comp
      ((MonoidHom.fst _ _).comp (maxCompactToAmbient n S).range.subtype)))
      ((continuous_apply w).comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))))
  · by_contra ne
    have n1 : (x.1.2 v)⁻¹ * y.1.2 v ≠ 1 := fun e => ne (inv_mul_eq_one.1 e)
    haveI : T1Space (GL (Fin n) (AdelicSymplecticBasics.Fv K v.1)) := T2Space.t1Space
    obtain ⟨a, ha⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (isOpen_compl_singleton.mem_nhds (Ne.symm n1))
    let p : (maxCompactToAmbient n S).range →* GL (Fin n) (AdelicSymplecticBasics.Fv K v.1) :=
      (Pi.evalMonoidHom _ v).comp ((MonoidHom.snd _ _).comp (maxCompactToAmbient n S).range.subtype)
    have pc : Continuous p := (continuous_apply v).comp (continuous_snd.comp continuous_subtype_val)
    have := hc _ (isRightFiniteContinuous_indicator_coset ((SymplecticTransfer.PrincipalCongruenceSubgroupGL v.1 (Fin n) a).comap p) ((SymplecticTransfer.principalCongruenceSubgroupGL_open a).preimage pc) x)
    have n2 : x⁻¹ * y ∉ (SymplecticTransfer.PrincipalCongruenceSubgroupGL v.1 (Fin n) a).comap p := fun e => ha _ e rfl
    simp [n2] at this
theorem fixed {S : Set (Pl K)} {ψ : Fa K n} (hc : Continuous ψ) (hf : ∀ v ∉ S, IsSphericalAtPlace v ψ) {u : G K n} (hu : u ∈ StandardMaximalCompactAdelic K n)
    (u1 : u.1 = 1) (uS : ∀ v ∈ S, cA v u = 1) (g : G K n) : ψ (g * u) = ψ g := by
  have st : ∀ S' : Finset (Pl K), ∃ w ∈ StandardMaximalCompactAdelic K n, w.1 = 1 ∧ (∀ v, v ∈ S ∨ v ∈ S' → cA v w = 1) ∧ ψ (g * w) = ψ (g * u) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty => exact ⟨u, hu, u1, by simpa using uS, rfl⟩
    | insert v S' hv ih =>
      obtain ⟨w, h1, h2, h3, h4⟩ := ih
      by_cases e : v ∈ S
      · refine ⟨w, h1, h2, fun v' h => h3 v' ?_, h4⟩
        rcases h with h | h
        · exact .inl h
        · rcases Finset.mem_insert.1 h with rfl | h
          exacts [.inl e, .inr h]
      · have m : (cA v w)⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := inv_mem ((mem_adelicCompact_iff_components.1 h1).2 v)
        refine ⟨w * finitePlaceEmbeddingGL v (cA v w)⁻¹, mul_mem h1 (jF_mem_KA_of_integral m), by simp [h2, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst], fun v' h => ?_, ?_⟩
        · by_cases e' : v' = v
          · subst e'; rw [map_mul, cA_jF_eq_self, mul_inv_cancel]
          · rw [map_mul, cA_jF_eq_one_of_ne e', mul_one]
            exact h3 v' (h.imp id fun h => (Finset.mem_insert.1 h).resolve_left e')
        · rw [← h4, ← mul_assoc]; exact congrFun (hf v e _ m) (g * w)
  by_contra ne
  have cp : IsCompact ((StandardMaximalCompactAdelic K n : Set (G K n)) ∩ ({w | w.1 = 1} ∩ {w | ψ (g * w) = ψ (g * u)})) :=
    AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄.inter_right ((isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq (hc.comp (continuous_const.mul continuous_id)) continuous_const))
  obtain ⟨S', hS⟩ := cp.elim_finite_subcover (fun v : Pl K => {w | cA v w ≠ 1})
    (fun v => isOpen_ne_fun (continuous_finitePlaceComponent v) continuous_const) (by
      rintro w ⟨-, h1, h2⟩
      by_contra hn
      simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at hn
      have : w = 1 := adelicGL_ext₃ h1 fun v => by rw [hn v, map_one]
      subst this
      exact ne (by simpa using Eq.symm h2))
  obtain ⟨w, h1, h2, h3, h4⟩ := st S'
  obtain ⟨v, hv, h⟩ := Set.mem_iUnion₂.1 (hS ⟨h1, h2, h4⟩)
  exact h (h3 v (.inr hv))
theorem expand {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (S : Set H) {ψ : H → ℂ} (hc : Continuous ψ)
    (h : IsRightTranslationFinite S ψ) : ∃ (d : ℕ) (t : Fin d → H) (c : Fin d → H → ℂ), (∀ j, Continuous (c j)) ∧
      ∀ k ∈ S, ∀ g, ψ (g * k) = ∑ j, c j k * ψ (g * t j) := by
  have e : (fun k => rt k ψ) '' S = Set.range fun k : S => rt k.1 ψ := Set.image_eq_range _ _
  unfold IsRightTranslationFinite at h
  rw [e] at h
  obtain ⟨d, t, c, h⟩ := SymplecticTransfer.E4.exists_lagrange_dual_expansion fun k : S => rt k.1 ψ
  refine ⟨d, fun j => (t j).1, fun j k => (c j).sum fun x a => a * ψ (x * k), fun j => ?_, fun k hk g => ?_⟩
  · unfold Finsupp.sum; fun_prop
  · have := congrFun (h (rt k ψ) (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)) g
    simpa [rt] using this
theorem finite_translates_of_sum {H ι : Type} [Group H] [Fintype ι] (S : Set H) {f : H → ℂ} (e : ι → H → ℂ)
    (h : ∀ k ∈ S, ∃ c : ι → ℂ, ∀ g, f (g * k) = ∑ j, c j * e j g) : IsRightTranslationFinite S f := by
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range e)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨c, hc⟩ := h k hk
  have : rt k f = ∑ j, c j • e j := funext fun g => by simpa [rt] using hc g
  beta_reduce
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
section par
variable {r : ℕ} {m : Fin r → ℕ}
theorem levi_closed {A Y : Type} [CommRing A] [TopologicalSpace A] [T2Space A] [TopologicalSpace Y]
    {p : Y → GL (Fin (∑ i, m i)) A} {l : ∀ i, Y → GL (Fin (m i)) A} (hp : Continuous p) (hl : ∀ i, Continuous (l i)) :
    IsClosed {z | HasLeviBlocks (p z) fun i => l i z} := by
  simp only [HasLeviBlocks, Matrix.BlockTriangular, Set.ofPred_and, Set.ofPred_forall]
  have c1 := Units.continuous_val.comp hp
  exact (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (c1.matrix_elem a b) continuous_const).inter (isClosed_iInter fun i => isClosed_iInter fun a =>
      isClosed_iInter fun b => isClosed_eq (c1.matrix_elem _ _) ((Units.continuous_val.comp (hl i)).matrix_elem a b))
theorem isClosed_leviComponent_graph : IsClosed {z : G K (∑ i, m i) × ∀ i, G K (m i) | HasAdelicLeviComponent z.1 z.2} := by
  simp only [HasAdelicLeviComponent, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun w => levi_closed ?_ fun i => ?_).inter ((isClosed_iInter fun w => levi_closed ?_ fun i => ?_).inter
    (levi_closed ?_ fun i => ?_)) <;> fun_prop
theorem levi_one {A : Type} [CommRing A] {l : ∀ i, GL (Fin (m i)) A} (h : HasLeviBlocks 1 l) (i : Fin r) : l i = 1 :=
  Units.ext (Matrix.ext fun a b => by rw [← h.2]; simp [Matrix.one_apply])
theorem leviComponent_eq_one_of_component_eq_one {p : G K (∑ i, m i)} {l : ∀ i, G K (m i)} (h : HasAdelicLeviComponent p l) (i : Fin r) :
    (p.1 = 1 → (l i).1 = 1) ∧ ∀ v, cA v p = 1 → cA v (l i) = 1 := by
  refine ⟨fun e => Prod.ext (funext fun w => ?_) (funext fun w => ?_), fun v e => ?_⟩
  · have := h.1 w; rw [e] at this; exact levi_one this i
  · have := h.2.1 w; rw [e] at this; exact levi_one this i
  · refine Units.ext (Matrix.ext fun a b => ?_)
    have e1 := congrArg (fun x : GL _ _ => x.val (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩)) e
    have e2 : (cA v (l i)).val a b = (cA v p).val (finSigmaFinEquiv ⟨i, a⟩) (finSigmaFinEquiv ⟨i, b⟩) :=
      congrArg (ev v) (h.2.2.2 i a b).symm
    rw [e2, e]; simp [Matrix.one_apply]
end par
end IsobaricSumTheory.Sect2
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.NumberFieldFlath (cA cA_jF_eq_self cA_jF_eq_one_of_ne mem_adelicCompact_iff_components jF_mem_KA_of_integral adelicGL_ext₃)
open IsobaricSumTheory.Sect1 IsobaricSumTheory.Sect2
namespace Sect3
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem isTopologicalGroup_subgroup_prod {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A]
    [IsTopologicalGroup B] (Γ : Subgroup (A × B)) : IsTopologicalGroup Γ := inferInstance
theorem firstCountableTopology_pi_prod_subtype {A : Type} {B : Fin r → Type} [TopologicalSpace A] [∀ i, TopologicalSpace (B i)] [SecondCountableTopology A]
    [∀ i, SecondCountableTopology (B i)] (p : Set A) : FirstCountableTopology ((∀ i, B i) × p) := by
  have : SecondCountableTopology ((∀ i, B i) × p) := inferInstance
  infer_instance
theorem exists_compact_subgroup_leviComponent (hB : Bas) (hL : Lev) (hm : ∀ i, 0 < m i) : ∃ Γ : Subgroup (StandardMaximalCompactAdelic K (∑ i, m i) × ∀ i, G K (m i)),
    CompactSpace Γ ∧ ∀ z, z ∈ Γ ↔ HasAdelicLeviComponent z.1.1 z.2 := by
  obtain ⟨l1, l2, l3, -, l5, l6, -⟩ := hL hB K r m hm
  have := compactSpace_maxCompact (K := K) (n := ∑ i, m i)
  refine ⟨⟨⟨⟨{z | HasAdelicLeviComponent z.1.1 z.2}, fun ha hb => l5 _ _ _ _ ha hb⟩, ?_⟩, fun ha => (l6 _ _ ha).1⟩, ?_, fun z => Iff.rfl⟩
  · have := l1 1; rwa [l3] at this
  · refine isCompact_iff_compactSpace.1 ((isCompact_univ.prod (isCompact_univ_pi fun i =>
      AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄ (K := K) (n := m i))).of_isClosed_subset ?_ fun z hz => ⟨trivial, fun i _ => (l6 _ _ hz).2.2.1 z.1.2 i⟩)
    exact isClosed_leviComponent_graph.preimage (f := fun z : StandardMaximalCompactAdelic K (∑ i, m i) × ∀ i, G K (m i) => (z.1.1, z.2)) (by fun_prop)
theorem exists_compact_group_leviComponent_hom (hB : Bas) (hL : Lev) (hm : ∀ i, 0 < m i) : ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ)
    (_ : IsTopologicalGroup Γ) (_ : CompactSpace Γ) (jj : Γ →* StandardMaximalCompactAdelic K (∑ i, m i)) (ll : Γ →* ∀ i, G K (m i)),
    Continuous jj ∧ Continuous ll ∧ (∀ z, HasAdelicLeviComponent (jj z).1 (ll z)) ∧ ∀ κ l, HasAdelicLeviComponent κ.1 l → ∃ z, jj z = κ ∧ ll z = l := by
  obtain ⟨Γ, c, h⟩ := exists_compact_subgroup_leviComponent (K := K) hB hL hm
  exact ⟨Γ, inferInstance, inferInstance, isTopologicalGroup_subgroup_prod Γ, c, (MonoidHom.fst _ _).comp Γ.subtype,
    (MonoidHom.snd _ _).comp Γ.subtype, continuous_fst.comp continuous_subtype_val,
    continuous_snd.comp continuous_subtype_val, fun z => (h _).1 z.2, fun κ l e => ⟨⟨(κ, l), (h _).2 e⟩, rfl, rfl⟩⟩
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] (μ : Measure Γ)
  (jj : Γ →* StandardMaximalCompactAdelic K (∑ i, m i)) (ll : Γ →* ∀ i, G K (m i)) (ψ : ∀ i, G K (m i) → ℂ)
def averagedInducedSection (e : StandardMaximalCompactAdelic K (∑ i, m i) → ℂ) (y : ∀ i, G K (m i)) (k : StandardMaximalCompactAdelic K (∑ i, m i)) : ℂ :=
  exp (∑ i, rho m i * LogAbsDet (y i)) * ∫ z : Γ, (∏ i, ψ i (y i * ll z i)) * e ((jj z)⁻¹ * k) ∂μ
variable [BorelSpace Γ] [CompactSpace Γ] [μ.IsHaarMeasure]
theorem integrable_of_continuous_compactGroup {g : Γ → ℂ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem exists_continuous_extend_averagedInducedSection (hB : Bas) (hL : Lev) (hE : Ext) (hm : ∀ i, 0 < m i) (hj : Continuous jj) (hl : Continuous ll)
    (hΓ : ∀ κ l, HasAdelicLeviComponent κ.1 l → ∃ z, jj z = κ ∧ ll z = l)
    (hψ : ∀ i, Continuous (ψ i)) (e : StandardMaximalCompactAdelic K (∑ i, m i) → ℂ) (he : Continuous e) :
    ∃ f : Fa K (∑ i, m i), Continuous f ∧ ∀ p y (k : StandardMaximalCompactAdelic K _), HasAdelicLeviComponent p y → f (p * k.1) = averagedInducedSection μ jj ll ψ e y k := by
  have := compactSpace_maxCompact (K := K) (n := ∑ i, m i)
  have lc : ∀ i, Continuous (LogAbsDet : G K (m i) → ℝ) := fun i => (hB K (m i)).1
  have i2 : ∀ n, LocallyCompactSpace (G K n) := fun n => inferInstance
  have i5 : FirstCountableTopology ((∀ i, G K (m i)) × StandardMaximalCompactAdelic K (∑ i, m i)) :=
    firstCountableTopology_pi_prod_subtype (B := fun i => G K (m i)) (StandardMaximalCompactAdelic K (∑ i, m i) : Set (G K (∑ i, m i)))
  have i6 : LocallyCompactSpace (∀ i, G K (m i)) := Pi.locallyCompactSpace_of_finite
  have i7 : LocallyCompactSpace (StandardMaximalCompactAdelic K (∑ i, m i)) := AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄.isClosed.locallyCompactSpace
  have i8 : LocallyCompactSpace ((∀ i, G K (m i)) × StandardMaximalCompactAdelic K (∑ i, m i)) := Prod.locallyCompactSpace _ _
  refine hE hB hL K r m hm _ ?_ fun κ l y k h => ?_
  · have := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun (x : (∀ i, G K (m i)) × StandardMaximalCompactAdelic K (∑ i, m i)) (z : Γ) => (∏ i, ψ i (x.1 i * ll z i)) * e ((jj z)⁻¹ * x.2))
      (by unfold Function.uncurry; fun_prop) isCompact_univ
    simp only [Measure.restrict_univ] at this
    exact Continuous.mul (by fun_prop) this
  · have hl' := ((hL hB K r m hm).2.2.2.2.2.1 _ _ h).2.2.1 κ.2
    have e1 : ∀ i, LogAbsDet ((y * l) i) = LogAbsDet (y i) := fun i => by
      rw [Pi.mul_apply, (hB K (m i)).2.1, (hB K (m i)).2.2.2.1 _ (hl' i), add_zero]
    unfold averagedInducedSection
    simp only [e1]
    congr 1
    obtain ⟨z₀, rfl, rfl⟩ := hΓ κ l h
    rw [← integral_mul_left_eq_self (fun z : Γ => (∏ i, ψ i (y i * ll z i)) * e ((jj z)⁻¹ * (jj z₀ * k))) z₀]
    simp [mul_assoc]
theorem averagedInducedSection_mul_eq_sum (hj : Continuous jj) (hl : Continuous ll) (hψ : ∀ i, Continuous (ψ i)) {ι : Type} [Fintype ι] {τ : StandardMaximalCompactAdelic K (∑ i, m i) → ℂ} {c e : ι → StandardMaximalCompactAdelic K (∑ i, m i) → ℂ}
    (he : ∀ j, Continuous (e j)) (h : ∀ x k, τ (x * k) = ∑ j, c j k * e j x) (y : ∀ i, G K (m i)) (x k : StandardMaximalCompactAdelic K (∑ i, m i)) :
    averagedInducedSection μ jj ll ψ τ y (x * k) = ∑ j, c j k * averagedInducedSection μ jj ll ψ (e j) y x := by
  unfold averagedInducedSection
  simp only [← mul_assoc _ x k, h, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_of_continuous_compactGroup μ (by fun_prop), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_left_comm _ (c j k), integral_const_mul]
theorem averagedInducedSection_slice_mem (hB : Bas) (hj : Continuous jj) (hl : Continuous ll) (hψ : ∀ i, Continuous (ψ i)) (hK : ∀ z : Γ, ∀ i, ll z i ∈ StandardMaximalCompactAdelic K (m i)) (i : Fin r)
    (V : Submodule ℂ (Fa K (m i))) (hV : ∀ g, rt g (ψ i) ∈ V) (hf : IsRightTranslationFinite (StandardMaximalCompactAdelic K (m i) : Set (G K (m i))) (ψ i))
    {τ : StandardMaximalCompactAdelic K (∑ i, m i) → ℂ} (hτ : Continuous τ) (y : ∀ i, G K (m i)) (k : StandardMaximalCompactAdelic K (∑ i, m i)) :
    (fun h : G K (m i) => exp (-((1 + (0 : ℂ)) * rho m i * LogAbsDet h)) * averagedInducedSection μ jj ll ψ τ (Pi.mulSingle i h * y) k) ∈ V := by
  obtain ⟨d, t, c, hc, hd⟩ := expand _ (hψ i) hf
  have : (fun h : G K (m i) => exp (-((1 + (0 : ℂ)) * rho m i * LogAbsDet h)) * averagedInducedSection μ jj ll ψ τ (Pi.mulSingle i h * y) k) =
      ∑ a, (exp (∑ j, rho m j * LogAbsDet (y j)) * ∫ z : Γ, c a (ll z i) *
        ((∏ j ∈ Finset.univ.erase i, ψ j (y j * ll z j)) * τ ((jj z)⁻¹ * k)) ∂μ) • rt (y i * t a) (ψ i) := by
    funext h
    have e1 : ∑ j, (rho m j : ℂ) * LogAbsDet ((Pi.mulSingle i h * y : ∀ i, G K (m i)) j) =
        rho m i * LogAbsDet h + ∑ j, (rho m j : ℂ) * LogAbsDet (y j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Pi.mul_apply, Pi.mulSingle_eq_same, (hB K (m i)).2.1, ofReal_add, mul_add, add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun j hj => by
        rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), one_mul]
    have e2 : ∀ z : Γ, (∏ j, ψ j ((Pi.mulSingle i h * y : ∀ i, G K (m i)) j * ll z j)) * τ ((jj z)⁻¹ * k) =
        ∑ a, c a (ll z i) * ((∏ j ∈ Finset.univ.erase i, ψ j (y j * ll z j)) * τ ((jj z)⁻¹ * k)) * ψ i (h * (y i * t a)) := by
      intro z
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.mul_apply, Pi.mulSingle_eq_same, hd _ (hK z i),
        Finset.prod_congr rfl (g := fun j => ψ j (y j * ll z j)) fun j hj => by
          rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), one_mul], Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc h]; ring
    unfold averagedInducedSection
    simp only [e1, e2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt]
    rw [integral_finsetSum _ fun j _ => integrable_of_continuous_compactGroup μ (by fun_prop), ← mul_assoc, ← Complex.exp_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_mul_const, mul_assoc (exp _)]
    congr 2; ring
  rw [this]
  exact V.sum_mem fun a _ => V.smul_mem _ (hV _)
theorem exists_spherical_averagedInducedSection_ne_zero (hj : Continuous jj) (hl : Continuous ll) (hψ : ∀ i, Continuous (ψ i)) (hΓ' : ∀ z, HasAdelicLeviComponent (jj z).1 (ll z))
    (hK : ∀ z : Γ, ∀ i, ll z i ∈ StandardMaximalCompactAdelic K (m i)) (S : Set (Pl K)) (h2 : ∀ i, ψ i ≠ 0) (h3 : ∀ v ∉ S, ∀ i, IsSphericalAtPlace v (ψ i)) :
    ∃ τ y₀, IsRightFiniteContinuous τ ∧ averagedInducedSection μ jj ll ψ τ y₀ 1 ≠ 0 ∧ ∀ v ∉ S, ∀ k (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v _) x, τ (x * ⟨finitePlaceEmbeddingGL v k, jF_mem_KA_of_integral hk⟩) = τ x := by
  have := compactSpace_range_maxCompactToAmbient (n := ∑ i, m i) S
  let q := (maxCompactToAmbient (∑ i, m i) S).rangeRestrict
  have qc : Continuous q := (maxCompactToAmbient_cont S).subtype_mk _
  choose y₀ hy using fun i => Function.ne_iff.1 (h2 i)
  obtain ⟨F, hF, nz⟩ := nonzero (sepX S) μ (fun z => ∏ i, ψ i (y₀ i * ll z i)) (by fun_prop)
    (fun z => q ((jj z)⁻¹ * 1)) (by fun_prop) 1 (Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hy i) fun z hz => by
      have e : maxCompactToAmbient _ S (jj z) = 1 := by simpa [q, Subtype.ext_iff] using hz
      obtain ⟨a, b⟩ := maxCompactToAmbient_one.1 e
      refine Finset.prod_congr rfl fun i _ => ?_
      have t := leviComponent_eq_one_of_component_eq_one (hΓ' z) i
      rw [fixed (S := S) (hψ i) (fun v hv => h3 v hv i) (hK z i) (t.1 a) fun v hv => t.2 v (b v hv)]
      simp
  refine ⟨_, y₀, hF.comp q qc, mul_ne_zero (Complex.exp_ne_zero _) nz, fun v hv k hk x => ?_⟩
  have e : q ⟨finitePlaceEmbeddingGL v k, jF_mem_KA_of_integral hk⟩ = 1 := Subtype.ext (maxCompactToAmbient_one.2 ⟨rfl, fun w hw => cA_jF_eq_one_of_ne (by rintro rfl; exact hv hw) k⟩)
  simp only [map_mul, e, mul_one]
end Sect3
open Sect3 in
theorem sect_main : Sect' := by
  intro hB hL hG hE hT K _ _ r m π hm
  have h0 : ∀ i, ∃ ψ : G K (m i) → ℂ, ψ ∈ (π i).fin ∧ ψ ≠ 0 ∧ ∀ v, ((π i).loc v).Sph → IsSphericalAtPlace v ψ :=
    fun i => RamanujanSelberg.upV K (m i) (π i)
  choose ψ h1 h2 h3 using h0
  have big := fun i => (hG hB K (m i) (hm i) (π i)).2.1 _ (h1 i).1
  have hψ : ∀ i, Continuous (ψ i) := fun i => (big i).1
  obtain ⟨Γ, _, _, _, _, jj, ll, hj, hl, hΓ', hΓ⟩ := exists_compact_group_leviComponent_hom (K := K) hB hL hm
  borelize Γ
  let μ : Measure Γ := Measure.haar
  obtain ⟨l1, l2, l3, -, l5, l6, -, -, l9, -⟩ := hL hB K r m hm
  have hK : ∀ z : Γ, ∀ i, ll z i ∈ StandardMaximalCompactAdelic K (m i) := fun z => (l6 _ _ (hΓ' z)).2.2.1 (jj z).2
  obtain ⟨τ, y₀, hτ, nz, tv⟩ := exists_spherical_averagedInducedSection_ne_zero μ jj ll ψ hj hl hψ hΓ' hK {v | ¬ ∀ i, ((π i).loc v).Sph} h2
    fun v hv i => h3 i v (not_not.1 hv i)
  obtain ⟨f, fc, hf⟩ := exists_continuous_extend_averagedInducedSection μ jj ll ψ hB hL hE hm hj hl hΓ hψ _ hτ.cont
  have hf2 : ∀ p y (x k : StandardMaximalCompactAdelic K (∑ i, m i)), HasAdelicLeviComponent p y → f (p * x.1 * k.1) = averagedInducedSection μ jj ll ψ τ y (x * k) := fun p y x k hp => by
    rw [mul_assoc, ← Subgroup.coe_mul, hf p y _ hp]
  have fin : IsRightTranslationFinite (StandardMaximalCompactAdelic K (∑ i, m i) : Set (G K (∑ i, m i))) f := by
    obtain ⟨ι, _, c, e, he, h⟩ := hτ
    choose f' _ hf' using fun j => exists_continuous_extend_averagedInducedSection μ jj ll ψ hB hL hE hm hj hl hΓ hψ _ (he j)
    refine finite_translates_of_sum _ f' fun k hk => ⟨fun j => c j ⟨k, hk⟩, fun g => ?_⟩
    obtain ⟨p, y, x, hx, hp, rfl⟩ := l9 g
    rw [hf2 p y ⟨x, hx⟩ ⟨k, hk⟩ hp, averagedInducedSection_mul_eq_sum μ jj ll ψ hj hl hψ he h]
    exact Finset.sum_congr rfl fun j _ => by rw [← hf' j p y ⟨x, hx⟩ hp]
  obtain ⟨T, gT, cT, -⟩ := (hT hB K _).1 f fc fin
  refine ⟨f, T, fun e => ?_, gT, ⟨fc, fun u hu g => ?_, fun i g => ?_⟩, cT, fun v hv k hk => funext fun g => ?_⟩
  · have := hf _ y₀ 1 (l1 y₀)
    rw [e] at this
    exact nz this.symm
  · obtain ⟨p, y, x, hx, hp, rfl⟩ := l9 g
    rw [← mul_assoc, hf _ _ ⟨x, hx⟩ (l5 _ _ _ _ hu hp), hf _ _ ⟨x, hx⟩ hp, one_mul]
  · obtain ⟨p, y, x, hx, hp, rfl⟩ := l9 g
    have := averagedInducedSection_slice_mem μ jj ll ψ hB hj hl hψ hK i (π i).1 (big i).2.2 (h1 i).2 hτ.cont y ⟨x, hx⟩
    convert this using 3 with h
    rw [← mul_assoc, hf _ _ ⟨x, hx⟩ (l5 _ _ _ _ (l1 _) hp)]
  · obtain ⟨p, y, x, hx, hp, rfl⟩ := l9 g
    show f (p * x * finitePlaceEmbeddingGL v k) = _
    rw [hf2 p y ⟨x, hx⟩ ⟨finitePlaceEmbeddingGL v k, jF_mem_KA_of_integral hk⟩ hp, hf p y ⟨x, hx⟩ hp]
    unfold averagedInducedSection
    simp only [← mul_assoc, tv v (not_not.2 hv) k hk]
end IsobaricSumTheory
end
end
