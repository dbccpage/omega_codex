import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.InertExponentBound
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
section
open scoped Classical
open AutomorphicComparison (Rp)
open SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.FiniteRankTraceDecomposition
section lin
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
abbrev HasFiniteRank (a : V →ₗ[ℂ] W) : Prop := FiniteDimensional ℂ (LinearMap.range a)
theorem ftr_comp_comm_of_finiteRank_right (a : W →ₗ[ℂ] V) (b : V →ₗ[ℂ] W) (h : HasFiniteRank b) : finiteRankTrace₃ (a ∘ₗ b) = finiteRankTrace₃ (b ∘ₗ a) :=
  (finiteRankTrace_comp (a ∘ₗ (LinearMap.range b).subtype) b.rangeRestrict).trans
    (finiteRankTrace_comp (LinearMap.range b).subtype (b.rangeRestrict ∘ₗ a)).symm
theorem HasFiniteRank.mul_r {a : Module.End ℂ V} (h : HasFiniteRank a) (b : Module.End ℂ V) : HasFiniteRank (a * b) :=
  Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range b a)
theorem HasFiniteRank.mul_l {a : Module.End ℂ V} (h : HasFiniteRank a) (b : Module.End ℂ V) : HasFiniteRank (b * a) := by
  show FiniteDimensional ℂ (LinearMap.range (b ∘ₗ a))
  rw [LinearMap.range_comp]; infer_instance
theorem fr_zero : HasFiniteRank (0 : Module.End ℂ V) := by
  show FiniteDimensional ℂ (LinearMap.range _)
  rw [LinearMap.range_zero]; infer_instance
theorem HasFiniteRank.lin {a b : Module.End ℂ V} (h : HasFiniteRank a) (h' : HasFiniteRank b) (c : ℂ) : HasFiniteRank (c • a + b) :=
  Submodule.finiteDimensional_of_le (S₂ := LinearMap.range a ⊔ LinearMap.range b) (by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ c ⟨x, rfl⟩)) (Submodule.mem_sup_right ⟨x, rfl⟩))
theorem finiteRankTrace_smul {a : Module.End ℂ V} (h : HasFiniteRank a) (c : ℂ) : finiteRankTrace₃ (c • a) = c * finiteRankTrace₃ a := by
  have := fr_zero (V := V)
  simpa [finiteRankTrace_zero] using finiteRankTrace_smul_add (A := a) (B := 0) c
theorem hasFiniteRank_sum_and_trace_sum {ι : Type} (s : Finset ι) (a : ι → Module.End ℂ V) (h : ∀ i, HasFiniteRank (a i)) :
    HasFiniteRank (∑ i ∈ s, a i) ∧ finiteRankTrace₃ (∑ i ∈ s, a i) = ∑ i ∈ s, finiteRankTrace₃ (a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨fr_zero, finiteRankTrace_zero⟩
  | insert i s hi ih =>
    have h1 := ih.1
    have h2 := h i
    have := finiteRankTrace_smul_add (A := a i) (B := ∑ i ∈ s, a i) 1
    have h3 := h2.lin h1 1
    rw [one_smul] at this h3
    rw [Finset.sum_insert hi, Finset.sum_insert hi, this, ih.2, one_mul]
    exact ⟨h3, rfl⟩
theorem fr_one (ψ : V →ₗ[ℂ] ℂ) (v : V) : HasFiniteRank (ψ.smulRight v) ∧ finiteRankTrace₃ (ψ.smulRight v) = ψ v := by
  constructor
  · exact Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {v}) (by
      rintro _ ⟨x, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  · have := finiteRankTrace_comp (LinearMap.toSpanSingleton ℂ V v) ψ
    refine this.trans ?_
    rw [show ψ ∘ₗ LinearMap.toSpanSingleton ℂ V v = ψ v • LinearMap.id from by ext; simp]
    simp
theorem exists_ftr_eq_natCast_of_idempotent {a : Module.End ℂ V} (h : HasFiniteRank a) (e : a * a = a) : ∃ c : ℕ, finiteRankTrace₃ a = c := by
  refine ⟨Module.finrank ℂ (LinearMap.range a), ?_⟩
  rw [finiteRankTrace₃, ← LinearMap.trace_id]
  congr 1
  ext ⟨_, x, rfl⟩
  exact LinearMap.congr_fun e x
theorem one_step (Λ : Module.End ℂ W →ₗ[ℂ] Module.End ℂ V) (hm : ∀ a b, Λ (a * b) = Λ a * Λ b) (φ : W →ₗ[ℂ] ℂ) (u : W)
    (hu : φ u = 1) (B : Module.End ℂ V) (hB : ∀ x, Commute (Λ x) B) (h : HasFiniteRank (Λ (φ.smulRight u) * B)) (a : Module.End ℂ W)
    (ha : HasFiniteRank a) : HasFiniteRank (Λ a * B) ∧ finiteRankTrace₃ (Λ a * B) = finiteRankTrace₃ a * finiteRankTrace₃ (Λ (φ.smulRight u) * B) := by
  have r1 : ∀ (ψ : W →ₗ[ℂ] ℂ) (v : W), HasFiniteRank (Λ (ψ.smulRight v) * B) ∧
      finiteRankTrace₃ (Λ (ψ.smulRight v) * B) = ψ v * finiteRankTrace₃ (Λ (φ.smulRight u) * B) := fun ψ v => by
    have e : Λ (ψ.smulRight v) * B = (Λ (φ.smulRight v) * (Λ (φ.smulRight u) * B)) * Λ (ψ.smulRight u) := by
      rw [mul_assoc, mul_assoc, ← (hB _).eq, ← mul_assoc, ← mul_assoc, ← hm, ← hm]
      congr 2; ext y; simp [hu]
    rw [e]
    refine ⟨(h.mul_l _).mul_r _, ?_⟩
    refine (ftr_comp_comm_of_finiteRank_right _ _ (h.mul_l _)).symm.trans ?_
    rw [← finiteRankTrace_smul h, ← smul_mul_assoc, ← map_smul]
    show finiteRankTrace₃ (_ * (_ * (_ * _))) = _
    rw [← mul_assoc, ← mul_assoc, ← hm, ← hm]
    congr 3; ext y; simp [hu, smul_smul, mul_comm]
  let b := Module.finBasis ℂ (LinearMap.range a)
  have e : a = ∑ i, (b.coord i ∘ₗ a.rangeRestrict).smulRight (b i).1 := LinearMap.ext fun y => by
    have := congrArg Subtype.val (b.sum_repr (a.rangeRestrict y)).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    rw [LinearMap.sum_apply]; exact this
  have h1 := hasFiniteRank_sum_and_trace_sum Finset.univ _ fun i => (r1 (b.coord i ∘ₗ a.rangeRestrict) (b i).1).1
  have h2 := hasFiniteRank_sum_and_trace_sum Finset.univ _ fun i => (fr_one (b.coord i ∘ₗ a.rangeRestrict) (b i).1).1
  rw [← Finset.sum_mul, ← map_sum, ← e] at h1
  rw [← e] at h2
  refine ⟨h1.1, ?_⟩
  rw [h1.2, h2.2, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [(r1 _ _).2, (fr_one _ _).2]
theorem pull {R I : Type} [Monoid R] (a : I → R) (h : ∀ i k, Commute (a i) (a k)) (l : List I) {i} (hi : i ∈ l) :
    ∃ r, (l.map a).prod = a i * r ∧ (l.map a).prod = r * a i := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    by_cases e : i = k
    · subst e
      refine ⟨(l.map a).prod, by simp, ?_⟩
      rw [List.map_cons, List.prod_cons]
      exact (Commute.list_prod_right _ _ fun y hy => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy; exact h _ _).eq
    · obtain ⟨r, h1, h2⟩ := ih ((List.mem_cons.1 hi).resolve_left e)
      refine ⟨a k * r, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, h1, ← mul_assoc, ← mul_assoc, (h i k).eq]
      · rw [List.map_cons, List.prod_cons, h2, mul_assoc]
theorem prod_abs {R I : Type} [Monoid R] (a : I → R) (Q : R) (l : List I) (h : ∀ i ∈ l, a i * Q = Q) : (l.map a).prod * Q = Q := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih fun i hi => h i (List.mem_cons_of_mem _ hi), h k List.mem_cons_self]
theorem multi {I : Type} {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (Λ : ∀ i, Module.End ℂ (U i) →ₗ[ℂ] Module.End ℂ V) (hm : ∀ i a b, Λ i (a * b) = Λ i a * Λ i b)
    (hc : ∀ i k, i ≠ k → ∀ x y, Commute (Λ i x) (Λ k y)) (φ : ∀ i, U i →ₗ[ℂ] ℂ) (u : ∀ i, U i) (hu : ∀ i, φ i (u i) = 1)
    (a : ∀ i, Module.End ℂ (U i)) (l : List I) (nd : l.Nodup) (ha : ∀ i ∈ l, HasFiniteRank (a i)) (B : Module.End ℂ V)
    (hB : ∀ i ∈ l, ∀ x, Commute (Λ i x) B) (h : HasFiniteRank ((l.map fun i => Λ i ((φ i).smulRight (u i))).prod * B)) :
    finiteRankTrace₃ ((l.map fun i => Λ i (a i)).prod * B) =
      (l.map fun i => finiteRankTrace₃ (a i)).prod * finiteRankTrace₃ ((l.map fun i => Λ i ((φ i).smulRight (u i))).prod * B) := by
  induction l generalizing B with
  | nil => simp
  | cons k l ih =>
    have nd' := List.nodup_cons.1 nd
    have cm : ∀ (b : ∀ i, Module.End ℂ (U i)) x, Commute (Λ k x) (l.map fun i => Λ i (b i)).prod := fun b x =>
      Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact hc k q (fun e => nd'.1 (e ▸ hq)) _ _
    simp only [List.map_cons, List.prod_cons, mul_assoc] at h ⊢
    have o := one_step (Λ k) (hm k) (φ k) (u k) (hu k) _ (fun x => (cm _ x).mul_right (hB k List.mem_cons_self x)) h (a k)
      (ha k List.mem_cons_self)
    have e : ∀ b : ∀ i, Module.End ℂ (U i), Λ k (a k) * ((l.map fun i => Λ i (b i)).prod * B) =
        (l.map fun i => Λ i (b i)).prod * (Λ k (a k) * B) := fun b => by rw [← mul_assoc, (cm b _).eq, mul_assoc]
    rw [e, ih nd'.2 (fun i hi => ha i (List.mem_cons_of_mem _ hi)) _ (fun i hi x =>
      (hc i k (fun e => nd'.1 (e ▸ hi)) _ _).mul_right (hB i (List.mem_cons_of_mem _ hi) x)) (e _ ▸ o.1), ← e, o.2]
    ring
end lin
section dec
variable {G : Type} [Group G] {M : Rp G}
structure Dec (M : Rp G) (s : Set (Submodule ℂ M.Y)) (p : s → Module.End ℂ M.Y) : Prop where
  irr : ∀ i : s, IsIrreducibleSubrepresentation M i.1
  eqv : ∀ i, Eqv M (p i)
  mem : ∀ i y, p i y ∈ i.1
  self : ∀ i : s, ∀ y ∈ i.1, p i y = y
  sum : ∀ y, ∃ t : Finset s, (∀ i ∉ t, p i y = 0) ∧ ∑ i ∈ t, p i y = y
theorem ex_indep (h : IsSemisimpleRepresentation₂ M) : ∃ s : Set (Submodule ℂ M.Y), sSupIndep s ∧ sSup s = ⊤ ∧ ∀ N ∈ s, IsIrreducibleSubrepresentation M N := by
  obtain ⟨s, ⟨h1, h2⟩, mx⟩ := zorn_subset (S := {s : Set (Submodule ℂ M.Y) | sSupIndep s ∧ ∀ N ∈ s, IsIrreducibleSubrepresentation M N})
    fun c hc1 hc2 => ⟨⋃₀ c, ⟨iSupIndep_sUnion_of_directed hc2.directedOn fun s hs => (hc1 hs).1,
      fun a ⟨s, sc, as⟩ => (hc1 sc).2 a as⟩, fun _ => Set.subset_sUnion_of_mem⟩
  refine ⟨s, h1, ?_, h2⟩
  have iv : IsInvariantSubmodule M (sSup s) := by
    rw [sSup_eq_iSup']; exact IsInvariantSubmodule.iSup fun N => (h2 N.1 N.2).2.1
  obtain ⟨p, a, b, c⟩ := h.1 _ iv
  by_cases e : (⊤ : Submodule ℂ M.Y).map (1 - p) = ⊥
  · refine eq_top_iff.2 fun y hy => ?_
    have := (Submodule.eq_bot_iff _).1 e _ ⟨y, hy, rfl⟩
    rw [LinearMap.sub_apply, sub_eq_zero] at this
    exact (show y = p y from this) ▸ b y
  obtain ⟨N, hN, iN⟩ := h.2 _ (IsInvariantSubmodule.map (Y := ⊤) (fun _ _ _ => trivial) a.equivariant_one_sub) e
  have d : Disjoint N (sSup s) := Submodule.disjoint_def.2 fun z hz hz' => by
    obtain ⟨y, -, rfl⟩ := hN hz
    rw [← c _ hz']; simp [c _ (b y)]
  have : insert N s ⊆ s := mx ⟨fun x hx => ?_, fun x hx => hx.elim (fun e => e ▸ iN) (h2 x)⟩ (Set.subset_insert _ _)
  · exact (iN.1 (disjoint_self.1 (d.mono_right (le_sSup (this (Set.mem_insert _ _)))))).elim
  by_cases ex : x = N
  · subst ex; exact d.mono_right (sSup_le_sSup fun z hz => hz.1.resolve_left hz.2)
  · have hx' := hx.resolve_left ex
    refine ((h1 hx').disjoint_sup_right_of_disjoint_sup_left (c := N) (d.symm.mono_left
      (sup_le (le_sSup hx') (sSup_le_sSup Set.sdiff_subset)))).mono_right (sSup_le fun z hz => ?_)
    exact hz.1.elim (fun e => e ▸ le_sup_right) fun h => le_sup_of_le_left (le_sSup ⟨h, hz.2⟩)
theorem ex_dec (h : IsSemisimpleRepresentation₂ M) : ∃ s p, Dec M s p := by
  obtain ⟨s, h1, h2, h3⟩ := ex_indep h
  have cp : ∀ i : s, IsCompl i.1 (sSup (s \ {i.1})) := fun i => ⟨h1 i.2, codisjoint_iff.2 (by
    rw [← sSup_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem i.2, h2])⟩
  let p : s → Module.End ℂ M.Y := fun i => i.1.subtype ∘ₗ i.1.projectionOnto _ (cp i)
  have l : ∀ i : s, ∀ y ∈ i.1, p i y = y := fun i y hy =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left (cp i) ⟨y, hy⟩)
  have r : ∀ i : s, ∀ y ∈ sSup (s \ {i.1}), p i y = 0 := fun i y hy =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_right (cp i) ⟨y, hy⟩)
  refine ⟨s, p, fun i => h3 _ i.2, fun i g y => ?_, fun i y => Subtype.prop _, l, fun y => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (codisjoint_iff_le_sup.1 (cp i).2 (Submodule.mem_top (x := y)))
    have iv : IsInvariantSubmodule M (sSup (s \ {i.1})) := by
      rw [sSup_eq_iSup']; exact IsInvariantSubmodule.iSup fun N => (h3 N.1 N.2.1).2.1
    simp [l i a ha, l i _ ((h3 _ i.2).2.1 g a ha), r i b hb, r i _ (iv g b hb)]
  · have hy : y ∈ ⨆ i : s, i.1 := by rw [← sSup_eq_iSup', h2]; trivial
    induction hy using Submodule.iSup_induction' with
    | mem i x hx =>
      refine ⟨{i}, fun k hk => r k x (le_sSup (s := s \ {k.1}) ⟨i.2, fun e => hk ?_⟩ hx), by simp [l i x hx]⟩
      exact Finset.mem_singleton.2 (Subtype.ext (Eq.symm e))
    | zero => exact ⟨∅, by simp, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨t, a1, a2⟩ := a
      obtain ⟨t', b1, b2⟩ := b
      refine ⟨t ∪ t', fun i hi => by
        rw [map_add, a1 i fun h => hi (Finset.mem_union_left _ h), b1 i fun h => hi (Finset.mem_union_right _ h), add_zero], ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [← Finset.sum_subset Finset.subset_union_left fun i _ h => a1 i h,
        ← Finset.sum_subset Finset.subset_union_right fun i _ h => b1 i h, a2, b2]
variable {s : Set (Submodule ℂ M.Y)} {p : s → Module.End ℂ M.Y}
theorem Dec.fin (d : Dec M s p) (V : Submodule ℂ M.Y) [FiniteDimensional ℂ V] : {i : s | ∃ y ∈ V, p i y ≠ 0}.Finite := by
  let b := Module.finBasis ℂ V
  choose t ht using d.sum
  refine (Finset.univ.biUnion fun k => t (b k).1).finite_toSet.subset ?_
  rintro i ⟨y, hy, h0⟩
  by_contra hi
  refine h0 ?_
  have : p i ∘ₗ V.subtype = 0 := b.ext fun k => (ht _).1 i fun h => hi (by simpa using ⟨k, h⟩)
  exact LinearMap.congr_fun this ⟨y, hy⟩
theorem Dec.sum' (d : Dec M s p) (T : Finset s) {y} (h : ∀ i ∉ T, p i y = 0) : ∑ i ∈ T, p i y = y := by
  obtain ⟨t, a, b⟩ := d.sum y
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := t)) fun i _ e => h i e,
    ← Finset.sum_subset Finset.subset_union_right fun i _ e => a i e, b]
end dec
end UnitaryTraceFormula.FiniteRankTraceDecomposition
end
end
section
open scoped Classical Topology Pointwise
open MeasureTheory Filter
open AutomorphicComparison (Rp)
open SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.FiniteRankTraceDecomposition
section conv
variable {G Γ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
  [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ] [LG Γ] {ν : Measure Γ} [IsTwoSidedHaarMeasure ν] {ρ : Rp G}
def rs (ρ : Rp G) (j : Γ →* G) : Rp Γ := ⟨ρ.Y, ρ.π.comp j⟩
theorem smooth_restrict₂ (hs : SymplecticTransfer.Smooth ρ.π) {j : Γ →* G} (c : Continuous j) : SymplecticTransfer.Smooth (rs ρ j).π := fun y => (hs y).preimage c
def opJ (ν : Measure Γ) (ρ : Rp G) (j : Γ →* G) (f : Γ → ℂ) : Module.End ℂ ρ.Y := opR ν (rs ρ j) f
theorem conv (hs : SymplecticTransfer.Smooth ρ.π) {j : Γ →* G} (c : Continuous j) {f : Γ → ℂ} {F F' : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hF : IsLocallyConstantCompactSupport₂ F)
    (hF' : IsLocallyConstantCompactSupport₂ F') (z : ℂ) (h : ∀ x, ∫ a, f a * F ((j a)⁻¹ * x) ∂ν = z * F' x) :
    opJ ν ρ j f * opR μ ρ F = z • opR μ ρ F' := LinearMap.ext fun y => dual_ext fun l => by
  refine (isOp (μ := ν) (smooth_restrict₂ hs c) hf l _).trans ?_
  have e : ∀ g, l ((rs ρ j).π g (opR μ ρ F y)) = ∫ x, F ((j g)⁻¹ * x) * l (ρ.π x y) ∂μ := fun g => by
    rw [← isOp hs (IsLocallyConstantCompactSupport.left hF (j g)) l y, op_left hs hF]; rfl
  refine (integral_congr_ae (.of_forall fun g => congrArg (f g * ·) (e g))).trans ?_
  rw [LinearMap.smul_apply, map_smul, isOp hs hF', smul_eq_mul]
  simp only [← integral_const_mul, ← mul_assoc, ← h, ← integral_mul_const]
  refine integral_integral_swap (Continuous.integrable_of_hasCompactSupport ?_ ?_)
  · have := hf.1.continuous
    have := hF.1.continuous
    have := ((orb_lc hs y).comp l).continuous
    exact Continuous.mul (by fun_prop) (this.comp continuous_snd)
  · refine HasCompactSupport.intro (hf.2.isCompact.prod ((hf.2.isCompact.image c).mul hF.2.isCompact)) fun p hp => ?_
    by_contra h
    have h := left_ne_zero_of_mul h
    have a := subset_tsupport _ (left_ne_zero_of_mul h)
    exact hp ⟨a, _, ⟨_, a, rfl⟩, _, subset_tsupport _ (right_ne_zero_of_mul h), by simp⟩
theorem int_J {J : Subgroup Γ} (ho : IsOpen (J : Set Γ)) {f : Γ → ℂ} (hb : BiInv J f) (x : Γ) :
    ∫ a, f a * doubleCosetIndicator₄ J 1 (a⁻¹ * x) ∂ν = ν.real J * f x := by
  rw [← integral_mul_left_eq_self _ x, ← Complex.real_smul, ← integral_indicator_const _ ho.measurableSet]
  congr 1; ext a
  by_cases h : a ∈ J
  · simp [doubleCosetFun_one_eq_indicator, h, (hb a h x).2]
  · simp [doubleCosetFun_one_eq_indicator, h]
theorem ex_E (hs : SymplecticTransfer.Smooth ρ.π) {J : Subgroup G} (hJ : IsCompact (J : Set G)) : ∃ E : Module.End ℂ ρ.Y,
    (∀ k ∈ J, ρ.π k * E = E) ∧ (∀ y, (∀ k ∈ J, ρ.π k y = y) → E y = y) ∧ (∀ k ∈ J, E * ρ.π k = E) ∧
    ∀ B : Module.End ℂ ρ.Y, (∀ k ∈ J, Commute B (ρ.π k)) → Commute B E := by
  obtain ⟨P, h1, h2⟩ := SymplecticTransfer.LB.exists_proj hs hJ
  have a : ∀ y, (∀ k ∈ J, ρ.π k y = y) → (P y).1 = y := fun y hy => congrArg Subtype.val (h1 ⟨y, hy⟩)
  refine ⟨(SymplecticTransfer.LB.fx ρ.π J).subtype ∘ₗ P, fun k hk => LinearMap.ext fun y => (P y).2 k hk, a,
    fun k hk => LinearMap.ext fun y => ?_, fun B hB => LinearMap.ext fun y => ?_⟩
  · have := h2 _ (SymplecticTransfer.LB.action_sub_mem_coinvariantsKer (π := ρ.π) hk y)
    rw [map_sub, sub_eq_zero] at this
    exact congrArg Subtype.val this
  · obtain ⟨e, he, hc⟩ := SymplecticTransfer.LB.mean hs hJ y fun j hj => ⟨j, hj, rfl⟩
    have c : ∀ k ∈ J, ∀ x, B (ρ.π k x) = ρ.π k (B x) := fun k hk x => LinearMap.congr_fun (hB k hk).eq x
    have h3 := h2 _ (SymplecticTransfer.LB.coinvariantsKer_le₂ (S := (SymplecticTransfer.LB.cv ρ.π J).comap B) (fun k hk x => by
      show B _ ∈ SymplecticTransfer.LB.cv ρ.π J
      rw [map_sub, c k hk]; exact SymplecticTransfer.LB.action_sub_mem_coinvariantsKer hk _) hc)
    have h4 := h2 _ hc
    rw [map_sub, map_sub, sub_eq_zero] at h3
    rw [map_sub, sub_eq_zero] at h4
    show B (P y).1 = (P (B y)).1
    rw [← h3, ← h4, a e he, a _ fun k hk => by rw [← c k hk, he k hk]]
end conv
variable {G I : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
  {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, LG (H i)]
structure LocalFactorData (G : Type) [Group G] [TopologicalSpace G] (H : I → Type) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] where
  P : ∀ i, G →* H i
  j : ∀ i, H i →* G
  C : Subgroup G
  K : ∀ i, Subgroup (H i)
  cP : ∀ i, Continuous (P i)
  cj : ∀ i, Continuous (j i)
  pj : ∀ i a, P i (j i a) = a
  pj' : ∀ i k, k ≠ i → ∀ a, P k (j i a) = 1
  inclusionMem : ∀ i a, j i a ∈ C
  comm : ∀ i a b, P i b = 1 → j i a * b = b * j i a
  op : ∀ S : Finset I, IsOpen {g | g ∈ C ∧ ∀ i ∉ S, P i g ∈ K i}
  cpt : ∀ (S : Finset I) (Q : ∀ i, Set (H i)), (∀ i, IsCompact (Q i)) →
    IsCompact {g | (g ∈ C ∧ ∀ i ∉ S, P i g ∈ K i) ∧ ∀ i ∈ S, P i g ∈ Q i}
  IsOpenLocalSubgroup₂ : ∀ i, IsOpen (K i : Set (H i))
  Kc : ∀ i, IsCompact (K i : Set (H i))
  lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G
  groupStructure₂ : ∀ i, LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (H i)
namespace LocalFactorData
variable (a : LocalFactorData G H)
def D (S : Finset I) : Subgroup G := a.C ⊓ ⨅ i ∉ S, (a.K i).comap (a.P i)
theorem mem_D {S g} : g ∈ a.D S ↔ g ∈ a.C ∧ ∀ i ∉ S, a.P i g ∈ a.K i := by simp [D]
def U (S : Finset I) (J : ∀ i, Subgroup (H i)) : Subgroup G := a.D S ⊓ ⨅ i ∈ S, (J i).comap (a.P i)
theorem mem_U {S J g} : g ∈ a.U S J ↔ g ∈ a.D S ∧ ∀ i ∈ S, a.P i g ∈ J i := by simp [U]
def F (S : Finset I) (f : ∀ i, H i → ℂ) (g : G) : ℂ := if g ∈ a.D S then ∏ i ∈ S, f i (a.P i g) else 0
theorem D_op (S) : IsOpen (a.D S : Set G) := by
  convert a.op S using 1; ext g; exact a.mem_D
theorem U_op (S) {J : ∀ i, Subgroup (H i)} (h : ∀ i, IsOpen (J i : Set (H i))) : IsOpen (a.U S J : Set G) := by
  convert (a.D_op S).inter (isOpen_biInter_finset (s := S) fun i _ => (h i).preimage (a.cP i)) using 1
  ext g; simp [mem_U]
theorem U_cpt (S) {J : ∀ i, Subgroup (H i)} (h : ∀ i, IsCompact (J i : Set (H i))) : IsCompact (a.U S J : Set G) := by
  convert a.cpt S _ h using 1; ext g; simp [mem_U, mem_D]
theorem F_bi (S) {J : ∀ i, Subgroup (H i)} {f : ∀ i, H i → ℂ} (h : ∀ i ∈ S, BiInv (J i) (f i)) : BiInv (a.U S J) (a.F S f) :=
  fun k hk x => by
    obtain ⟨h1, h2⟩ := a.mem_U.1 hk
    simp only [F, (a.D S).mul_mem_cancel_left h1, (a.D S).mul_mem_cancel_right h1, map_mul]
    constructor <;> congr 1 <;> refine Finset.prod_congr rfl fun i hi => ?_
    exacts [(h i hi _ (h2 i hi) _).1, (h i hi _ (h2 i hi) _).2]
theorem lev {f : ∀ i, H i → ℂ} (h : ∀ i, IsLocallyConstantCompactSupport₂ (f i)) : ∃ J : ∀ i, Subgroup (H i), ∀ i, IsOpen (J i : Set (H i)) ∧
    IsCompact (J i : Set (H i)) ∧ J i ≤ a.K i ∧ BiInv (J i) (f i) := by
  choose J h1 h2 h3 using fun i => ex_bi (a.groupStructure₂ i) (h i)
  exact ⟨fun i => J i ⊓ a.K i, fun i => ⟨(h1 i).inter (a.IsOpenLocalSubgroup₂ i), (h2 i).inter (a.Kc i), inf_le_right, fun k hk => h3 i k hk.1⟩⟩
theorem prodFun_locConstCompact (S) {f : ∀ i, H i → ℂ} (h : ∀ i, IsLocallyConstantCompactSupport₂ (f i)) : IsLocallyConstantCompactSupport₂ (a.F S f) := by
  obtain ⟨J, hJ⟩ := a.lev h
  refine ⟨lc_of_right (a.U_op S fun i => (hJ i).1) fun k hk x => (a.F_bi S (fun i _ => (hJ i).2.2.2) k hk x).2,
    HasCompactSupport.intro (a.cpt S _ fun i => (h i).2.isCompact) fun x hx => ?_⟩
  by_contra e
  rw [F] at e
  split_ifs at e with h1
  · exact hx ⟨a.mem_D.1 h1, fun i hi => subset_tsupport _ (Finset.prod_ne_zero_iff.1 e i hi)⟩
  · exact e rfl
theorem prodFun_doubleCoset (S) (J : ∀ i, Subgroup (H i)) : a.F S (fun i => doubleCosetIndicator₄ (J i) 1) = doubleCosetIndicator₄ (a.U S J) 1 := funext fun g => by
  simp only [F, doubleCosetFun_one_eq_indicator, Set.indicator_apply, SetLike.mem_coe, mem_U, Pi.one_apply, Finset.prod_boole]
  by_cases h : g ∈ a.D S <;> simp [h]
theorem F_mono {S S' : Finset I} (hS : S ⊆ S') {f : ∀ i, H i → ℂ} (h : ∀ i ∉ S, f i = doubleCosetIndicator₄ (a.K i) 1) :
    a.F S' f = a.F S f := funext fun g => by
  by_cases h1 : g ∈ a.D S
  · have h2 := a.mem_D.1 h1
    rw [F, F, if_pos h1, if_pos (a.mem_D.2 ⟨h2.1, fun i hi => h2.2 i fun e => hi (hS e)⟩)]
    exact (Finset.prod_subset hS fun i _ hi => by simp [h i hi, doubleCosetFun_one_eq_indicator, h2.2 i hi]).symm
  · rw [F, F, if_neg h1]
    split_ifs with h2
    · have h2 := a.mem_D.1 h2
      simp only [mem_D, h2.1, true_and, not_forall] at h1
      obtain ⟨i, hi, e⟩ := h1
      exact Finset.prod_eq_zero (i := i) (by_contra fun n => e (h2.2 i n)) (by simp [h i hi, doubleCosetFun_one_eq_indicator, e])
    · rfl
theorem U_K (S) : a.U S a.K = a.D ∅ := Subgroup.ext fun g => by
  simp only [mem_U, mem_D]
  exact ⟨fun h => ⟨h.1.1, fun i _ => (em (i ∈ S)).elim (h.2 i) (h.1.2 i)⟩,
    fun h => ⟨⟨h.1, fun i _ => h.2 i (by simp)⟩, fun i _ => h.2 i (by simp)⟩⟩
theorem j_D {S i} (hi : i ∈ S) (x) : a.j i x ∈ a.D S :=
  a.mem_D.2 ⟨a.inclusionMem i x, fun k hk => by rw [a.pj' i k (fun e => hk (e ▸ hi))]; exact one_mem _⟩
theorem j_U {S i} (hi : i ∈ S) {J : ∀ i, Subgroup (H i)} {x} (hx : x ∈ J i) : a.j i x ∈ a.U S J :=
  a.mem_U.2 ⟨a.j_D hi x, fun k hk => by
    by_cases e : k = i
    · subst e; rwa [a.pj]
    · rw [a.pj' i k e]; exact one_mem _⟩
theorem U_ind {S} {J : ∀ i, Subgroup (H i)} (p : G → Prop) (hm : ∀ x y, p x → p y → p (x * y))
    (h1 : ∀ i ∈ S, ∀ x ∈ J i, p (a.j i x)) (h2 : ∀ g ∈ a.U S ⊥, p g) : ∀ g ∈ a.U S J, p g := by
  have : ∀ T ⊆ S, ∀ g ∈ a.U S J, (∀ i ∈ S, i ∉ T → a.P i g = 1) → p g := fun T => by
    induction T using Finset.induction_on with
    | empty => exact fun _ g hg h => h2 g (a.mem_U.2 ⟨(a.mem_U.1 hg).1, fun i hi => h i hi (by simp)⟩)
    | insert i T hi ih =>
      intro hT g hg h
      have iS := hT (Finset.mem_insert_self _ _)
      have m := (a.mem_U.1 hg).2 i iS
      have := ih ((Finset.subset_insert _ _).trans hT) ((a.j i (a.P i g))⁻¹ * g) (mul_mem (inv_mem (a.j_U iS m)) hg)
        fun k hk hk' => by
          by_cases e : k = i
          · subst e; simp [a.pj]
          · simp [a.pj' i k e, h k hk (by simp [e, hk'])]
      simpa using hm _ _ (h1 i iS _ m) this
  exact fun g hg => this S subset_rfl g hg fun i h h' => (h' h).elim
variable (ν : ∀ i, Measure (H i)) [∀ i, IsTwoSidedHaarMeasure (ν i)] {ρ : Rp G}
theorem step (hs : SymplecticTransfer.Smooth ρ.π) {S i} (hi : i ∈ S) {f f' : ∀ i, H i → ℂ} (hf : ∀ i, IsLocallyConstantCompactSupport₂ (f i)) (hf' : ∀ i, IsLocallyConstantCompactSupport₂ (f' i))
    {J : Subgroup (H i)} (ho : IsOpen (J : Set (H i))) (hb : BiInv J (f i)) (e : f' i = doubleCosetIndicator₄ J 1) (e' : ∀ k, k ≠ i → f' k = f k) :
    opJ (ν i) ρ (a.j i) (f i) * opR μ ρ (a.F S f') = ((ν i).real J : ℂ) • opR μ ρ (a.F S f) :=
  conv hs (a.cj i) (hf i) (a.prodFun_locConstCompact S hf') (a.prodFun_locConstCompact S hf) _ fun x => by
    have : ∀ y, a.F S f' ((a.j i y)⁻¹ * x) =
        doubleCosetIndicator₄ J 1 (y⁻¹ * a.P i x) * if x ∈ a.D S then ∏ k ∈ S.erase i, f k (a.P k x) else 0 := fun y => by
      simp only [F, (a.D S).mul_mem_cancel_left (inv_mem (a.j_D hi y))]
      split_ifs
      · rw [← Finset.mul_prod_erase _ _ hi, e, map_mul, map_inv, a.pj]
        congr 1
        exact Finset.prod_congr rfl fun k hk => by
          simp [e' k (Finset.ne_of_mem_erase hk), a.pj' i k (Finset.ne_of_mem_erase hk)]
      · simp
    simp only [this, ← mul_assoc, integral_mul_const, int_J ho hb]
    rw [F]
    split_ifs
    · rw [← Finset.mul_prod_erase _ _ hi, mul_assoc]
    · simp
theorem op_F (hs : SymplecticTransfer.Smooth ρ.π) (S : Finset I) {f : ∀ i, H i → ℂ} (hf : ∀ i, IsLocallyConstantCompactSupport₂ (f i)) {J : ∀ i, Subgroup (H i)}
    (hJ : ∀ i, IsOpen (J i : Set (H i)) ∧ IsCompact (J i : Set (H i)) ∧ BiInv (J i) (f i)) :
    (S.toList.map fun i => opJ (ν i) ρ (a.j i) (f i)).prod * opR μ ρ (doubleCosetIndicator₄ (a.U S J) 1) =
      (∏ i ∈ S, ((ν i).real (J i) : ℂ)) • opR μ ρ (a.F S f) := by
  have lc : ∀ (l : List I) i, IsLocallyConstantCompactSupport₂ (if i ∈ l then f i else doubleCosetIndicator₄ (J i) 1) := fun l i => by
    split_ifs; exacts [hf i, doubleCoset_locConstCompact (hJ i).1 (hJ i).2.1]
  have : ∀ l : List I, l.Nodup → (∀ i ∈ l, i ∈ S) → (l.map fun i => opJ (ν i) ρ (a.j i) (f i)).prod *
      opR μ ρ (doubleCosetIndicator₄ (a.U S J) 1) = (l.map fun i => ((ν i).real (J i) : ℂ)).prod •
        opR μ ρ (a.F S fun i => if i ∈ l then f i else doubleCosetIndicator₄ (J i) 1) := fun l nd hl => by
    induction l with
    | nil => simp [prodFun_doubleCoset]
    | cons k l ih =>
      have nd' := List.nodup_cons.1 nd
      have := a.step (μ := μ) ν hs (hl k List.mem_cons_self) (lc (k :: l)) (lc l) (hJ k).1 (by simpa using (hJ k).2.2)
        (if_neg nd'.1) fun i hi => by simp [hi]
      rw [if_pos List.mem_cons_self] at this
      rw [List.map_cons, List.prod_cons, mul_assoc, ih nd'.2 fun i hi => hl i (List.mem_cons_of_mem _ hi), mul_smul_comm, this,
        smul_smul, List.map_cons, List.prod_cons, mul_comm]
  rw [this _ S.nodup_toList (by simp), Finset.prod_map_toList]
  congr 2
  ext g
  simp only [F]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by simp [hi]
theorem vol (h1 : ∀ i, (ν i).real (a.K i) = 1) (S : Finset I) {J : ∀ i, Subgroup (H i)}
    (hJ : ∀ i, IsOpen (J i : Set (H i)) ∧ IsCompact (J i : Set (H i)) ∧ J i ≤ a.K i) :
    (μ.real (a.U S J) : ℂ) = (∏ i ∈ S, ((ν i).real (J i) : ℂ)) * μ.real (a.D ∅) := by
  let t : Rp G := ⟨ℂ, Representation.trivial ℂ G ℂ⟩
  have hs : SymplecticTransfer.Smooth t.π := fun y => by simp [t]
  have := LinearMap.congr_fun (a.op_F (μ := μ) ν hs S (f := fun i => doubleCosetIndicator₄ (a.K i) 1) (fun i => doubleCoset_locConstCompact (a.IsOpenLocalSubgroup₂ i) (a.Kc i))
    (J := J) fun i => ⟨(hJ i).1, (hJ i).2.1, fun k hk => subgroupIndicator_biInvariant k ((hJ i).2.2 hk)⟩) (1 : ℂ)
  have e : ∀ i, opJ (ν i) t (a.j i) (doubleCosetIndicator₄ (a.K i) 1) * 1 = 1 := fun i => LinearMap.ext fun y =>
    (opR_dcf_eq_smul_of_fixed (μ := ν i) (smooth_restrict₂ hs (a.cj i)) (a.IsOpenLocalSubgroup₂ i) (a.Kc i) (y := y) fun _ _ => rfl).trans (by rw [h1]; exact one_smul _ _)
  have e' := prod_abs _ 1 S.toList fun i _ => e i
  rw [mul_one] at e'
  rw [e', one_mul, prodFun_doubleCoset, LinearMap.smul_apply, opR_dcf_eq_smul_of_fixed hs (a.U_op S fun i => (hJ i).1) (a.U_cpt S fun i => (hJ i).2.1)
    fun _ _ => rfl, opR_dcf_eq_smul_of_fixed hs (a.U_op S a.IsOpenLocalSubgroup₂) (a.U_cpt S a.Kc) fun _ _ => rfl, U_K] at this
  exact (mul_one _).symm.trans (this.trans (by show _ * (_ * (1 : ℂ)) = _; rw [mul_one]))
end LocalFactorData
end UnitaryTraceFormula.FiniteRankTraceDecomposition
end
end
section
open scoped Classical Topology Pointwise
open MeasureTheory Filter
open AutomorphicComparison (Rp)
open SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.FiniteRankTraceDecomposition
variable {G I : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, LG (H i)]
namespace LocalFactorData
variable (a : LocalFactorData G H) (ν : ∀ i, Measure (H i)) [∀ i, IsTwoSidedHaarMeasure (ν i)] {R : Rp G} {σ : ∀ i, Rp (H i)}
structure IsCompatibleWithFactors (R : Rp G) (σ : ∀ i, Rp (H i)) : Prop where
  adm : SymplecticTransfer.Admis R.π
  irr : SymplecticTransfer.Irred R.π
  loc : ∀ i, SymplecticTransfer.Admis (σ i).π ∧ SymplecticTransfer.Irred (σ i).π ∧ ∃ T ∈ IntertwinersAlong (σ i) R (a.j i), T ≠ 0
variable {a}
theorem pi_comm {i x b} (h : a.P i b = 1) : Commute (R.π (a.j i x)) (R.π b) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, a.comm i x b h]
theorem IsCompatibleWithFactors.up (c : a.IsCompatibleWithFactors R σ) (i) (y) : y ∈ up R (a.j i) (⊤ : Submodule ℂ (σ i).Y) := by
  obtain ⟨T, hT, T0⟩ := (c.loc i).2.2
  rcases c.irr.2 (UnitaryDescentAscent.up R (a.j i) (⊤ : Submodule ℂ (σ i).Y)) (fun g y hy => up_le (X := (UnitaryDescentAscent.up R (a.j i) ⊤).comap (R.π g))
    (fun T hT u _ => by
      have h : a.P i ((a.j i (a.P i g))⁻¹ * g) = 1 := by simp [a.pj]
      have := mem_up (M := R) (i := a.j i) (D := ⊤) (j := R.π ((a.j i (a.P i g))⁻¹ * g) ∘ₗ T) (fun x v => by
        rw [LinearMap.comp_apply, hT]; exact (LinearMap.congr_fun (pi_comm h).eq _).symm)
        (u := (σ i).π (a.P i g) u) trivial
      rw [LinearMap.comp_apply, hT, ← Module.End.mul_apply, ← (pi_comm h).eq, ← map_mul, mul_inv_cancel_left] at this
      exact this) hy) with e | e
  · exact (T0 (LinearMap.ext fun u => (Submodule.eq_bot_iff _).1 e _ (mem_up hT trivial))).elim
  · rw [e]; trivial
theorem IsCompatibleWithFactors.lift (c : a.IsCompatibleWithFactors R σ) : ∃ Λ : ∀ i, Module.End ℂ (σ i).Y →ₗ[ℂ] Module.End ℂ R.Y, (∀ i x y, Λ i (x * y) = Λ i x * Λ i y) ∧
    (∀ i g, Λ i ((σ i).π g) = R.π (a.j i g)) ∧ (∀ i X, (∀ g, Commute (R.π (a.j i g)) X) → ∀ x, Commute (Λ i x) X) ∧
    (∀ i f, IsLocallyConstantCompactSupport₂ f → Λ i (opR (ν i) (σ i) f) = opJ (ν i) R (a.j i) f) ∧
    ∀ i y u, y ≠ 0 → u ≠ 0 → ∃ φ : (σ i).Y →ₗ[ℂ] ℂ, Λ i (φ.smulRight u) y ≠ 0 := by
  choose Λ L using fun i => UnitaryDescentAscent.lift (M := R) (i := a.j i) (ρ := σ i) ⟨(c.loc i).2.1, LocalHarmonicAnalysis.schur_adm (c.loc i).1 (c.loc i).2.1⟩
  refine ⟨Λ, fun i => (L i).mul, fun i g => LinearMap.ext fun y => (L i).act g y (c.up i y), fun i X hX x =>
    LinearMap.ext fun y => ((L i).comm (fun g y => (LinearMap.congr_fun (hX g).eq y).symm) x y (c.up i y)).symm,
    fun i f hf => LinearMap.ext fun y => up_ext (fun T hT u _ => ?_) y (c.up i y), fun i y u y0 u0 => (L i).ne (c.up i y) y0 u0⟩
  rw [(L i).app T hT]
  exact op_map (ρ' := rs R (a.j i)) (c.loc i).1.1 (smooth_restrict₂ c.adm.1 (a.cj i)) hf T hT u
theorem IsCompatibleWithFactors.tr (c : a.IsCompatibleWithFactors R σ) (h1 : ∀ i, (ν i).real (a.K i) = 1) (S : Finset I) : ∃ n : ℕ, ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ]
    (f : ∀ i, H i → ℂ), (∀ i, IsLocallyConstantCompactSupport₂ (f i)) → trR μ R (a.F S f) = μ.real (a.D ∅) * n * ∏ i ∈ S, trR (ν i) (σ i) (f i) := by
  obtain ⟨Λ, m, act, cm, op, -⟩ := c.lift ν
  have hc : ∀ i k, i ≠ k → ∀ x y, Commute (Λ i x) (Λ k y) := fun i k e x y =>
    cm i _ (fun g => (cm k _ (fun g' => pi_comm (a.pj' i k e.symm g)) y).symm) x
  have hc' : ∀ (x : ∀ i, Module.End ℂ (σ i).Y) i k, Commute (Λ i (x i)) (Λ k (x k)) := fun x i k => by
    by_cases e : i = k
    · subst e; exact Commute.refl _
    · exact hc i k e _ _
  obtain ⟨E, e1, e2, e3, e4⟩ := ex_E c.adm.1 (a.U_cpt S (J := ⊥) fun i => isCompact_singleton)
  have hE : ∀ i ∈ S.toList, ∀ x, Commute (Λ i x) E := fun i hi x => e4 _ fun k hk =>
    cm i _ (fun g => pi_comm ((a.mem_U.1 hk).2 i (Finset.mem_toList.1 hi))) x
  have hE' : ∀ x : ∀ i, Module.End ℂ (σ i).Y, Commute (S.toList.map fun i => Λ i (x i)).prod E := fun x =>
    Commute.list_prod_left _ _ fun y hy => by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; exact hE q hq _
  have ex : ∀ i, ∃ (u : (σ i).Y) (φ : (σ i).Y →ₗ[ℂ] ℂ) (J : Subgroup (H i)), φ u = 1 ∧ IsOpen (J : Set (H i)) ∧
      ∀ k ∈ J, (σ i).π k u = u := fun i => by
    have := (c.loc i).2.1.1
    obtain ⟨u, hu⟩ := exists_ne (0 : (σ i).Y)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hu
    obtain ⟨J, h, -, h'⟩ := (a.groupStructure₂ i).fix (c.loc i).1.1 u
    exact ⟨u, φ, J, hφ, h, h'⟩
  choose u φ J hu Jo Ju using ex
  set Q := (S.toList.map fun i => Λ i ((φ i).smulRight (u i))).prod with hQ
  have fr : HasFiniteRank (Q * E) := by
    have := SymplecticTransfer.LB.fd_adm c.adm (a.U_op S Jo)
    refine Submodule.finiteDimensional_of_le (S₂ := SymplecticTransfer.LB.fx R.π (a.U S J)) ?_
    rintro _ ⟨y, rfl⟩ g hg
    refine LinearMap.congr_fun (a.U_ind (fun g => R.π g * (Q * E) = Q * E) (fun x y hx hy => by
      rw [map_mul, mul_assoc, hy, hx]) (fun i hi x hx => ?_) (fun g hg => ?_) g hg) y
    · obtain ⟨r, h, -⟩ := pull _ (hc' fun i => (φ i).smulRight (u i)) _ (Finset.mem_toList.2 hi)
      rw [hQ, h, ← mul_assoc, ← mul_assoc, ← act, ← m]
      congr 3; ext y; simp [Ju i x hx]
    · rw [(hE' _).eq, ← mul_assoc, e1 g hg]
  have EE : E * E = E := LinearMap.ext fun y => e2 _ fun k hk => LinearMap.congr_fun (e1 k hk) y
  have QQ : Q * Q = Q := prod_abs _ _ _ fun i hi => by
    obtain ⟨r, h, -⟩ := pull _ (hc' fun i => (φ i).smulRight (u i)) _ hi
    rw [hQ, h, ← mul_assoc, ← m]
    congr 2; ext y; simp [hu]
  obtain ⟨n, hn⟩ := exists_ftr_eq_natCast_of_idempotent fr (by rw [mul_assoc, ← mul_assoc E, ← (hE' _).eq, mul_assoc, EE, ← mul_assoc, QQ])
  refine ⟨n, fun μ _ f hf => ?_⟩
  obtain ⟨J', hJ⟩ := a.lev hf
  have k := multi Λ m hc φ u hu (fun i => opR (ν i) (σ i) (f i)) _ S.nodup_toList
    (fun i _ => op_fd (a.groupStructure₂ i) (c.loc i).1 (hf i)) E hE fr
  rw [hn, Finset.prod_map_toList] at k
  have o := a.op_F (μ := μ) ν c.adm.1 S hf (J := J') fun i => ⟨(hJ i).1, (hJ i).2.1, (hJ i).2.2.2⟩
  simp only [← fun i => op i _ (hf i)] at o
  set A := (S.toList.map fun i => Λ i (opR (ν i) (σ i) (f i))).prod with hA
  have Uo := a.U_op S fun i => (hJ i).1
  have Uc := a.U_cpt S fun i => (hJ i).2.1
  have inv := a.U_ind (S := S) (J := J') (fun g => A * E * R.π g = A * E) (fun x y hx hy => by
      rw [map_mul, ← mul_assoc, hx, hy]) (fun i hi x hx => by
      obtain ⟨r, -, h⟩ := pull _ (hc' fun i => opR (ν i) (σ i) (f i)) _ (Finset.mem_toList.2 hi)
      rw [(hE' _).eq, h, mul_assoc, mul_assoc, ← act, ← m]
      congr 3
      exact LinearMap.ext fun y => (op_fix (c.loc i).1.1 (hf i) (hJ i).2.2.2 hx y).2) fun g hg => by rw [mul_assoc, e3 g hg]
  have : A * opR μ R (doubleCosetIndicator₄ (a.U S J') 1) = (μ.real (a.U S J') : ℂ) • (A * E) := LinearMap.ext fun y => dual_ext fun l => by
    have := dual_opR_dcf_eq_measureReal_mul (μ := μ) c.adm.1 Uo Uc (l ∘ₗ (A * E)) (y := y) fun k hk => congrArg l (LinearMap.congr_fun (inv k hk) y)
    rw [LinearMap.comp_apply, Module.End.mul_apply, e2 _ fun k hk => (op_fix c.adm.1 (doubleCoset_locConstCompact Uo Uc) subgroupIndicator_biInvariant
      (a.mem_U.2 ⟨(a.mem_U.1 hk).1, fun i hi => by rw [show a.P i k = 1 from (a.mem_U.1 hk).2 i hi]; exact one_mem _⟩) y).1] at this
    simpa using this
  rw [this, a.vol ν h1 S fun i => ⟨(hJ i).1, (hJ i).2.1, (hJ i).2.2.1⟩, mul_smul] at o
  have z : (∏ i ∈ S, ((ν i).real (J' i) : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => vol_ne (hJ i).1 (hJ i).2.1
  have o' := smul_right_injective _ z o
  have v := vol_ne (μ := μ) (a.D_op ∅) (a.U_K ∅ ▸ a.U_cpt ∅ a.Kc)
  have fd : HasFiniteRank (A * E) := by
    have : A * E = (μ.real (a.D ∅) : ℂ)⁻¹ • opR μ R (a.F S f) + 0 := by rw [← o', smul_smul, inv_mul_cancel₀ v]; simp
    rw [this]; exact HasFiniteRank.lin (op_fd a.lg c.adm (a.prodFun_locConstCompact S hf)) fr_zero _
  rw [trR, ← o', finiteRankTrace_smul fd, k]
  simp only [trR]; ring
theorem IsCompatibleWithFactors.sph (c : a.IsCompatibleWithFactors R σ) (h1 : ∀ i, (ν i).real (a.K i) = 1)
    (hs : ∀ i, AutomorphicRepresentationsGL.Fixes (σ i) (a.K i) → trR (ν i) (σ i) (doubleCosetIndicator₄ (a.K i) 1) = 1) {S₀} {J : ∀ i, Subgroup (H i)}
    (hJ : ∀ i, IsOpen (J i : Set (H i)) ∧ IsCompact (J i : Set (H i))) (hy : AutomorphicRepresentationsGL.Fixes R (a.U S₀ J)) :
    (∀ i ∉ S₀, AutomorphicRepresentationsGL.Fixes (σ i) (a.K i)) ∧ ∃ n : ℕ, 0 < n ∧ ∀ S, S₀ ⊆ S → ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ]
      (f : ∀ i, H i → ℂ), (∀ i, IsLocallyConstantCompactSupport₂ (f i)) → trR μ R (a.F S f) = μ.real (a.D ∅) * n * ∏ i ∈ S, trR (ν i) (σ i) (f i) := by
  obtain ⟨y, y0, hy⟩ := hy
  have sp : ∀ i ∉ S₀, AutomorphicRepresentationsGL.Fixes (σ i) (a.K i) := fun i hi => by
    obtain ⟨Λ, -, -, -, op, -⟩ := c.lift ν
    have l := doubleCoset_locConstCompact (a.IsOpenLocalSubgroup₂ i) (a.Kc i)
    by_contra n
    have : opR (ν i) (σ i) (doubleCosetIndicator₄ (a.K i) 1) = 0 := LinearMap.ext fun u => by_contra fun e =>
      n ⟨_, e, fun k hk => (op_fix (c.loc i).1.1 l subgroupIndicator_biInvariant hk u).1⟩
    have e := op i _ l
    rw [this, map_zero] at e
    have := opR_dcf_eq_smul_of_fixed (μ := ν i) (smooth_restrict₂ c.adm.1 (a.cj i)) (a.IsOpenLocalSubgroup₂ i) (a.Kc i) (y := y) fun k hk => hy _
      (a.mem_U.2 ⟨a.mem_D.2 ⟨a.inclusionMem i k, fun w _ => by
        by_cases e : w = i
        · subst e; rwa [a.pj]
        · rw [a.pj' i w e]; exact one_mem _⟩, fun w hw => by rw [a.pj' i w fun e => hi (e ▸ hw)]; exact one_mem _⟩)
    rw [h1] at this
    exact y0 (((one_smul ℂ y).symm.trans this.symm).trans (LinearMap.congr_fun e y).symm)
  refine ⟨sp, ?_⟩
  obtain ⟨n, hn⟩ := c.tr ν h1 S₀
  let f₀ : ∀ i, H i → ℂ := fun i => doubleCosetIndicator₄ (if i ∈ S₀ then J i else a.K i) 1
  have l₀ : ∀ i, IsLocallyConstantCompactSupport₂ (f₀ i) := fun i => by
    simp only [f₀]; split_ifs; exacts [doubleCoset_locConstCompact (hJ i).1 (hJ i).2, doubleCoset_locConstCompact (a.IsOpenLocalSubgroup₂ i) (a.Kc i)]
  have nz : ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ], trR μ R (a.F S₀ f₀) ≠ 0 := fun μ _ => by
    have Uo := a.U_op S₀ fun i => (hJ i).1
    have Uc := a.U_cpt S₀ fun i => (hJ i).2
    have : a.F S₀ f₀ = doubleCosetIndicator₄ (a.U S₀ J) 1 := by
      rw [← prodFun_doubleCoset]; ext g; simp only [F]; congr 1; exact Finset.prod_congr rfl fun i hi => by simp [f₀, hi]
    rw [this, trR_dcf_eq_measureReal_mul_finrank c.adm Uo Uc]
    have := SymplecticTransfer.LB.fd_adm c.adm Uo
    refine mul_ne_zero (vol_ne Uo Uc) (Nat.cast_ne_zero.2 fun e => y0 ?_)
    exact (Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 e) y hy
  by_cases ex : ∃ μ : Measure G, IsTwoSidedHaarMeasure μ
  swap
  · exact ⟨1, one_pos, fun S _ μ h => (ex ⟨μ, h⟩).elim⟩
  obtain ⟨μ₀, _⟩ := ex
  have n0 := nz μ₀
  refine ⟨n, Nat.pos_of_ne_zero fun e => n0 (by rw [hn μ₀ _ l₀, e]; simp), fun S hS μ _ f hf => ?_⟩
  obtain ⟨n', hn'⟩ := c.tr ν h1 S
  have e := hn' μ₀ _ l₀
  rw [a.F_mono hS (fun i hi => by simp [f₀, hi]), ← Finset.prod_subset hS fun i _ hi => by
    simpa [f₀, hi] using hs i (sp i hi)] at e
  have e' := hn μ₀ _ l₀
  have : (n' : ℂ) = n := by
    rw [e'] at n0
    exact mul_left_cancel₀ (left_ne_zero_of_mul (left_ne_zero_of_mul n0))
      (mul_right_cancel₀ (right_ne_zero_of_mul n0) (e.symm.trans e'))
  rw [hn' μ f hf, this]
include ν in
theorem IsCompatibleWithFactors.fix (c : a.IsCompatibleWithFactors R σ) {S₀ S} {J₀ J : ∀ i, Subgroup (H i)} (hy : AutomorphicRepresentationsGL.Fixes R (a.U S₀ J₀)) (hJ : ∀ i, AutomorphicRepresentationsGL.Fixes (σ i) (J i))
    (hS : ∀ i ∉ S, J i = a.K i) : AutomorphicRepresentationsGL.Fixes R (a.U S J) := by
  obtain ⟨Λ, m, act, cm, -, ne⟩ := c.lift ν
  have : ∀ T ⊆ S₀ ∪ S, ∃ y : R.Y, y ≠ 0 ∧ (∀ g ∈ a.U (S₀ ∪ S) ⊥, R.π g y = y) ∧ ∀ i ∈ T, ∀ x ∈ J i, R.π (a.j i x) y = y := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨y, y0, hy⟩ := hy
      refine fun _ => ⟨y, y0, fun g hg => hy g ?_, by simp⟩
      obtain ⟨h1, h2⟩ := a.mem_U.1 hg
      refine a.mem_U.2 ⟨a.mem_D.2 ⟨(a.mem_D.1 h1).1, fun i _ => ?_⟩, fun i hi => ?_⟩
      · by_cases e : i ∈ S₀ ∪ S
        · rw [show a.P i g = 1 from h2 i e]; exact one_mem _
        · exact (a.mem_D.1 h1).2 i e
      · rw [show a.P i g = 1 from h2 i (Finset.mem_union_left _ hi)]; exact one_mem _
    | insert i T hi ih =>
      intro hT
      obtain ⟨y, y0, h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hT)
      obtain ⟨u, u0, hu⟩ := hJ i
      obtain ⟨φ, hφ⟩ := ne i y u y0 u0
      have k : ∀ g, a.P i g = 1 → R.π g y = y → R.π g (Λ i (φ.smulRight u) y) = Λ i (φ.smulRight u) y := fun g hg e =>
        (LinearMap.congr_fun (cm i _ (fun _ => pi_comm hg) _).eq y).symm.trans (congrArg _ e)
      refine ⟨_, hφ, fun g hg => k g ((a.mem_U.1 hg).2 i (hT (Finset.mem_insert_self _ _))) (h1 g hg), fun w hw x hx => ?_⟩
      by_cases e : w = i
      · subst e
        rw [← act, ← Module.End.mul_apply, ← m]
        congr 2; ext y; simp [hu x hx]
      · exact k _ (a.pj' w i (Ne.symm e) x) (h2 w ((Finset.mem_insert.1 hw).resolve_left e) x hx)
  obtain ⟨y, y0, h1, h2⟩ := this _ subset_rfl
  refine ⟨y, y0, fun g hg => a.U_ind (S := S₀ ∪ S) (J := J) (fun g => R.π g y = y) (fun x z hx hz => by
    rw [map_mul, Module.End.mul_apply, hz, hx]) h2 h1 g ?_⟩
  obtain ⟨h1, h2⟩ := a.mem_U.1 hg
  refine a.mem_U.2 ⟨a.mem_D.2 ⟨(a.mem_D.1 h1).1, fun i hi => (a.mem_D.1 h1).2 i fun e => hi (Finset.mem_union_right _ e)⟩,
    fun i _ => ?_⟩
  by_cases e : i ∈ S
  · exact h2 i e
  · rw [hS i e]; exact (a.mem_D.1 h1).2 i e
end LocalFactorData
section sum
variable {M : Rp G} {s : Set (Submodule ℂ M.Y)} {p : s → Module.End ℂ M.Y}
def sub (M : Rp G) (N : Submodule ℂ M.Y) (h : IsIrreducibleSubrepresentation M N) : Rp G := ⟨N, LocA.invariantSubrepresentation₂ M N h.2.1⟩
theorem Dec.tr (d : Dec M s p) (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hM : IsSmoothAdmissibleUnitarisable M) (μ : Measure G) [IsTwoSidedHaarMeasure μ] {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) :
    {i : s | opR μ (sub M i.1 (d.irr i)) f ≠ 0}.Finite ∧ trR μ M f = ∑ᶠ i : s, trR μ (sub M i.1 (d.irr i)) f := by
  have fd := op_fd (μ := μ) lg hM.2.1 hf
  have fin := d.fin (LinearMap.range (opR μ M f))
  have sm := fun i : s => LocA.sub_adm M i.1 (d.irr i) hM
  have o : ∀ (i : s) (y : i.1), (opR μ (sub M i.1 (d.irr i)) f y).1 = opR μ M f y.1 := fun i y =>
    op_map (ρ := sub M i.1 (d.irr i)) (sm i).1 hM.1 hf i.1.subtype (fun _ _ => rfl) y
  have z : ∀ i ∉ fin.toFinset, opR μ (sub M i.1 (d.irr i)) f = 0 := fun i hi => LinearMap.ext fun y => by_contra fun e =>
    hi (fin.mem_toFinset.2 ⟨_, ⟨y.1, rfl⟩, by
      rw [← o i y]; exact fun h => e (Subtype.ext ((d.self i _ (Subtype.prop _)).symm.trans h))⟩)
  refine ⟨fin.toFinset.finite_toSet.subset fun i hi => by_contra fun e => hi (z i e), ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := fin.toFinset) _ fun i hi => by_contra fun e => hi (by rw [trR, z i e, finiteRankTrace_zero])]
  have e : opR μ M f = ∑ i ∈ fin.toFinset, p i * opR μ M f := LinearMap.ext fun y => by
    rw [LinearMap.sum_apply]
    exact (d.sum' _ fun i hi => by_contra fun e => hi (fin.mem_toFinset.2 ⟨_, ⟨y, rfl⟩, e⟩)).symm
  rw [trR, congrArg finiteRankTrace₃ e, (hasFiniteRank_sum_and_trace_sum _ _ fun i => HasFiniteRank.mul_l fd (p i)).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  let q : M.Y →ₗ[ℂ] i.1 := (p i).codRestrict _ (d.mem i)
  have h1 : p i * opR μ M f = i.1.subtype ∘ₗ (opR μ (sub M i.1 (d.irr i)) f ∘ₗ q) := LinearMap.ext fun y =>
    (op_map hM.1 hM.1 hf (p i) (d.eqv i) y).trans (o i (q y)).symm
  have f1 := op_fd (μ := μ) (ρ := sub M i.1 (d.irr i)) lg (sm i) hf
  have f2 : HasFiniteRank (opR μ (sub M i.1 (d.irr i)) f ∘ₗ q) := Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  refine (congrArg finiteRankTrace₃ h1).trans ((ftr_comp_comm_of_finiteRank_right _ _ f2).trans (congrArg finiteRankTrace₃ (LinearMap.ext fun y => ?_)))
  exact congrArg (opR μ (sub M i.1 (d.irr i)) f) (Subtype.ext (d.self i _ y.2))
end sum
end UnitaryTraceFormula.FiniteRankTraceDecomposition
end
end
