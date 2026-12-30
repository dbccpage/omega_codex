import Gln.AnabelianGeometry.TeichmullerForms.Hecke.WeaklySpecial
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Analytification
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Interior
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.RamifiedTower
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Charts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* ℂ}

namespace Ramification
open Transfer Purity
open scoped Pointwise

variable {K K' : IntermediateField Qbar F} {t t' : Set F} {s : F} {z : Point F} {U : Set (Point F)}

def centre (K : IntermediateField Qbar F) (hs : z.InChart t s) : PrimeSpectrum (chart K t s) :=
  ⟨RingHom.ker (z.eval (chart K t s) hs.chart_le), RingHom.ker_isPrime _⟩

theorem centre_mem_smoothLocus_iff (ht : IsLinearSystem K t) (hs : z.InChart t s) :
    centre K hs ∈ Algebra.smoothLocus Qbar (chart K t s) ↔ Algebra.FormallySmooth Qbar (z.localRing ht) := by
  have hle : chart K t s ≤ z.localRing ht := fun _ => hs.mem_stalk
  let := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower Qbar (chart K t s) (z.localRing ht) := .of_algebraMap_eq fun _ => rfl
  have : IsLocalization (centre K hs).asIdeal.primeCompl (z.localRing ht) := by
    refine (isLocalization_iff _ _).2 ⟨fun b => ?_, fun f => ?_,
      fun e => ⟨1, by rw [Subalgebra.inclusion_injective hle e]⟩⟩
    · exact .of_mul_eq_one ⟨_, Point.inv_mem_stalk (hs.mem_stalk b.1.2) b.2⟩
        (Subtype.ext (mul_inv_cancel₀ (z.ne_zero_of_value_ne_zero b.2)))
    · obtain ⟨b, hb, h0, hbf⟩ := (hs.mem_stalk_iff ht).1 f.2
      exact ⟨(⟨_, hbf⟩, ⟨⟨b, hb⟩, h0⟩), Subtype.ext (mul_comm _ _)⟩
  exact Algebra.FormallySmooth.iff_of_equiv
    ((Localization.algEquiv (centre K hs).asIdeal.primeCompl (z.localRing ht)).restrictScalars Qbar)

theorem smooth_chart (A : Transfer.PeriodMap p F) (ht : IsLinearSystem A.X t) (hs : s ∈ t)
    (h : ∀ z : Point F, z.stalk A.X A.t = z.stalk A.X t) : Algebra.Smooth Qbar (chart A.X t s) := by
  have : Algebra.FinitePresentation Qbar (chart A.X t s) :=
    Algebra.FinitePresentation.of_finiteType.1 ((Subalgebra.fg_iff_finiteType _).1 (chart_fg ht hs A.fg))
  refine ⟨Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun P => ?_), this⟩
  obtain ⟨z, hz, hP⟩ := exists_point_of_ne_top ht hs P.2.ne_top
  refine ((PrimeSpectrum.le_iff_specializes P (centre A.X hz)).1 hP).mem_open Algebra.isOpen_smoothLocus ?_
  obtain ⟨s', hs'⟩ := A.isLinearSystem.exists_inChart z
  have := A.smooth s' hs'.1
  rw [centre_mem_smoothLocus_iff ht, ← show z.localRing A.isLinearSystem = z.localRing ht from
    SetLike.coe_injective (h z), ← centre_mem_smoothLocus_iff _ hs', Algebra.smoothLocus_eq_univ]
  trivial

theorem apply_mem_chart (ht : IsLinearSystem K t) (hs : s ∈ t) (σ : F ≃ₐ[K] F) {f : F} (hf : f ∈ chart ⊤ t s) :
    σ f ∈ chart ⊤ t s :=
  map_mem_chart (σ := σ.toRingEquiv) ht.finite (fun s hs => σ.commutes ⟨s, ht.subset hs⟩) hs hf trivial

theorem isFixedBy_iff (ht : IsLinearSystem K t) (hs : z.InChart t s) (σ : F ≃ₐ[K] F) :
    z.IsFixedBy ⊤ t σ ↔ ∀ f ∈ chart ⊤ t s, z (σ f) = z f := by
  have hσ : ∀ s ∈ t, σ.toRingEquiv s = s := fun s hs => σ.commutes ⟨s, ht.subset hs⟩
  have e : ∀ f, z.map σ.toRingEquiv f = z (σ.symm f) := fun f => by
    rw [Point.value_map, constants_algEquiv]; rfl
  refine (Point.isFixedBy_iff (ht.mono le_top) hσ fun _ => Iff.rfl).trans ?_
  rw [((Point.inChart_map hσ).2 hs).sameCentre_iff (ht.mono le_top)]
  simp only [e, hs, true_and]
  exact ⟨fun h f hf => by simpa using (h _ (apply_mem_chart ht hs.1 σ hf)).symm,
    fun h f hf => by simpa using (h _ (apply_mem_chart ht hs.1 σ.symm hf)).symm⟩

theorem algEquiv_ext (A : Transfer.PeriodMap p F) (hs : s ∈ A.t) {σ τ : F ≃ₐ[A.X] F}
    (h : ∀ f ∈ chart ⊤ A.t s, σ f = τ f) : σ = τ := by
  have hle : IntermediateField.adjoin Qbar A.t ≤ .adjoin Qbar ((· / s) '' A.t) :=
    IntermediateField.adjoin_le_iff.2 fun x hx => by
      have hm := Set.image_subset_iff.1 (IntermediateField.subset_adjoin Qbar ((· / s) '' A.t))
      simpa [A.isLinearSystem.ne_zero hs] using IntermediateField.div_mem _ (hm hx) (hm A.one_mem)
  ext f
  obtain ⟨b, hb, h0, hbf⟩ := exists_mul_mem_chart (t := A.t) (s := s) (f := f)
    ((A.isAlgebraic.isAlgebraic f).ringHom_of_comp_eq (IntermediateField.inclusion hle) (RingHom.id F)
      (IntermediateField.inclusion_injective hle) rfl)
  have hb := h b (mem_chart.2 ⟨trivial, isIntegral_algebraMap (x := (⟨b, hb⟩ : Algebra.adjoin Qbar _))⟩)
  simpa [hb, h0] using h _ (mem_chart.2 ⟨trivial, hbf⟩)

def boundaryIdeal (K : IntermediateField Qbar F) (t : Set F) (s : F) (U : Set (Point F)) : Ideal (chart K t s) :=
  ⨅ (z : Point F) (hs : z.InChart t s) (_ : z ∉ U), (centre K hs).asIdeal

theorem mem_boundaryIdeal {f : chart K t s} :
    f ∈ boundaryIdeal K t s U ↔ ∀ z : Point F, z.InChart t s → z ∉ U → z f = 0 := by
  simp [boundaryIdeal, centre]

theorem exists_finset_vanishesTo {A : Transfer.PeriodMap p F} (hU : IsInterior A U) (hs : s ∈ A.t)
    {f : chart A.X A.t s} (hf : f ∈ boundaryIdeal A.X A.t s U) (n : ℕ) :
    ∃ S : Finset F, ∀ (K : IntermediateField Qbar F) (hK : A.X ≤ K), (S : Set F) ⊆ K →
      Algebra.Smooth Qbar (chart K A.t s) → ∀ z ∉ U, ∀ hz : z.InChart A.t s,
        VanishesTo Qbar (centre K hz).asIdeal n (Subalgebra.inclusion (chart_mono hK) f) := by
  have ht := A.isLinearSystem
  have := A.isGalois
  have := A.smooth s hs
  have hle : chart A.X A.t s ≤ chart ⊤ A.t s := chart_mono le_top
  let := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower Qbar (chart A.X A.t s) (chart ⊤ A.t s) := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul (chart A.X A.t s) (chart ⊤ A.t s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  let : MulSemiringAction (F ≃ₐ[A.X] F) (chart ⊤ A.t s) :=
    @IsInvariantSubring.toMulSemiringAction _ _ _ _ _ (chart ⊤ A.t s).toSubring ⟨fun σ _ => apply_mem_chart ht hs σ⟩
  have : SMulCommClass (F ≃ₐ[A.X] F) (chart A.X A.t s) (chart ⊤ A.t s) :=
    ⟨fun σ a b => Subtype.ext (map_smul σ (⟨a, a.2.1⟩ : A.X) b.1)⟩
  have : Algebra.IsInvariant (chart A.X A.t s) (chart ⊤ A.t s) (F ≃ₐ[A.X] F) := ⟨fun b hb => by
    obtain ⟨x, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := A.X) b.1).2 fun σ =>
      congrArg Subtype.val (hb σ)
    exact ⟨⟨b, e ▸ x.2, b.2.2⟩, rfl⟩⟩
  have : FaithfulSMul (F ≃ₐ[A.X] F) (chart ⊤ A.t s) :=
    ⟨fun h => algEquiv_ext A hs fun f hf => congrArg Subtype.val (h ⟨f, hf⟩)⟩
  have : IsIntegrallyClosedIn (chart ⊤ A.t s) F := isIntegrallyClosedIn_iff.2
    ⟨Subtype.val_injective, fun h => ⟨⟨_, mem_chart_of_isIntegral (K' := ⊤) trivial h⟩, rfl⟩⟩
  have := IsIntegrallyClosed.of_isIntegrallyClosedIn (chart ⊤ A.t s) F
  let : TopologicalSpace (chart ⊤ A.t s) := ⊥
  have : DiscreteTopology (chart ⊤ A.t s) := ⟨rfl⟩
  have : ContinuousSMul (F ≃ₐ[A.X] F) (chart ⊤ A.t s) := continuousSMul_iff_stabilizer_isOpen.2 fun b =>
    Subgroup.isOpen_mono (fun _ h => Subtype.ext h) (stabilizer_isOpen_of_isIntegral (K := A.X) b.1)
  obtain ⟨S, hS, h⟩ := exists_finite_vanishesTo Qbar (R := chart ⊤ A.t s) (G := F ≃ₐ[A.X] F) (f := f)
    (fun M hM σ hσ e => by
      obtain ⟨z, hz, hzM⟩ := exists_point_of_ne_top (ht.mono le_top) hs hM.ne_top
      obtain rfl := hM.eq_of_le (centre ⊤ hz).2.ne_top hzM
      refine mem_boundaryIdeal.1 hf z hz fun hzU => hσ (hU.free z hzU σ ((isFixedBy_iff ht hz σ).2 fun b hb => ?_))
      have : z (σ.restrictScalars Qbar (b - algebraMap Qbar F (z b))) = 0 :=
        e.le (Ideal.smul_mem_pointwise_smul σ (⟨b, hb⟩ - algebraMap Qbar _ (z b)) _
          (by simp [centre, z.value_sub (hz.chart_le hb) (z.algebraMap_mem _)]))
      rwa [map_sub, AlgEquiv.commutes, AlgEquiv.restrictScalars_apply,
        z.value_sub (hz.chart_le (apply_mem_chart ht hs σ hb)) (z.algebraMap_mem _), z.value_algebraMap,
        sub_eq_zero] at this) n
  refine ⟨(hS.image Subtype.val).toFinset, fun K hK hSK _ z hzU hz => ?_⟩
  rw [Set.Finite.coe_toFinset] at hSK
  exact h (chart K A.t s) (Subalgebra.inclusion (chart_mono hK)).toRingHom
    (Subalgebra.inclusion (chart_mono le_top)) (Subalgebra.inclusion_injective _) (fun _ => rfl)
    (fun b hb => ⟨⟨b, hSK ⟨b, hb, rfl⟩, b.2.2⟩, rfl⟩) (z.eval _ hz.chart_le)
    ((hU.ramified z hzU).mono fun σ hσ b => (isFixedBy_iff ht hz σ).1 hσ b b.2)

theorem exists_point_inChart (ht : IsLinearSystem K t) (ht' : IsLinearSystem K' t') {x : ComplexPoint ι K' t'}
    (hs : s ∈ t) (hx : chart K t s ≤ x.ring) {u : Set F} (hu : u.Finite) (h : u ⊆ x.ring) :
    ∃ z : Point F, z.InChart t s ∧ (∀ f ∈ z.stalk K' t', f ∈ x.ring ∧ (x f = 0 → z f = 0)) ∧
      ∀ f ∈ u, f ∈ z.stalk K' t' ∧ (z f = 0 → x f = 0) := by
  have := x.exists_point ht' (hu.union (ht.finite.image (· / s))).toFinset
  simp only [Set.Finite.mem_toFinset] at this
  obtain ⟨z, h1, h2⟩ := this
    (Set.union_subset h (Set.image_subset_iff.2 fun _ hs' => hx (div_mem_chart ht hs hs')))
  exact ⟨z, ⟨hs, fun s' hs' => Point.mem_ring_of_mem_stalk (h2 _ (.inr ⟨s', hs', rfl⟩)).1⟩, h1,
    fun f hf => h2 f (.inl hf)⟩

theorem mem_complexPoints_iff (ht : IsLinearSystem K t) (hU : IsZariskiOpen K t U) {x : ComplexPoint ι K t}
    (hx : x.InChart s) : x ∈ complexPoints ι K t U ↔ ∃ f ∈ boundaryIdeal K t s U, x f ≠ 0 := by
  constructor
  · rintro ⟨z, hzU, hzx⟩
    obtain ⟨s', hs', h, hh, h0, hU⟩ := hU z hzU
    have hu := (ht.finite.image (· / s')).insert h⁻¹
    obtain ⟨w, hw, h1, h2⟩ := exists_point_inChart ht ht hx.1 hx.2 hu <| Set.Subset.trans (Set.insert_subset
      (Point.inv_mem_stalk (hs'.mem_stalk hh) h0)
      (Set.image_subset_iff.2 fun _ e => hs'.mem_stalk (div_mem_chart ht hs'.1 e))) hzx
    obtain ⟨b, hb, hb0, hbu⟩ := hw.exists_denominator ht hu fun f hf => (h2 f hf).1
    refine ⟨⟨b, hb⟩, mem_boundaryIdeal.2 fun y hy => not_imp_comm.1 fun hyb => ?_,
      mt (h1 b (hw.mem_stalk hb)).2 hb0⟩
    have hm := fun f hf => Point.mem_ring_of_mem_stalk ⟨s, hy, b, hb, hyb, hbu f hf⟩
    have hy' : y.InChart t s' := ⟨hs'.1, fun a ha => hm _ (.inr ⟨a, ha, rfl⟩)⟩
    exact hU y hy' (y.value_ne_zero_iff.2 ⟨z.ne_zero_of_value_ne_zero h0, hy'.chart_le hh, hm _ (.inl rfl)⟩)
  · rintro ⟨f, hf, h0⟩
    obtain ⟨z, hz, h1, h2⟩ := exists_point_inChart ht ht hx.1 hx.2 (Set.finite_singleton f.1)
      (Set.singleton_subset_iff.2 (hx.2 f.2))
    exact ⟨z, by_contra fun hzU => h0 ((h2 _ rfl).2 (mem_boundaryIdeal.1 hf z hz hzU)), fun f hf => (h1 f hf).1⟩

section above
variable {A A' : Transfer.PeriodMap p F} {x : ComplexPoint ι A'.X A'.t} {y : ComplexPoint ι A.X A.t}

theorem chart_le_ring (hA : IsAbove A' A) (h : x.LiesOver y) (hy : y.InChart s) : chart A'.X A.t s ≤ x.ring := by
  obtain ⟨z, hz, h1, -⟩ := exists_point_inChart A.isLinearSystem A'.isLinearSystem hy.1
    (fun f hf => (h f (hy.2 hf)).1) Set.finite_empty (Set.empty_subset _)
  exact fun f hf => (h1 f ((hA.stalk_eq z).ge (hz.mem_stalk hf))).1

theorem value_eq_zero (hA : IsAbove A' A) (h : x.LiesOver y) (hy : y.InChart s)
    (hU : y ∉ complexPoints ι A.X A.t U) {f : F} (hf : f ∈ x.ring)
    (h0 : ∀ z : Point F, z.InChart A.t s → z ∉ U → z f = 0) : x f = 0 := by
  obtain ⟨z, hz, h1, h2⟩ := exists_point_inChart A.isLinearSystem A'.isLinearSystem hy.1
    (fun f hf => (h f (hy.2 hf)).1) (Set.finite_singleton f) (Set.singleton_subset_iff.2 hf)
  refine (h2 f rfl).2 (h0 z hz fun hzU => hU ⟨z, hzU, fun a ha => ?_⟩)
  obtain ⟨b, hb, hb0, hba⟩ := (hz.mem_stalk_iff A.isLinearSystem).1 ha
  refine (hy.mem_ring_iff A.isLinearSystem).2 ⟨b, hb, ?_, hba⟩
  rw [← (h b (hy.2 hb)).2]
  exact mt (h1 b ((hA.stalk_eq z).ge (hz.mem_stalk (chart_mono hA.le hb)))).2 hb0

theorem isBigO_of_vanishesTo (hA : IsAbove A' A) {φ : ℂ → ComplexPoint ι A'.X A'.t}
    {ψ : ℂ → ComplexPoint ι A.X A.t} (h : ∀ c, (φ c).LiesOver (ψ c)) (hψ : ∀ᶠ c in 𝓝 0, (ψ c).InChart s)
    (hφ : ∀ b ∈ (φ 0).ring, AnalyticAt ℂ (fun c => φ c b) 0) (hU : ψ 0 ∉ complexPoints ι A.X A.t U) {n : ℕ}
    {f : chart A'.X A.t s} (hf : ∀ z ∉ U, ∀ hz : z.InChart A.t s, VanishesTo Qbar (centre A'.X hz).asIdeal n f) :
    (fun c => φ c f) =O[𝓝 0] fun c : ℂ => c ^ n := by
  have h0 := hψ.self_of_nhds
  have := smooth_chart A' (A.isLinearSystem.mono hA.le) h0.1 hA.stalk_eq
  have hχ : ∀ c, ∃ χ : chart A'.X A.t s →+* ℂ, (∀ a, χ (algebraMap Qbar _ a) = ι a) ∧
      ((ψ c).InChart s → ∀ b : chart A'.X A.t s, φ c b = χ b) := fun c => by
    obtain ⟨d, hd, e⟩ : ∃ d, (ψ d).InChart s ∧ ((ψ c).InChart s → c = d) := by
      by_cases hc : (ψ c).InChart s
      exacts [⟨c, hc, fun _ => rfl⟩, ⟨0, h0, fun e => (hc e).elim⟩]
    exact ⟨(φ d).eval.comp (Subalgebra.inclusion (chart_le_ring hA (h d) hd)).toRingHom,
      (φ d).value_algebraMap, fun hc b => by rw [e hc]; rfl⟩
  choose χ hι e using hχ
  have hB := chart_le_ring hA (h 0) h0
  refine EventuallyEq.trans_isBigO (hψ.mono fun c hc => e c hc f) <|
    VanishesTo.isBigO ?_ (fun b => (hφ b (hB b.2)).congr (hψ.mono fun c hc => e c hc b)) hι
  refine .of_forall (fun b hb => ?_) fun z : {z // z ∉ U ∧ z.InChart A.t s} => hf z z.2.1 z.2.2
  exact (e 0 h0 b).symm.trans (value_eq_zero hA (h 0) h0 hU (hB b.2) fun z hz hzU => hb ⟨z, hzU, hz⟩)

end above
end Ramification

open Ramification in
theorem IsInterior.exists_boundaryEquations {A : Transfer.PeriodMap p F} {U : Set (Transfer.Point F)}
    (hU : IsInterior A U) {P : PeriodMap (ComplexPoint ι A.X A.t) A.genus} (hP : IsAnalytification A P) :
    ∃ (I : Type) (O : I → Set (ComplexPoint ι A.X A.t)) (f : I → ComplexPoint ι A.X A.t → ℂ),
      P.BoundaryEquations (complexPoints ι A.X A.t U) O f ∧ ∀ N : ℕ, ∃ S : Finset F,
        ∀ (A' : Transfer.PeriodMap p F) (P' : PeriodMap (ComplexPoint ι A'.X A'.t) A'.genus)
          (π : ComplexPoint ι A'.X A'.t → ComplexPoint ι A.X A.t), IsAbove A' A → (S : Set F) ⊆ A'.X →
          IsAnalytification A' P' → (∀ x, ComplexPoint.LiesOver x (π x)) → ∀ φ i, P'.IsArc φ →
            π (φ 0) ∉ complexPoints ι A.X A.t U → π (φ 0) ∈ O i →
              (f i ∘ π ∘ φ) =O[𝓝 0] fun s : ℂ => s ^ N := by
  classical
  have ht := A.isLinearSystem
  have := ht.finite.fintype
  have hfg : ∀ s : A.t, (boundaryIdeal A.X A.t s U).FG := fun s =>
    have := A.smooth s s.2
    (Algebra.FiniteType.isNoetherianRing Qbar _).noetherian _
  choose T hT using hfg
  have hmem : ∀ (s : A.t) (x : ComplexPoint ι A.X A.t), x.InChart s →
      (x ∈ complexPoints ι A.X A.t U ↔ ∃ f ∈ T s, x f ≠ 0) := fun s x hx => by
    rw [mem_complexPoints_iff ht hU.isOpen hx, ← hT, ← not_iff_not]
    push Not
    exact Ideal.span_le (I := RingHom.ker (x.eval.comp (Subalgebra.inclusion hx.2).toRingHom))
  have hopen := ComplexPoint.isOpen_inChart (ι := ι) ht
  refine ⟨Σ s, T s, fun i => {x | x.InChart i.1}, fun i x => x i.2.1, ⟨inferInstance, fun i => hopen _,
    fun i x hx => hP.holomorphicAt x _ (hx.2 i.2.1.2), fun x => ?_⟩, fun N => ?_⟩
  · obtain ⟨s, hs⟩ := x.exists_inChart
    filter_upwards [eventually_all.2 fun s : A.t => eventually_imp_distrib_left.2
      ((hopen s).eventually_mem (x := x))] with y hy
    refine ⟨fun h => ?_, fun ⟨i, hi, h⟩ => (hmem _ y (hy _ hi)).2 ⟨_, i.2.2, h⟩⟩
    obtain ⟨f, hf, h⟩ := (hmem ⟨s, hs.1⟩ y (hy _ hs)).1 h
    exact ⟨⟨⟨s, hs.1⟩, f, hf⟩, hs, h⟩
  choose S hS using fun i : Σ s, T s =>
    exists_finset_vanishesTo hU i.1.2 ((hT i.1).le (Ideal.subset_span i.2.2)) N
  refine ⟨Finset.univ.biUnion S, fun A' P' π hA hSA hP' hπ φ i hφ h0 hi => ?_⟩
  have hψ := ((ComplexPoint.continuous_of_liesOver A.isLinearSystem hπ).continuousAt.comp hφ.1).eventually
    ((hopen i.1).eventually_mem hi)
  refine EventuallyEq.trans_isBigO (hψ.mono fun c hc => (hπ (φ c) _ (hc.2 i.2.1.2)).2.symm) ?_
  exact isBigO_of_vanishesTo hA (fun c => hπ (φ c)) hψ (fun b hb => hφ.2 _ (hP'.holomorphicAt _ b hb)) h0
    (hS i A'.X hA.le (fun f hf => hSA (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hf⟩))
      (smooth_chart A' (ht.mono hA.le) i.1.2 hA.stalk_eq))

end MainClauses.AnabelianReciprocity.Forms.Hecke
