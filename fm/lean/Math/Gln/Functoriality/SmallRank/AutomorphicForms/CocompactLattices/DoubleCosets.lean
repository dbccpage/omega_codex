import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.DoubleCosetCounting
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
section
open scoped Topology ENNReal Classical Pointwise
open MeasureTheory Filter UnitaryTraceComparison.FiniteTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
variable {G Γ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] [Group Γ]
structure Lat (j : Γ →* G) : Prop where
  inj : Function.Injective j
  disc : ∀ Q : Set G, IsCompact Q → {γ | j γ ∈ Q}.Finite
  cpt : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ q ∈ Q, g = j γ * q
variable {j : Γ →* G}
def dcS (j : Γ →* G) (U : Subgroup G) : Setoid G where
  r a b := ∃ γ, ∃ u ∈ U, b = j γ * a * u
  iseqv := ⟨fun a => ⟨1, 1, one_mem _, by simp⟩, fun ⟨γ, u, hu, e⟩ => ⟨γ⁻¹, u⁻¹, inv_mem hu, by simp [e, mul_assoc]⟩,
    fun ⟨γ, u, hu, e⟩ ⟨γ', u', hu', e'⟩ => ⟨γ' * γ, u * u', mul_mem hu hu', by simp [e, e', mul_assoc]⟩⟩
theorem Lat.finite_doubleCoset_quotient (h : Lat j) {U : Subgroup G} (hU : IsOpen (U : Set G)) : Finite (Quotient (dcS j U)) := by
  obtain ⟨Q, cQ, hQ⟩ := h.cpt
  obtain ⟨Y, hY⟩ := cQ.elim_finite_subcover (fun a => {x | a⁻¹ * x ∈ U}) (fun a => hU.preimage (continuous_const_mul _))
    (fun x _ => Set.mem_iUnion.2 ⟨x, by simp⟩)
  refine Finite.of_surjective (fun a : Y => Quotient.mk (dcS j U) a.1) fun c => ?_
  obtain ⟨g, rfl⟩ := Quotient.exists_rep c
  obtain ⟨γ, q, hq, e⟩ := hQ g
  obtain ⟨a, ha, hu⟩ := Set.mem_iUnion₂.1 (hY hq)
  exact ⟨⟨a, ha⟩, Quotient.sound ⟨γ, _, hu, by rw [e]; group⟩⟩
theorem Lat.stab (h : Lat j) {U : Subgroup G} (cU : IsCompact (U : Set G)) (a : G) :
    Finite {γ : Γ // a⁻¹ * j γ * a ∈ U} :=
  ((h.disc _ (cU.image (f := fun u => a * u * a⁻¹) (by fun_prop))).subset fun γ hγ =>
    ⟨_, hγ, by group⟩).to_subtype
theorem Lat.exCl (h : Lat j) {U : Subgroup G} (hU : IsOpen (U : Set G)) (cU : IsCompact (U : Set G)) :
    ∃ X, Cl j U X := by
  have := h.finite_doubleCoset_quotient hU
  have := Fintype.ofFinite (Quotient (dcS j U))
  refine ⟨Finset.univ.image fun c : Quotient (dcS j U) => c.out, ⟨fun g => ⟨(Quotient.mk _ g).out,
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Quotient.mk_out (s := dcS j U) g⟩, ?_⟩, h.stab cU, UnitaryTraceComparison.Spec.doubleCoset_finite_of_isOpen_of_isCompact hU cU⟩⟩
  rintro a ⟨ha, hr⟩
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha
  have : Quotient.mk (dcS j U) c.out = Quotient.mk (dcS j U) g := Quotient.sound hr
  rw [← this, Quotient.out_eq]
structure Wt (j : Γ →* G) (w : G → ℝ) : Prop where
  nn : ∀ x, 0 ≤ w x
  c : Continuous w
  s : HasCompactSupport w
  one : ∀ x, ∑ᶠ γ, w (j γ * x) = 1
def wU (j : Γ →* G) (U : Subgroup G) (X : Finset G) (x : G) : ℝ :=
  ∑ a ∈ X, if a⁻¹ * x ∈ U then (nn j U a : ℝ)⁻¹ else 0
theorem wU_mul_right_of_mem {U : Subgroup G} {X} {u} (hu : u ∈ U) (x) : wU j U X (x * u) = wU j U X x := by
  simp only [wU, ← mul_assoc, Subgroup.mul_mem_cancel_right _ hu]
theorem wU_nonneg {U : Subgroup G} {X} (x) : 0 ≤ wU j U X x :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
theorem cosetWeight_eq_ite {U : Subgroup G} {X} (h : Cl j U X) {b γ₀ u x} (hb : b ∈ X) (hu : u ∈ U) (e : x = j γ₀ * b * u) (γ : Γ) :
    wU j U X (j γ * x) = if b⁻¹ * j (γ * γ₀) * b ∈ U then (nn j U b : ℝ)⁻¹ else 0 := by
  have e1 : b⁻¹ * (j γ * x) = b⁻¹ * j (γ * γ₀) * b * u := by rw [e, map_mul]; group
  rw [wU, Finset.sum_eq_single_of_mem b hb fun a ha ne => if_neg fun m => ne ?_]
  · rw [e1, Subgroup.mul_mem_cancel_right _ hu]
  obtain ⟨c, -, un⟩ := h.cl x
  rw [un a ⟨ha, γ⁻¹, _, m, by rw [map_inv]; group⟩, un b ⟨hb, γ₀, u, hu, e⟩]
theorem wtU {U : Subgroup G} {X} (h : Cl j U X) (hU : IsOpen (U : Set G)) (cU : IsCompact (U : Set G)) : Wt j (wU j U X) where
  nn := wU_nonneg
  c := (Ct.lc_of hU fun _ hu x => wU_mul_right_of_mem hu x).continuous
  s := HasCompactSupport.of_support_subset_isCompact (K := ⋃ a ∈ X, (fun u => a * u) '' (U : Set G))
    (X.finite_toSet.isCompact_biUnion fun a _ => cU.image (by fun_prop)) fun x hx => by
      obtain ⟨a, ha, e⟩ : ∃ a ∈ X, (if a⁻¹ * x ∈ U then (nn j U a : ℝ)⁻¹ else 0) ≠ 0 := by
        by_contra n
        push Not at n
        exact hx (Finset.sum_eq_zero n)
      have m : a⁻¹ * x ∈ U := by by_contra m; exact e (if_neg m)
      exact Set.mem_biUnion ha ⟨_, m, by simp⟩
  one x := by
    obtain ⟨b, ⟨hb, γ₀, u, hu, e⟩, -⟩ := h.cl x
    simp only [cosetWeight_eq_ite h hb hu e]
    have := h.stab b
    have hn := h.nn_pos b
    rw [show (∑ᶠ γ, if b⁻¹ * j (γ * γ₀) * b ∈ U then (nn j U b : ℝ)⁻¹ else 0) = _ from
      finsum_comp_equiv (Equiv.mulRight γ₀) (f := fun γ => if b⁻¹ * j γ * b ∈ U then (nn j U b : ℝ)⁻¹ else 0)]
    have fs : {γ | b⁻¹ * j γ * b ∈ U}.Finite := Set.finite_coe_iff.1 this
    rw [finsum_eq_sum_of_support_subset (s := fs.toFinset) _ fun γ hγ => by
      by_contra n
      exact hγ (if_neg (by simpa using n))]
    rw [Finset.sum_congr rfl fun γ hγ => if_pos (by simpa using hγ), Finset.sum_const, nsmul_eq_mul]
    have : fs.toFinset.card = nn j U b := by
      rw [nn, ← Set.ncard_eq_toFinset_card _ fs, ← Nat.card_coe_set_eq]; rfl
    rw [this]
    exact mul_inv_cancel₀ (by positivity)
variable {w w' : G → ℝ}
theorem Wt.rt (hw : Wt j w) (y : G) : Wt j fun x => w (x * y) where
  nn _ := hw.nn _
  c := hw.c.comp (by fun_prop)
  s := hw.s.comp_homeomorph (Homeomorph.mulRight y)
  one x := by simpa [mul_assoc] using hw.one (x * y)
theorem Wt.cs (hw : Wt j w) : HasCompactSupport fun x => (w x : ℂ) := hw.s.comp_left Complex.ofReal_zero
theorem Wt.cc (hw : Wt j w) : Continuous fun x => (w x : ℂ) := Complex.continuous_ofReal.comp hw.c
theorem Wt.swap (L : Lat j) (hw : Wt j w) (hw' : Wt j w') {h : G → ℂ} (hc : Continuous h)
    (hl : ∀ γ x, h (j γ * x) = h x) (μ : Measure G) [μ.IsHaarMeasure] :
    ∫ x, (w x : ℂ) * h x ∂μ = ∫ x, (w' x : ℂ) * h x ∂μ := by
  have hK := hw.s
  have hK' := hw'.s
  set K := tsupport w
  set K' := tsupport w'
  have fS := L.disc (K * K'⁻¹) (hK.mul hK'.inv)
  let S := fS.toFinset
  have mS : ∀ γ x, w (j γ * x) ≠ 0 → w' x ≠ 0 → γ ∈ S := fun γ x a b => by
    rw [Set.Finite.mem_toFinset]
    exact ⟨_, subset_tsupport _ a, _, Set.inv_mem_inv.2 (subset_tsupport _ b), by simp⟩
  have k1 : ∀ x, w' x ≠ 0 → ∑ γ ∈ S, w (j γ * x) = 1 := fun x hx => by
    rw [← hw.one x]
    exact (finsum_eq_sum_of_support_subset _ fun γ hγ => mS γ x hγ hx).symm
  have k2 : ∀ y, w y ≠ 0 → ∑ γ ∈ S, w' (j γ⁻¹ * y) = 1 := fun y hy => by
    rw [← hw'.one y, ← finsum_comp_equiv (Equiv.inv Γ) (f := fun γ => w' (j γ * y))]
    refine (finsum_eq_sum_of_support_subset _ fun γ hγ => mS γ (j γ⁻¹ * y) (by simpa using hy) hγ).symm
  have i1 : ∀ γ, Integrable (fun x => (w' x : ℂ) * (w (j γ * x) : ℂ) * h x) μ := fun γ =>
    ((hw'.cc.mul (hw.cc.comp (by fun_prop))).mul hc).integrable_of_hasCompactSupport
      (hw'.cs.mul_right.mul_right)
  have i2 : ∀ γ, Integrable (fun y => (w' (j γ⁻¹ * y) : ℂ) * (w y : ℂ) * h y) μ := fun γ =>
    ((((hw'.cc.comp (by fun_prop))).mul hw.cc).mul hc).integrable_of_hasCompactSupport
      (hw.cs.mul_left.mul_right)
  have e1 : ∫ x, (w' x : ℂ) * h x ∂μ = ∑ γ ∈ S, ∫ x, (w' x : ℂ) * (w (j γ * x) : ℂ) * h x ∂μ := by
    rw [← integral_finsetSum _ fun γ _ => i1 γ]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases e : w' x = 0
    · simp [e]
    · simp only [← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, k1 x e]; simp
  have e2 : ∫ x, (w x : ℂ) * h x ∂μ = ∑ γ ∈ S, ∫ y, (w' (j γ⁻¹ * y) : ℂ) * (w y : ℂ) * h y ∂μ := by
    rw [← integral_finsetSum _ fun γ _ => i2 γ]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases e : w x = 0
    · simp [e]
    · simp only [← Finset.sum_mul, ← Complex.ofReal_sum, k2 x e]; simp
  rw [e1, e2]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← integral_mul_left_eq_self (fun y => (w' (j γ⁻¹ * y) : ℂ) * (w y : ℂ) * h y) (j γ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [hl]
theorem Lat.exW (L : Lat j) (hG : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) : ∃ w, Wt j w := by
  obtain ⟨U, hU, cU, -⟩ := hG _ univ_mem
  obtain ⟨X, h⟩ := L.exCl hU cU
  exact ⟨_, wtU h hU cU⟩
theorem Wt.pos (hw : Wt j w) (L : Lat j) (μ : Measure G) [μ.IsHaarMeasure] : 0 < ∫ x, w x ∂μ := by
  have : ∃ x, w x ≠ 0 := by
    by_contra n
    push Not at n
    have := hw.one 1
    simp [n] at this
  obtain ⟨x, hx⟩ := this
  exact hw.c.integral_pos_of_hasCompactSupport_nonneg_nonzero hw.s hw.nn hx
theorem Lat.unimod (L : Lat j) (hG : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (μ : Measure G) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  obtain ⟨w, hw⟩ := L.exW hG
  refine ⟨fun y => ?_⟩
  have e := Measure.map_right_mul_eq_modularCharacterFun_smul μ y
  have s := Wt.swap L hw (hw.rt y) (h := fun _ => 1) continuous_const (fun _ _ => rfl) μ
  simp only [mul_one] at s
  have p := hw.pos L μ
  have c1 : ∫ x, w (x * y) ∂μ = ∫ x, w x ∂(μ.map (· * y)) :=
    (integral_map (by fun_prop) hw.c.aestronglyMeasurable).symm
  have c2 : ∫ x, w (x * y) ∂μ = ∫ x, w x ∂μ := by
    have := congrArg Complex.re s
    rw [show (fun x => ((w (x * y) : ℝ) : ℂ)) = fun x => RCLike.ofReal (w (x * y)) from rfl,
      show (fun x => ((w x : ℝ) : ℂ)) = fun x => RCLike.ofReal (w x) from rfl, integral_ofReal, integral_ofReal] at this
    simpa using this.symm
  rw [e] at c1
  rw [e]
  rw [integral_smul_nnreal_measure, c2] at c1
  have : Measure.modularCharacterFun y = 1 := by
    have : (Measure.modularCharacterFun y : ℝ) = 1 := by
      have := c1
      rw [NNReal.smul_def, smul_eq_mul] at this
      nlinarith
    exact_mod_cast this
  rw [this, one_smul]
end UnitaryBaseChange.CocompactLatticeForms
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeVanishing
open UnitaryBaseChange.Ct SimpleTraceFormula.BruhatQuotientIntegral
variable {X C : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X] [LG X] [Group C] [TopologicalSpace C]
  [MeasurableSpace C] [LG C]
theorem exists_lintegral_translate_const {T : Type} [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] {ν : Measure T} [IsTwoSidedHaarMeasure ν]
    {Λ : Subgroup X} {jT : T →* X} (inj : Function.Injective jT) (cT : Continuous jT) (hr : ∀ l ∈ Λ, ∃ t, jT t = l)
    (dΛ : MeetsCompactsFinitely Λ) {a : X → ℝ≥0∞} (ma : Measurable a) (ha : ∀ x, ∑' t : Λ, a (t * x) = 1) :
    ∃ c, ∀ x, ∫⁻ t, a (jT t * x) ∂ν = c := by
  let L : Subgroup T := Λ.comap jT
  have dL : MeetsCompactsFinitely L := fun Q hQ => ((dΛ _ (hQ.image cT)).preimage inj.injOn).subset fun t ht => ⟨⟨t, ht.1, rfl⟩, ht.2⟩
  obtain ⟨e, me, he⟩ := dL.ex
  have := dL.disc
  have : Countable L := (TopologicalSpace.separableSpace_iff_countable).1 inferInstance
  let s : L ≃ Λ := Equiv.ofBijective (fun l => ⟨jT l.1⁻¹, by simpa [L] using inv_mem (show jT l.1 ∈ Λ from l.2)⟩)
    ⟨fun l l' h => Subtype.ext (by simpa using inj (congrArg Subtype.val h)), fun l => by
      obtain ⟨t, ht⟩ := hr l l.2
      exact ⟨⟨t⁻¹, by simp [L, ht]⟩, Subtype.ext (by simp [ht])⟩⟩
  have ms : ∀ x, Measurable fun t => a (jT t * x) := fun x => ma.comp (Continuous.measurable (by fun_prop))
  refine ⟨∫⁻ t, e t ∂ν, fun x => ?_⟩
  calc ∫⁻ t, a (jT t * x) ∂ν = ∫⁻ t, ∑' l : L, a (jT t * x) * e (l * t) ∂ν :=
        lintegral_congr fun t => by rw [ENNReal.tsum_mul_left, he, mul_one]
    _ = ∑' l : L, ∫⁻ t, a (jT t * x) * e (l * t) ∂ν :=
        lintegral_tsum fun l => ((ms x).mul (me.comp (measurable_const_mul _))).aemeasurable
    _ = ∑' l : L, ∫⁻ t, a (jT (l.1⁻¹ * t) * x) * e t ∂ν := tsum_congr fun l => by
        rw [← lintegral_mul_left_eq_self (fun t => a (jT (l.1⁻¹ * t) * x) * e t) l.1]
        simp
    _ = ∫⁻ t, ∑' l : L, a (jT (l.1⁻¹ * t) * x) * e t ∂ν := (lintegral_tsum fun l =>
        ((ms x).comp (measurable_const_mul _) |>.mul me).aemeasurable).symm
    _ = ∫⁻ t, e t ∂ν := lintegral_congr fun t => by
        rw [ENNReal.tsum_mul_right]
        have := s.tsum_eq (fun l : Λ => a (l * (jT t * x)))
        rw [ha] at this
        rw [show (∑' l : L, a (jT (l.1⁻¹ * t) * x)) = 1 from .trans (tsum_congr fun l => by
          simp [s, mul_assoc]) this, one_mul]
section
variable {T₁ T₀ : Type} [Group T₁] [TopologicalSpace T₁] [MeasurableSpace T₁] [LG T₁]
  [Group T₀] [TopologicalSpace T₀] [MeasurableSpace T₀] [LG T₀]
  (i : C →* X) (p : X →* C) (j₁ : T₁ →* C) (j₀ : T₀ →* X) (hc : ∀ t s, Commute (j₀ t) (i s))
def jT : T₁ × T₀ →* X := MonoidHom.mk' (fun t => i (j₁ t.1) * j₀ t.2) fun a b => by
  simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
  rw [mul_assoc, mul_assoc, ← mul_assoc (j₀ a.2), (hc a.2 (j₁ b.1)).eq, mul_assoc]
theorem jT_apply₂ (t) : jT i j₁ j₀ hc t = i (j₁ t.1) * j₀ t.2 := rfl
variable {i p j₁ j₀} (ci : Continuous i) (cp : Continuous p) (pi : ∀ s, p (i s) = s) (h0 : ∀ t, p (j₀ t) = 1)
include ci cp pi
theorem i_cl : Topology.IsClosedEmbedding i :=
  ⟨Function.LeftInverse.isEmbedding (f := p) pi cp ci, Function.LeftInverse.isClosed_range (f := p) pi cp ci⟩
include h0
theorem isClosedEmbedding_jT₂ (e₁ : Topology.IsClosedEmbedding j₁) (e₀ : Topology.IsClosedEmbedding j₀) :
    Topology.IsClosedEmbedding (jT i j₁ j₀ hc) := by
  let Φ : X → C × X := fun x => (p x, (i (p x))⁻¹ * x)
  have cΦ : Continuous Φ := by fun_prop
  have eΦ : Topology.IsClosedEmbedding Φ :=
    ⟨Function.LeftInverse.isEmbedding (f := fun q : C × X => i q.1 * q.2) (fun x => by simp [Φ]) (by fun_prop) cΦ,
     Function.LeftInverse.isClosed_range (f := fun q : C × X => i q.1 * q.2) (fun x => by simp [Φ]) (by fun_prop) cΦ⟩
  refine (eΦ.of_comp_iff).1 ?_
  convert e₁.prodMap e₀ using 1
  funext t
  simp [Φ, jT_apply₂, pi, h0]
  rfl
end
end UnitaryBaseChange.CocompactLatticeVanishing
end
end
section
open scoped Topology ENNReal
open MeasureTheory Filter SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeVanishing
open UnitaryBaseChange.Ct SimpleTraceFormula.BruhatQuotientIntegral
variable {X C : Type} [Group X] [TopologicalSpace X] [MeasurableSpace X] [LG X] [Group C] [TopologicalSpace C]
  [MeasurableSpace C] [LG C] {μ : Measure X} [IsTwoSidedHaarMeasure μ] {μC : Measure C} [IsTwoSidedHaarMeasure μC]
section
variable {T₁ T₀ : Type} [Group T₁] [TopologicalSpace T₁] [MeasurableSpace T₁] [LG T₁]
  [Group T₀] [TopologicalSpace T₀] [MeasurableSpace T₀] [LG T₀] {ν₁ : Measure T₁} [IsTwoSidedHaarMeasure ν₁] {ν₀ : Measure T₀} [IsTwoSidedHaarMeasure ν₀]
  {i : C →* X} {p : X →* C} {j₁ : T₁ →* C} {j₀ : T₀ →* X} (hc : ∀ t s, Commute (j₀ t) (i s))
  (ci : Continuous i) (cp : Continuous p) (pi : ∀ s, p (i s) = s) (h0 : ∀ t, p (j₀ t) = 1)
  (e₁ : Topology.IsClosedEmbedding j₁) (e₀ : Topology.IsClosedEmbedding j₀)
include ci cp pi h0 e₁ e₀
theorem tower {F : X → ℂ} (mF : Measurable F) (iF : Inv (jT i j₁ j₀ hc) F)
    (hI : Integrable F (qm (jT i j₁ j₀ hc) (ν₁.prod ν₀) μ))
    (van : ∀ y, ∫ s, F (i s * y) ∂qm j₁ ν₁ μC = 0) : ∫ x, F x ∂qm (jT i j₁ j₀ hc) (ν₁.prod ν₀) μ = 0 := by
  obtain ⟨α, hα, fα⟩ := exists_bru_ne_top (ν := ν₁) e₁
  obtain ⟨a₀, ha₀, fa₀⟩ := exists_bru_ne_top (ν := ν₀) e₀
  have hi := i_cl ci cp pi
  let B : X → ℝ≥0∞ := fun x => α (p x) * a₀ ((i (p x))⁻¹ * x)
  have mB : Measurable B := (hα.1.comp cp.measurable).mul (ha₀.1.comp (Continuous.measurable (by fun_prop)))
  have fB : ∀ x, B x ≠ ⊤ := fun x => ENNReal.mul_ne_top (fα _) (fa₀ _)
  have cT := (isClosedEmbedding_jT₂ hc ci cp pi h0 e₁ e₀).continuous
  have bB : IsBruhatFunction (jT i j₁ j₀ hc) (ν₁.prod ν₀) B := ⟨mB, fun x => by
    have e : ∀ t : T₁ × T₀, B (jT i j₁ j₀ hc t * x) = α (j₁ t.1 * p x) * a₀ (j₀ t.2 * ((i (p x))⁻¹ * x)) := fun t => by
      simp only [B, jT_apply₂, map_mul, pi, h0, mul_one]
      congr 2
      rw [show j₀ t.2 * ((i (p x))⁻¹ * x) = (i (p x))⁻¹ * j₀ t.2 * x by
        rw [← mul_assoc, ← map_inv, (hc _ _).eq]]
      group
    simp only [e]
    rw [lintegral_prod_mul (f := fun t => α (j₁ t * p x)) (g := fun t => a₀ (j₀ t * ((i (p x))⁻¹ * x)))
      (hα.1.comp (Continuous.measurable (by have := e₁.continuous; fun_prop))).aemeasurable
      (ha₀.1.comp (Continuous.measurable (by have := e₀.continuous; fun_prop))).aemeasurable, hα.2, ha₀.2, one_mul]⟩
  have q := integral_quotientMeasure_eq_withDensity (μ := μ) cT bB mF iF
  have hG : Integrable (fun x => (B x).toReal • F x) μ :=
    (integrable_withDensity_iff_integrable_smul' mB (.of_forall fun x => (fB x).lt_top)).1 (q.1.1 hI)
  rw [q.2, integral_withDensity_eq_integral_toReal_smul mB (.of_forall fun x => (fB x).lt_top)]
  have mG : Measurable fun x => (B x).toReal • F x := mB.ennreal_toReal.smul mF
  have cl := (qm' C X μC μ i hi).2.2.2.2.1 _ mG hG
  rw [← cl.2]
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
  set y := (i (p x))⁻¹ * x with hy
  have e1 : ∀ s, (B (i s * x)).toReal • F (i s * x) =
      (a₀ y).toReal • ((α (s * p x)).toReal • F (i (s * p x) * y)) := fun s => by
    have e2 : i (s * p x) * y = i s * x := by rw [hy, map_mul]; group
    have e3 : (i (p (i s * x)))⁻¹ * (i s * x) = y := by rw [map_mul, pi, map_mul, hy]; group
    simp only [B, e2]
    rw [e3, map_mul, pi, ENNReal.toReal_mul, smul_smul, mul_comm]
  show ∫ s, (B (i s * x)).toReal • F (i s * x) ∂μC = 0
  simp only [e1]
  rw [integral_smul, integral_mul_right_eq_self (fun s => (α s).toReal • F (i s * y)) (p x)]
  have mFy : Measurable fun s => F (i s * y) := mF.comp (Continuous.measurable (by fun_prop))
  have iFy : Inv j₁ fun s => F (i s * y) := fun t s => by
    have := iF (t, 1) (i s * y)
    simpa [jT_apply₂, mul_assoc] using this
  have q1 := integral_quotientMeasure_eq_withDensity (μ := μC) e₁.continuous hα mFy iFy
  have := van y
  rw [q1.2, integral_withDensity_eq_integral_toReal_smul hα.1 (.of_forall fun x => (fα x).lt_top)] at this
  rw [this, smul_zero]
theorem quotientIntegral_eq_zero_of_vanishing (ν₀ : Measure T₀) [IsTwoSidedHaarMeasure ν₀] {Λ : Subgroup X} (dΛ : MeetsCompactsFinitely Λ) (hr : ∀ l ∈ Λ, ∃ t, jT i j₁ j₀ hc t = l) {F : X → ℂ} (mF : Measurable F)
    (iF : Inv (jT i j₁ j₀ hc) F) (hb : ∃ c, ∀ x, ‖F x‖ ≤ c) (hs : CptMod Λ.subtype {x | F x ≠ 0})
    (van : ∀ y, ∫ s, F (i s * y) ∂qm j₁ ν₁ μC = 0) : UnitaryBaseChange.discreteQuotientIntegral Λ μ F = 0 := by
  obtain ⟨a, ma, ha⟩ := dΛ.ex
  have eT := isClosedEmbedding_jT₂ hc ci cp pi h0 e₁ e₀
  have iL : ∀ t ∈ Λ, ∀ x, F (t * x) = F x := fun t ht x => by
    obtain ⟨u, rfl⟩ := hr t ht
    exact iF u x
  obtain ⟨c, hcst⟩ := exists_lintegral_translate_const (ν := ν₁.prod ν₀) eT.injective eT.continuous hr dΛ ma ha
  rw [dΛ.eq ma ha mF iL]
  have a1 : ∀ x, a x < ⊤ := fun x => by
    have := ENNReal.le_tsum (f := fun t : Λ => a (t * x)) 1
    rw [ha] at this
    exact (by simpa using this : a x ≤ 1).trans_lt ENNReal.one_lt_top
  have := dΛ.disc
  have := LG.sub Λ Subgroup.isClosed_of_discrete
  have := uh_count_of_discreteTopology Λ
  have bΛ := bru_count_iff_tsum_eq_one.2 ⟨ma, ha⟩
  have hInt := int_bdd (μ := μ) continuous_subtype_val bΛ mF (fun t x => iL _ t.2 x) hb hs
  have hf := (integrable_withDensity_iff_integrable_smul' ma (.of_forall a1)).1
    ((integral_quotientMeasure_eq_withDensity (μ := μ) continuous_subtype_val bΛ mF (fun t x => iL _ t.2 x)).1.1 hInt)
  have mf : Measurable fun x => (a x).toReal • F x := ma.ennreal_toReal.smul mF
  have cl := (qm' (T₁ × T₀) X (ν₁.prod ν₀) μ _ eT).2.2.2.2.1 _ mf hf
  have inner : ∀ x, ∫ t, (a (jT i j₁ j₀ hc t * x)).toReal • F (jT i j₁ j₀ hc t * x) ∂(ν₁.prod ν₀) = c.toReal • F x := fun x => by
    simp only [iF _ x]
    rw [integral_smul_const, integral_toReal (f := fun t => a (jT i j₁ j₀ hc t * x)) (ma.comp (Continuous.measurable (by have := eT.continuous; fun_prop))).aemeasurable
      (.of_forall fun t => a1 _), hcst]
  simp only [inner] at cl
  rw [← cl.2, integral_smul]
  by_cases c0 : c.toReal = 0
  · simp [c0]
  · rw [tower hc ci cp pi h0 e₁ e₀ mF iF ((integrable_smul_iff c0 _).1 cl.1) van, smul_zero]
end
theorem van {Cg : Subgroup C} [LG Cg] (cC : IsClosed (Cg : Set C)) (commC : ∀ a ∈ Cg, ∀ b ∈ Cg, a * b = b * a)
    (ν₁ : Measure Cg) [IsTwoSidedHaarMeasure ν₁] {i : C →* X} {p : X →* C} (ci : Continuous i) (cp : Continuous p) (pi : ∀ s, p (i s) = s)
    {Λ T : Subgroup X} (dΛ : MeetsCompactsFinitely Λ) (commΛ : ∀ a ∈ Λ, ∀ b ∈ Λ, a * b = b * a) (cT : IsClosed (T : Set X)) (ΛT : Λ ≤ T)
    (iT : ∀ s ∈ Cg, i s ∈ T) (pΛ : ∀ l ∈ Λ, p l ∈ Cg) (hcom : ∀ l ∈ Λ, ∀ s, Commute ((i (p l))⁻¹ * l) (i s))
    {F : X → ℂ} (mF : Measurable F) (iF : ∀ t ∈ T, ∀ x, F (t * x) = F x) (hb : ∃ c, ∀ x, ‖F x‖ ≤ c)
    (hs : CptMod Λ.subtype {x | F x ≠ 0}) (vn : ∀ y, ∫ s, F (i s * y) ∂qm Cg.subtype ν₁ μC = 0) : UnitaryBaseChange.discreteQuotientIntegral Λ μ F = 0 := by
  let S : Set X := {x | ∃ l ∈ Λ, x = (i (p l))⁻¹ * l}
  have Sc : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    rintro _ ⟨l, hl, rfl⟩ _ ⟨l', hl', rfl⟩
    have e1 := (hcom l hl (p l')⁻¹).eq
    have e2 := (hcom l' hl' (p l)⁻¹).eq
    have e3 := commC _ (pΛ l hl) _ (pΛ l' hl')
    have e4 := commΛ l hl l' hl'
    have e5 : (i (p l'))⁻¹ * (i (p l))⁻¹ = (i (p l))⁻¹ * (i (p l'))⁻¹ := by
      rw [← mul_inv_rev, ← mul_inv_rev, ← map_mul i, ← map_mul i, e3]
    simp only [map_inv] at e1 e2
    calc (i (p l))⁻¹ * l * ((i (p l'))⁻¹ * l') = ((i (p l))⁻¹ * l * (i (p l'))⁻¹) * l' := by group
      _ = (i (p l'))⁻¹ * (i (p l))⁻¹ * (l * l') := by rw [e1]; group
      _ = (i (p l))⁻¹ * (i (p l'))⁻¹ * (l' * l) := by rw [e5, e4]
      _ = ((i (p l'))⁻¹ * l' * (i (p l))⁻¹) * l := by rw [e2]; group
      _ = _ := by group
  let T₀ : Subgroup X := Subgroup.centralizer (Subgroup.centralizer S : Set X) ⊓ T ⊓ p.ker
  have c0 : IsClosed (T₀ : Set X) :=
    ((Set.isClosed_centralizer _).inter cT).inter (isClosed_singleton.preimage cp)
  have SC : S ⊆ (Subgroup.centralizer S : Set X) := fun a ha => Subgroup.mem_centralizer_iff.2 fun b hb => Sc b hb a ha
  have := LG.sub T₀ c0
  have comm0 : ∀ x y : T₀, x * y = y * x := fun x y => Subtype.ext (by
    have h1 : (y : X) ∈ Subgroup.centralizer S := Subgroup.mem_centralizer_iff.2 fun b hb =>
      (Subgroup.mem_centralizer_iff.1 y.2.1.1 b (SC hb)).trans rfl
    exact (Subgroup.mem_centralizer_iff.1 x.2.1.1 _ h1).symm)
  let ν₀ : Measure T₀ := Measure.haar
  have := IsTwoSidedHaarMeasure.of_comm' ν₀ comm0
  have hc : ∀ (t : T₀) s, Commute (T₀.subtype t) (i s) := fun t s => by
    have h1 : i s ∈ Subgroup.centralizer S := Subgroup.mem_centralizer_iff.2 fun b hb => by
      obtain ⟨l, hl, rfl⟩ := hb
      exact (hcom l hl s).symm.eq.symm
    exact (Subgroup.mem_centralizer_iff.1 t.2.1.1 _ h1).symm
  refine quotientIntegral_eq_zero_of_vanishing (ν₁ := ν₁) (j₁ := Cg.subtype) (j₀ := T₀.subtype) hc ci cp pi (fun t => t.2.2)
    cC.isClosedEmbedding_subtypeVal c0.isClosedEmbedding_subtypeVal ν₀ dΛ (fun l hl => ?_) mF (fun t x => ?_) hb hs vn
  · refine ⟨(⟨p l, pΛ l hl⟩, ⟨(i (p l))⁻¹ * l, Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨?_, T.mul_mem (T.inv_mem (iT _ (pΛ l hl))) (ΛT hl)⟩, ?_⟩⟩), ?_⟩
    · exact Subgroup.mem_centralizer_iff.2 fun b hb => (Subgroup.mem_centralizer_iff.1 hb _ ⟨l, hl, rfl⟩).symm
    · show p _ = 1
      simp [pi]
    · simp [jT_apply₂]
  · rw [jT_apply₂, mul_assoc]
    exact (iF _ (iT _ t.1.2) _).trans (iF _ t.2.2.1.2 _)
end UnitaryBaseChange.CocompactLatticeVanishing
end
end
