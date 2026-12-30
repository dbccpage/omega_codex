import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Major
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

section
variable {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) (j : Y → G) (χ : Y → ℂ)
def TranslateIntegralLe (L : ℝ≥0∞) (F : G → ℂ) : Prop := L ≠ ⊤ ∧ ∀ g, ∫⁻ y, ‖F (j y * g)‖ₑ ∂ρ ≤ L
def E (F : G → ℂ) (g : G) : ℂ := ∫ y, χ y * F (j y * g) ∂ρ
variable {ρ j χ} {L : ℝ≥0∞} {F F' : G → ℂ}

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem TranslateIntegralLe.restrict (h : TranslateIntegralLe ρ j L F) (s : Set Y) : TranslateIntegralLe (ρ.restrict s) j L F := ⟨h.1, fun g => (setLIntegral_le_lintegral _ _).trans (h.2 g)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem TranslateIntegralLe.mono (h : TranslateIntegralLe ρ j L F) (le : ∀ g, ‖F' g‖ ≤ ‖F g‖) : TranslateIntegralLe ρ j L F' :=
  ⟨h.1, fun g => (lintegral_mono fun _ => enorm_le_iff_norm_le.2 (le _)).trans (h.2 g)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem TranslateIntegralLe.norm_le (h : TranslateIntegralLe ρ j L F) (h1 : ∀ y, ‖χ y‖ ≤ 1) (g : G) : ‖E ρ j χ F g‖ ≤ L.toReal := by
  have l : ‖E ρ j χ F g‖ₑ ≤ L := (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun y => enorm_le_iff_norm_le.2 (by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h1 y))).trans (h.2 g))
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono h.1 l

variable (mj : Measurable j) (mχ : Measurable χ) (h1 : ∀ y, ‖χ y‖ ≤ 1)
include mj

theorem TranslateIntegralLe.int (h : TranslateIntegralLe ρ j L F) (c : Continuous F) (g : G) : Integrable (fun y => F (j y * g)) ρ :=
  ⟨(c.measurable.comp (mj.mul_const g)).aestronglyMeasurable, (h.2 g).trans_lt h.1.lt_top⟩

section
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν] [SFinite ρ] {κ : X → ℂ} {i : X → G} (iκ : Integrable κ ν) (mi : Measurable i)
  (h : TranslateIntegralLe ρ j L F) (c : Continuous F)
include iκ mi c

theorem meas2 (g : G) : AEStronglyMeasurable (fun p : Y × X => κ p.2 * F (j p.1 * g * i p.2)) (ρ.prod ν) :=
  iκ.1.comp_snd.mul (c.measurable.comp (((mj.comp measurable_fst).mul_const g).mul (mi.comp measurable_snd))).aestronglyMeasurable

include h
theorem lint (g : G) : ∫⁻ p : Y × X, ‖κ p.2 * F (j p.1 * g * i p.2)‖ₑ ∂ρ.prod ν ≤ (∫⁻ x, ‖κ x‖ₑ ∂ν) * L := by
  rw [lintegral_prod_symm _ (meas2 mj iκ mi c g).enorm, ← lintegral_mul_const' _ _ h.1]
  refine lintegral_mono fun x => ?_
  simp only [enorm_mul, mul_assoc]
  rw [lintegral_const_mul' _ _ enorm_ne_top]
  exact mul_le_mul_right (h.2 _) _

theorem TranslateIntegralLe.conv : TranslateIntegralLe ρ j ((∫⁻ x, ‖κ x‖ₑ ∂ν) * L) fun g => ∫ x, κ x * F (g * i x) ∂ν := by
  refine ⟨ENNReal.mul_ne_top iκ.2.ne h.1, fun g => le_trans ?_ (lint mj iκ mi h c g)⟩
  rw [lintegral_prod _ (meas2 mj iκ mi c g).enorm]
  exact lintegral_mono fun y => enorm_integral_le_lintegral_enorm _

include mχ h1
theorem E_conv : E ρ j χ (fun g => ∫ x, κ x * F (g * i x) ∂ν) = fun g => ∫ x, κ x * E ρ j χ F (g * i x) ∂ν := by
  funext g
  have I : Integrable (fun p : Y × X => κ p.2 * F (j p.1 * g * i p.2)) (ρ.prod ν) :=
    ⟨meas2 mj iκ mi c g, (lint mj iκ mi h c g).trans_lt (ENNReal.mul_ne_top iκ.2.ne h.1).lt_top⟩
  have I' := I.bdd_mul (c := 1) (mχ.comp measurable_fst).aestronglyMeasurable (.of_forall fun p => h1 p.1)
  simp only [E, ← integral_const_mul]
  rw [integral_integral_swap (f := fun y x => χ y * (κ x * F (j y * g * i x))) I']
  simp only [mul_assoc, mul_left_comm]
end

include mχ h1
theorem TranslateIntegralLe.int' (h : TranslateIntegralLe ρ j L F) (c : Continuous F) (g : G) : Integrable (fun y => χ y * F (j y * g)) ρ :=
  (h.int mj c g).bdd_mul (c := 1) mχ.aestronglyMeasurable (.of_forall h1)

theorem E_cont [LocallyCompactSpace G] (fin : ∀ F : G → ℂ, Continuous F → HasCompactSupport F → ∃ L, TranslateIntegralLe ρ j L F) (c : Continuous F) (s : HasCompactSupport F) :
    Continuous (E ρ j χ F) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  obtain ⟨V, cV, nV⟩ := exists_compact_mem_nhds g₀
  obtain ⟨φ, e1, -, sφ, -⟩ := exists_continuous_one_zero_of_isCompact (IsCompact.mul s cV.inv) isClosed_empty (Set.disjoint_empty _)
  obtain ⟨M, hM⟩ := c.bounded_above_of_compact_support s
  have cφ : Continuous fun g => (φ g : ℂ) := Complex.continuous_ofReal.comp φ.continuous
  obtain ⟨L, hL⟩ := fin (fun g => (φ g : ℂ)) cφ (sφ.comp_left (g := Complex.ofReal) rfl)
  refine continuousAt_of_dominated (bound := fun y => M * ‖(φ (j y * 1) : ℂ)‖) (.of_forall fun g => ?_) ?_ ((hL.int mj cφ 1).norm.const_mul M) (.of_forall fun y => ?_)
  · exact (mχ.mul (c.measurable.comp (mj.mul_const g))).aestronglyMeasurable
  · filter_upwards [nV] with g hg
    refine .of_forall fun y => ?_
    by_cases z : F (j y * g) = 0
    · rw [z, mul_zero, norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hM 1)) (norm_nonneg _)
    · have m : j y * 1 ∈ tsupport F * V⁻¹ := ⟨j y * g, subset_tsupport _ z, g⁻¹, Set.inv_mem_inv.2 hg, by simp⟩
      rw [e1 m, norm_mul]
      simpa using (mul_le_of_le_one_left (norm_nonneg _) (h1 y)).trans (hM _)
  · exact (continuous_const.mul (c.comp (continuous_const.mul continuous_id))).continuousAt
end

structure Ser (G Γ : Type) [Group G] [MeasurableSpace G] [Group Γ] : Type 1 where
  X : Type
  [m : MeasurableSpace X]
  ν : Measure X
  [p : IsProbabilityMeasure ν]
  a : X → G
  χ : X → ℂ
  ι : Γ →* G
  z : ℝ → G
  ma : Measurable a
  mχ : Measurable χ
  mz : Measurable z
  h1 : ∀ x, ‖χ x‖ ≤ 1
  cen : ∀ t g, Commute (z t) g
attribute [instance] Ser.m Ser.p

namespace Ser
variable {Γ : Type} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ] (D : Ser G Γ)
def ρ : Measure (D.X × Γ × ℝ) := D.ν.prod (Measure.count.prod volume)
instance : SFinite D.ρ := by unfold ρ; infer_instance
def j (y : D.X × Γ × ℝ) : G := D.a y.1 * D.ι y.2.1 * D.z y.2.2
def HasFiniteSeriesBound (F : G → ℂ) : Prop := ∃ L, TranslateIntegralLe D.ρ D.j L F
def part (s : Set Γ) : (G → ℂ) → G → ℂ := E (D.ρ.restrict {y | y.2.1 ∈ s}) D.j fun y => D.χ y.1
variable {F F' : G → ℂ} {s s' : Set Γ} {g g' : G} {L : ℝ≥0∞}

theorem mj : Measurable D.j :=
  ((D.ma.comp measurable_fst).mul ((Measurable.of_discrete (f := D.ι)).comp measurable_snd.fst)).mul (D.mz.comp measurable_snd.snd)

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] [Countable Γ] in
theorem ms (s : Set Γ) : MeasurableSet {y : D.X × Γ × ℝ | y.2.1 ∈ s} := measurable_snd.fst (MeasurableSet.of_discrete (s := s))

theorem le_of (c : Continuous F) (L0 : L ≠ ⊤) (h : ∀ᵐ x ∂D.ν, ∀ g, ∑' γ, ∫⁻ t, ‖F (D.a x * D.ι γ * D.z t * g)‖ₑ ≤ L) : TranslateIntegralLe D.ρ D.j L F := by
  refine ⟨L0, fun g => ?_⟩
  have m : Measurable fun y => ‖F (D.j y * g)‖ₑ := (c.measurable.comp (D.mj.mul_const g)).enorm
  rw [ρ, lintegral_prod _ m.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => L) (h.mono fun x hx => ?_)).trans (by simp)
  rw [lintegral_prod _ (m.fun_comp measurable_prodMk_left).aemeasurable, lintegral_count]
  exact hx g

theorem part_univ (c : Continuous F) (h : D.HasFiniteSeriesBound F) (g : G) : D.part Set.univ F g = ∫ x, D.χ x * ∑' γ, ∫ t, F (D.a x * D.ι γ * D.z t * g) ∂volume ∂D.ν := by
  obtain ⟨L, h⟩ := h
  have I' := h.int' D.mj (D.mχ.comp measurable_fst) (fun y => D.h1 y.1) c g
  have I := h.int D.mj c g
  simp only [part, E, Set.mem_univ, Set.ofPred_true, Measure.restrict_univ]
  refine (integral_prod _ I').trans (integral_congr_ae (I.prod_right_ae.mono fun x hx => ?_))
  simp only [Function.comp_apply]
  rw [integral_const_mul, integral_prod _ hx, integral_countable hx.integral_prod_left]
  simp [j]

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] [Countable Γ] in
theorem part_congr (h : ∀ y : D.X × Γ × ℝ, y.2.1 ∈ s → F (D.j y * g) = F' (D.j y * g')) : D.part s F g = D.part s F' g' :=
  setIntegral_congr_fun (D.ms s) fun y hy => by simp only [h y hy]

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] [Countable Γ] in
theorem part_ne (h : D.part s F g ≠ 0) : ∃ y : D.X × Γ × ℝ, y.2.1 ∈ s ∧ F (D.j y * g) ≠ 0 := by
  by_contra! z
  exact h ((D.part_congr (F' := 0) (g' := g) z).trans (by simp [part, E]))

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] in
theorem part_shift (δ : Γ) (h : ∀ γ, γ ∈ s ↔ γ * δ ∈ s') (F : G → ℂ) (g : G) : D.part s F (D.ι δ * g) = D.part s' F g := by
  let e : D.X × Γ × ℝ ≃ᵐ D.X × Γ × ℝ := (MeasurableEquiv.refl _).prodCongr ((MeasurableEquiv.mulRight δ).prodCongr (MeasurableEquiv.refl _))
  have p : MeasurePreserving e D.ρ D.ρ := (MeasurePreserving.id _).prod ((measurePreserving_mul_right Measure.count δ).prod (MeasurePreserving.id _))
  have q := p.setIntegral_preimage_emb e.measurableEmbedding (fun y => D.χ y.1 * F (D.j y * g)) {y | y.2.1 ∈ s'}
  refine Eq.trans ?_ q
  have es : e ⁻¹' {y | y.2.1 ∈ s'} = {y | y.2.1 ∈ s} := Set.ext fun y => (h y.2.1).symm
  rw [es]
  refine setIntegral_congr_fun (D.ms s) fun y _ => ?_
  show D.χ y.1 * F (D.a y.1 * D.ι y.2.1 * D.z y.2.2 * (D.ι δ * g)) = D.χ y.1 * F (D.a y.1 * D.ι (y.2.1 * δ) * D.z y.2.2 * g)
  rw [map_mul, ← mul_assoc _ (D.ι δ), mul_assoc _ (D.z _), (D.cen _ _).eq]
  simp only [mul_assoc]

theorem part_sum {Ξ : Type} [Countable Ξ] (c : Ξ → Γ) (cF : Continuous F) (h : D.HasFiniteSeriesBound F) (dis : ∀ γ ξ ξ', γ * (c ξ)⁻¹ ∈ s → γ * (c ξ')⁻¹ ∈ s → ξ = ξ')
    (cov : ∀ y : D.X × Γ × ℝ, F (D.j y * g) ≠ 0 → ∃ ξ, y.2.1 * (c ξ)⁻¹ ∈ s) : D.part Set.univ F g = ∑' ξ, D.part s F (D.ι (c ξ) * g) := by
  obtain ⟨L, h⟩ := h
  have I := h.int' D.mj (D.mχ.comp measurable_fst) (fun y => D.h1 y.1) cF g
  have H := hasSum_integral_iUnion (s := fun ξ => {y : D.X × Γ × ℝ | y.2.1 ∈ {γ | γ * (c ξ)⁻¹ ∈ s}}) (fun ξ => D.ms _)
    (fun ξ ξ' ne => Set.disjoint_left.2 fun y a b => ne (dis _ _ _ a b)) I.integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    by_contra z
    obtain ⟨ξ, hξ⟩ := cov y (right_ne_zero_of_mul z)
    exact hy (Set.mem_iUnion.2 ⟨ξ, hξ⟩)] at H
  simp only [fun ξ => D.part_shift (s := s) (s' := {γ | γ * (c ξ)⁻¹ ∈ s}) (c ξ) (fun γ => by simp) F g]
  refine Eq.trans ?_ H.tsum_eq.symm
  simp only [part, E, Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, Function.comp_apply]

theorem part_conv {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {κ : X → ℂ} {i : X → G} (iκ : Integrable κ ν) (mi : Measurable i) (c : Continuous F) (h : D.HasFiniteSeriesBound F) :
    D.HasFiniteSeriesBound (fun g => ∫ x, κ x * F (g * i x) ∂ν) ∧ ∀ s, D.part s (fun g => ∫ x, κ x * F (g * i x) ∂ν) = fun g => ∫ x, κ x * D.part s F (g * i x) ∂ν := by
  obtain ⟨L, h⟩ := h
  exact ⟨⟨_, h.conv D.mj iκ mi c⟩, fun s => E_conv D.mj (D.mχ.comp measurable_fst) (fun y => D.h1 y.1) iκ mi (h.restrict _) c⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] [Countable Γ] [DiscreteMeasurableSpace Γ] in
theorem part_le (h : TranslateIntegralLe D.ρ D.j L F) (s : Set Γ) (g : G) : ‖D.part s F g‖ ≤ L.toReal := (h.restrict _).norm_le (fun y => D.h1 y.1) g

theorem part_cont [LocallyCompactSpace G] (fin : ∀ F : G → ℂ, Continuous F → HasCompactSupport F → D.HasFiniteSeriesBound F) (c : Continuous F) (h : HasCompactSupport F) (s : Set Γ) :
    Continuous (D.part s F) :=
  E_cont D.mj (D.mχ.comp measurable_fst) (fun y => D.h1 y.1) (fun F a b => (fin F a b).imp fun _ l => l.restrict _) c h
end Ser

theorem prod_le {P : Type} {a d : P → ℝ} (ha : a.HasFiniteMulSupport) (hd : d.HasFiniteMulSupport) (T : Finset P) {M : ℝ} (h0 : ∀ v, 0 ≤ a v * d v)
    (h1 : ∀ v, a v * d v ≤ M) (h2 : ∀ v ∉ T, a v * d v ≤ 1) : (∏ᶠ v, a v) * ∏ᶠ v, d v ≤ M ^ T.card := by
  classical
  rw [finprod_eq_prod_of_mulSupport_subset a (s := ha.toFinset ∪ hd.toFinset ∪ T) (fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ (ha.mem_toFinset.2 hv))),
    finprod_eq_prod_of_mulSupport_subset d (s := ha.toFinset ∪ hd.toFinset ∪ T) (fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ (hd.mem_toFinset.2 hv))), ← Finset.prod_mul_distrib,
    ← Finset.prod_sdiff (Finset.subset_union_right : T ⊆ _)]
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun v _ => h0 v) (Finset.prod_le_one₀ (fun v _ => h0 v) fun v hv => h2 v (Finset.mem_sdiff.1 hv).2)).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun v _ => h0 v) fun v _ => h1 v

section
variable {R : Type} [NormedCommRing R] {n : ℕ}
theorem mulVec_le {A : Matrix (Fin n) (Fin n) R} {W : Fin n → R} {a b : ℝ} (hA : ∀ i l, ‖A i l‖ ≤ a) (hW : ∀ i, ‖W i‖ ≤ b) (i : Fin n) : ‖A.mulVec W i‖ ≤ n * (a * b) := by
  rw [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (a * b) fun l _ => ?_).trans_eq (by simp))
  exact (norm_mul_le _ _).trans (mul_le_mul (hA i l) (hW l) (norm_nonneg _) ((norm_nonneg _).trans (hA i l)))

theorem near_le {A : Matrix (Fin n) (Fin n) R} {W : Fin n → R} {ε b : ℝ} (hA : ∀ i l, ‖(A - 1) i l‖ ≤ ε) (hW : ∀ i, ‖W i‖ ≤ b) (i : Fin n) :
    ‖A.mulVec W i - W i‖ ≤ n * (ε * b) := by
  have := mulVec_le hA hW i
  rwa [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at this

theorem norm_mulVec_mulVec_bounds {A B : Matrix (Fin n) (Fin n) R} {W : Fin n → R} {ε M : ℝ} (hA : ∀ i l, ‖(A - 1) i l‖ ≤ ε) (hB : ∀ i l, ‖(B - 1) i l‖ ≤ ε) (hW : ∀ i, ‖W i‖ ≤ M)
    (M1 : 1 ≤ M) (e : M * (n * (ε * M)) = 1 / 6) (i : Fin n) : ‖A.mulVec (B.mulVec W) i‖ ≤ 2 * M ∧ (1 ≤ M * ‖W i‖ → 1 ≤ 2 * M * ‖A.mulVec (B.mulVec W) i‖) := by
  have b := near_le hB hW
  have e0 := (norm_nonneg _).trans (b i)
  have e1 : n * (ε * M) ≤ 1 / 6 := by nlinarith
  have c (l) : ‖B.mulVec W l‖ ≤ 2 * M := by have := norm_sub_norm_le (B.mulVec W l) (W l); linarith [b l, hW l]
  have a := near_le hA c i
  have a1 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans a)
  have b1 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans (b i))
  have d : ‖W i‖ - 3 * (n * (ε * M)) ≤ ‖A.mulVec (B.mulVec W) i‖ := by linarith [a1.1, b1.1]
  refine ⟨by linarith [a1.2, b1.2, hW i], fun h => ?_⟩
  have := mul_le_mul_of_nonneg_left d (zero_le_one.trans M1)
  linarith

theorem mulVec_ultra [IsUltrametricDist R] {A : Matrix (Fin n) (Fin n) R} {W : Fin n → R} {c : ℝ} (c0 : 0 ≤ c) (i : Fin n) (h : ∀ l, ‖A i l‖ * ‖W l‖ ≤ c) : ‖A.mulVec W i‖ ≤ c :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.univ) c0 fun l _ => (norm_mul_le _ _).trans (h l)
end

theorem ev_le {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {φ : X → ℝ} (c : ContinuousOn φ K) : ∀ᶠ M in atTop, ∀ x ∈ K, φ x ≤ M := by
  obtain ⟨b, hb⟩ := hK.bddAbove_image c
  exact (eventually_ge_atTop b).mono fun M h x hx => (hb ⟨x, hx, rfl⟩).trans h

theorem ev_ge {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {φ : X → ℝ} (c : Continuous φ) (h : ∀ x ∈ K, 0 < φ x) : ∀ᶠ M in atTop, ∀ x ∈ K, 1 ≤ M * φ x :=
  (ev_le hK (c.continuousOn.inv₀ fun x hx => (h x hx).ne')).mono fun _ a x hx => (inv_le_iff_one_le_mul₀ (h x hx)).1 (a x hx)

theorem entry_le {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ} (x : GL (Fin n) K) (h : ∀ i l, ‖(x⁻¹).val i l‖ ≤ 1) (i l : Fin n) : ‖x.val i l‖ ≤ ‖x.val.det‖ := by
  have e : x.val = x.val.det • (x⁻¹).val.adjugate := by
    have a := Matrix.mul_adjugate (x⁻¹).val
    have b : x.val.det * (x⁻¹).val.det = 1 := by rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    have c : (x⁻¹).val.adjugate = (x⁻¹).val.det • x.val := by
      rw [← one_mul (x⁻¹).val.adjugate, ← x.mul_inv, mul_assoc, a, Matrix.mul_smul, mul_one]
    rw [c, smul_smul, b, one_smul]
  have d : ‖(x⁻¹).val.adjugate i l‖ ≤ 1 := by
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
    have s : ∀ y : K, ‖Equiv.Perm.sign σ • y‖ = ‖y‖ := fun y => by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s | s <;> simp [s]
    rw [s, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact h _ _
  have f : x.val i l = x.val.det * (x⁻¹).val.adjugate i l := congrFun (congrFun e i) l
  rw [f, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) d

open NumberField Classical in
theorem norm_eq (x : mixedEmbedding.mixedSpace ℚ) : mixedEmbedding.norm x = ‖x‖ := by
  have u : (Finset.univ : Finset (InfinitePlace ℚ)) = {Rat.infinitePlace} := Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun _ _ => Subsingleton.elim _ _⟩
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace, mixedEmbedding.norm_apply]
  simp only [u, Finset.prod_singleton, Finset.sup'_singleton]
  rw [InfinitePlace.mult, ite_eq_left Rat.isReal_infinitePlace, pow_one]

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Major
