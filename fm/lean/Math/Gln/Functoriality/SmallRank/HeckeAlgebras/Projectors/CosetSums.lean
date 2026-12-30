import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Gln.Functoriality.SmallRank.PadicGroups.Characters.LinearIndependence
section
open scoped Topology Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
variable {G : Type} [Group G]
structure IsFiniteCosetFunction (K : Subgroup G) (f : G → ℂ) : Prop where
  ri : ∀ k ∈ K, ∀ x, f (x * k) = f x
  fin : {c : G ⧸ K | f c.out ≠ 0}.Finite
def Tq (K : Subgroup G) (R : Rp G) (f : G → ℂ) : Module.End ℂ R.Y := ∑ᶠ c : G ⧸ K, f c.out • R.π c.out
def cv (K : Subgroup G) (a b : G → ℂ) (x : G) : ℂ := ∑ᶠ c : G ⧸ K, a c.out * b (c.out⁻¹ * x)
variable {K J : Subgroup G} {R R' : Rp G} {f f' a b : G → ℂ}
theorem out_mk (K : Subgroup G) (x : G) : ∃ k ∈ K, ((x : G ⧸ K).out) = x * k := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
  exact ⟨k, k.2, hk⟩
theorem apply_out_of_right_invariant {X : Type} {s : G → X} (h : ∀ k ∈ K, ∀ x, s (x * k) = s x) (x : G) : s ((x : G ⧸ K).out) = s x := by
  obtain ⟨k, hk, e⟩ := out_mk K x
  rw [e, h k hk]
theorem smul_out (g : G) (c : G ⧸ K) : ∃ k ∈ K, (g • c).out = g * c.out * k := by
  have : g • c = ((g * c.out : G) : G ⧸ K) := by
    conv_lhs => rw [← c.out_eq]
    rfl
  rw [this]; exact out_mk K _
theorem finsum_coset_mul_left {X : Type} [AddCommMonoid X] {s : G → X} (h : ∀ k ∈ K, ∀ x, s (x * k) = s x) (g : G) :
    ∑ᶠ c : G ⧸ K, s (g * c.out) = ∑ᶠ c : G ⧸ K, s c.out := by
  rw [← finsum_comp_equiv (MulAction.toPerm g : Equiv.Perm (G ⧸ K)) (f := fun c => s c.out)]
  refine finsum_congr fun c => ?_
  obtain ⟨k, hk, e⟩ := smul_out g c
  show _ = s (g • c).out
  rw [e, h k hk]
theorem IsFiniteCosetFunction.tq (h : IsFiniteCosetFunction K f) (S : Finset (G ⧸ K)) (hS : ∀ c, f c.out ≠ 0 → c ∈ S) :
    Tq K R f = ∑ c ∈ S, f c.out • R.π c.out := by
  refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
  refine hS c fun e => hc ?_
  simp [e]
theorem IsFiniteCosetFunction.cosetSumOp_apply (h : IsFiniteCosetFunction K f) (y) : Tq K R f y = ∑ᶠ c : G ⧸ K, f c.out • R.π c.out y := by
  rw [h.tq h.fin.toFinset (fun c hc => h.fin.mem_toFinset.2 hc), LinearMap.sum_apply]
  refine (finsum_eq_sum_of_support_subset _ fun c hc => ?_).symm
  refine h.fin.mem_toFinset.2 fun e => hc ?_
  simp [e]
theorem IsFiniteCosetFunction.add (h : IsFiniteCosetFunction K f) (h' : IsFiniteCosetFunction K f') : IsFiniteCosetFunction K (f + f') := ⟨fun k hk x => by simp [h.ri k hk, h'.ri k hk],
  (h.fin.union h'.fin).subset fun c hc => by
    by_contra n
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at n
    exact hc (by simp [n.1, n.2])⟩
theorem IsFiniteCosetFunction.smul (h : IsFiniteCosetFunction K f) (t : ℂ) : IsFiniteCosetFunction K (t • f) := ⟨fun k hk x => by simp [h.ri k hk],
  h.fin.subset fun c hc e => hc (by simp [e])⟩
theorem fs_zero : IsFiniteCosetFunction K (0 : G → ℂ) := ⟨fun _ _ _ => rfl, by simp⟩
theorem fs_sum {ι : Type} (s : Finset ι) {F : ι → G → ℂ} (h : ∀ i ∈ s, IsFiniteCosetFunction K (F i)) : IsFiniteCosetFunction K (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using fs_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem IsFiniteCosetFunction.left (h : IsFiniteCosetFunction K f) (g : G) : IsFiniteCosetFunction K fun x => f (g⁻¹ * x) := ⟨fun k hk x => by
    rw [← mul_assoc, h.ri k hk], by
  refine (h.fin.preimage (f := fun c : G ⧸ K => g⁻¹ • c) (MulAction.injective _).injOn).subset fun c hc => ?_
  obtain ⟨k, hk, e⟩ := smul_out g⁻¹ c
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, h.ri k hk]
  exact hc⟩
theorem cosetSumOp_add (h : IsFiniteCosetFunction K f) (h' : IsFiniteCosetFunction K f') : Tq K R (f + f') = Tq K R f + Tq K R f' := by
  have hS : ∀ c : G ⧸ K, (f + f') c.out ≠ 0 → c ∈ h.fin.toFinset ∪ h'.fin.toFinset := fun c hc => by
    by_contra n
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at n
    exact hc (by simp [n.1, n.2])
  rw [(h.add h').tq _ hS, h.tq (h.fin.toFinset ∪ h'.fin.toFinset) fun c hc => by simp [hc],
    h'.tq (h.fin.toFinset ∪ h'.fin.toFinset) fun c hc => by simp [hc], ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by simp [add_smul]
theorem cosetSumOp_smul (h : IsFiniteCosetFunction K f) (t : ℂ) : Tq K R (t • f) = t • Tq K R f := by
  rw [(h.smul t).tq h.fin.toFinset fun c hc => h.fin.mem_toFinset.2 fun e => hc (by simp [e]),
    h.tq h.fin.toFinset fun c hc => h.fin.mem_toFinset.2 hc, Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => by simp [smul_smul]
theorem cosetSumOp_zero : Tq K R (0 : G → ℂ) = 0 := by simp [Tq]
theorem cosetSumOp_sum {ι : Type} (s : Finset ι) {F : ι → G → ℂ} (h : ∀ i ∈ s, IsFiniteCosetFunction K (F i)) :
    Tq K R (∑ i ∈ s, F i) = ∑ i ∈ s, Tq K R (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [cosetSumOp_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, cosetSumOp_add (h i (by simp)) (fs_sum s fun j hj => h j (by simp [hj])),
      ih fun j hj => h j (by simp [hj])]
theorem cosetSumOp_left_translate (h : IsFiniteCosetFunction K f) (g : G) {y} (hy : y ∈ fx R K) :
    Tq K R (fun x => f (g⁻¹ * x)) y = R.π g (Tq K R f y) := by
  rw [(h.left g).cosetSumOp_apply, h.cosetSumOp_apply]
  have : ∀ k ∈ K, ∀ x, (fun x => f (g⁻¹ * x) • R.π x y) (x * k) = (fun x => f (g⁻¹ * x) • R.π x y) x := fun k hk x => by
    show f (g⁻¹ * (x * k)) • R.π (x * k) y = _
    rw [← mul_assoc, h.ri k hk, map_mul, Module.End.mul_apply, (InertHeckeOperators.mem_fixedVectors_iff₄ R).1 hy k hk]
  refine (finsum_coset_mul_left (K := K) (s := fun x => f (g⁻¹ * x) • R.π x y) this g).symm.trans ?_
  rw [map_finsum _ (by
    refine h.fin.subset fun c hc e => hc ?_
    simp [e])]
  exact finsum_congr fun c => by simp [map_mul, Module.End.mul_apply]
theorem map_cosetSumOp (h : IsFiniteCosetFunction K f) (j : R.Y →ₗ[ℂ] R'.Y) (hj : ∀ g y, j (R.π g y) = R'.π g (j y)) (y) :
    j (Tq K R f y) = Tq K R' f (j y) := by
  rw [h.tq h.fin.toFinset fun c hc => h.fin.mem_toFinset.2 hc, h.tq h.fin.toFinset fun c hc => h.fin.mem_toFinset.2 hc]
  simp [hj]
theorem cosetSum_mem_fixed (h : IsFiniteCosetFunction K f) (hl : ∀ j ∈ J, ∀ x, f (j * x) = f x) {y} (hy : y ∈ fx R K) : Tq K R f y ∈ fx R J :=
  (InertHeckeOperators.mem_fixedVectors_iff₄ R).2 fun j hj => by
    rw [← cosetSumOp_left_translate h j hy]
    congr 2
    funext x
    rw [hl _ (inv_mem hj)]
end UnitaryBaseChange.CosetSumOperator
end
end
section
open scoped Topology Classical ENNReal
open MeasureTheory
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
section alg
variable {G : Type} [Group G] {K J : Subgroup G} {R : Rp G} {a b e : G → ℂ}
def ind (K : Subgroup G) (x : G) : ℂ := if x ∈ K then 1 else 0
theorem ind_left {j} (hj : j ∈ K) (x) : ind K (j * x) = ind K x := by simp [ind, Subgroup.mul_mem_cancel_left K hj]
theorem ind_right {j} (hj : j ∈ K) (x) : ind K (x * j) = ind K x := by simp [ind, Subgroup.mul_mem_cancel_right K hj]
theorem cosetConvolution_eq_sum₂ (ha : IsFiniteCosetFunction K a) (x : G) : cv K a b x = ∑ c ∈ ha.fin.toFinset, a c.out * b (c.out⁻¹ * x) := by
  refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
  refine ha.fin.mem_toFinset.2 fun e => hc ?_
  simp [e]
theorem cv_eq_sum_translate (ha : IsFiniteCosetFunction K a) : cv K a b = ∑ c ∈ ha.fin.toFinset, a c.out • fun x => b (c.out⁻¹ * x) := by
  funext x; rw [cosetConvolution_eq_sum₂ ha, Finset.sum_apply]; rfl
theorem Fs_cv (ha : IsFiniteCosetFunction K a) (hb : IsFiniteCosetFunction J b) : IsFiniteCosetFunction J (cv K a b) := by
  rw [cv_eq_sum_translate ha]
  exact fs_sum _ fun c _ => (hb.left _).smul _
theorem Tq_cv_eq_Tq_Tq (ha : IsFiniteCosetFunction K a) (hb : IsFiniteCosetFunction J b) {y} (hy : y ∈ fx R J) : Tq J R (cv K a b) y = Tq K R a (Tq J R b y) := by
  rw [cv_eq_sum_translate ha, cosetSumOp_sum _ (fun c _ => (hb.left _).smul _), LinearMap.sum_apply,
    ha.tq ha.fin.toFinset (fun c hc => ha.fin.mem_toFinset.2 hc), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [cosetSumOp_smul (hb.left _), LinearMap.smul_apply, cosetSumOp_left_translate hb _ hy]; rfl
theorem cosetConvolution_left_invariant (ha : ∀ k ∈ K, ∀ x, a (x * k) = a x) (hb : ∀ k ∈ K, ∀ x, b (k * x) = b x) {j : G}
    (hj : ∀ x, a (j * x) = a x) (x : G) : cv K a b (j * x) = cv K a b x := by
  have := finsum_coset_mul_left (K := K) (s := fun x' => a x' * b (x'⁻¹ * (j * x))) (fun k hk x' => by
    show a (x' * k) * b ((x' * k)⁻¹ * (j * x)) = _
    rw [ha k hk, mul_inv_rev, mul_assoc, hb _ (inv_mem hk)]) j
  rw [cv, ← this]
  exact finsum_congr fun c => by simp [hj, mul_assoc]
theorem cosetConvolution_indicator (he : IsFiniteCosetFunction J e) (x : G) : cv J e (ind J) x = e x := by
  rw [cv, finsum_eq_single _ (x : G ⧸ J)]
  · obtain ⟨k, hk, h⟩ := out_mk J x
    rw [h, he.ri k hk, ind]; simp [hk]
  · intro c hc
    have : c.out⁻¹ * x ∉ J := fun h => hc ((QuotientGroup.out_eq' c).symm.trans (QuotientGroup.eq.2 h))
    simp [ind, this]
theorem mk_of {c : G ⧸ K} {a t b : G} (e : c.out = a * t * b) (hb : b ∈ K) : ((a * t : G) : G ⧸ K) = c :=
  (QuotientGroup.eq.2 (by rw [e]; simpa [mul_assoc] using hb)).trans (QuotientGroup.out_eq' c)
theorem isFiniteCosetFunction_doubleCosetIndicator {t : G} (h : (dc K t).Finite) : IsFiniteCosetFunction K (SimpleTraceFormula.doubleCosetIndicator₄ K t) := ⟨fun k hk x => by
    have : (∃ a ∈ K, ∃ b ∈ K, x * k = a * t * b) ↔ ∃ a ∈ K, ∃ b ∈ K, x = a * t * b :=
      ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k⁻¹, mul_mem hb (inv_mem hk), by rw [← mul_assoc, ← e]; group⟩,
        fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k, mul_mem hb hk, by rw [e]; group⟩⟩
    simp [SimpleTraceFormula.doubleCosetIndicator₄, this], h.subset fun c hc => by
    have : ∃ a ∈ K, ∃ b ∈ K, c.out = a * t * b := by
      by_contra n
      exact hc (by simp only [SimpleTraceFormula.doubleCosetIndicator₄]; rw [if_neg n])
    obtain ⟨a, ha, b, hb, e⟩ := this
    exact ⟨a, ha, (mk_of e hb).symm⟩⟩
theorem cosetSumOp_doubleCosetIndicator {t : G} (h : (dc K t).Finite) (y) : Tq K R (SimpleTraceFormula.doubleCosetIndicator₄ K t) y = hk R K t y := by
  rw [(isFiniteCosetFunction_doubleCosetIndicator h).cosetSumOp_apply, hk, finsum_mem_def]
  refine finsum_congr fun c => ?_
  by_cases hc : c ∈ dc K t
  · obtain ⟨u, hu, rfl⟩ := hc
    obtain ⟨k, hk, e⟩ := out_mk K (u * t)
    rw [Set.indicator_of_mem (show ((u * t : G) : G ⧸ K) ∈ dc K t from ⟨u, hu, rfl⟩)]
    simp only [SimpleTraceFormula.doubleCosetIndicator₄]
    rw [if_pos ⟨u, hu, k, hk, e⟩, one_smul]
  · rw [Set.indicator_of_notMem hc]
    have : ¬ ∃ a ∈ K, ∃ b ∈ K, c.out = a * t * b := fun ⟨a, ha, b, hb, e⟩ => hc ⟨a, ha, (mk_of e hb).symm⟩
    simp only [SimpleTraceFormula.doubleCosetIndicator₄]
    rw [if_neg this, zero_smul]
end alg
section op
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] {μ : Measure G} [μ.IsHaarMeasure]
  {ρ : Rp G} {f : G → ℂ} {K : Subgroup G}
theorem intg (hs : SymplecticTransfer.Smooth ρ.π) (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (l : ρ.Y →ₗ[ℂ] ℂ) (y) : Integrable (fun g => f g * l (ρ.π g y)) μ :=
  (hf.1.continuous.mul ((orb_lc hs y).comp l).continuous).integrable_of_hasCompactSupport hf.2.mul_right
theorem ex_vec (hs : SymplecticTransfer.Smooth ρ.π) (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (y : ρ.Y) :
    ∃ z, ∀ l : ρ.Y →ₗ[ℂ] ℂ, l z = ∫ g, f g * l (ρ.π g y) ∂μ := by
  obtain ⟨s, r, c, -, e⟩ := SymplecticTransfer.GeometricLemmaDoubleCoset.quad _ (hf.1.prodMk (orb_lc hs y)) μ _ hf.2
  refine ⟨∑ m ∈ s, c m • f (r m) • ρ.π (r m) y, fun l => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]]
  simpa [map_sum] using (e fun m => m.1 * l m.2).symm
theorem isOp (hs : SymplecticTransfer.Smooth ρ.π) (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : SimpleTraceFormula.IsOp μ ρ f (SimpleTraceFormula.opR μ ρ f) := by
  choose z hz using ex_vec (μ := μ) hs hf
  refine Classical.epsilon_spec (p := SimpleTraceFormula.IsOp μ ρ f) ⟨⟨⟨z, fun a b => dual_ext fun l => ?_⟩, fun c a => dual_ext fun l => ?_⟩, fun l y => hz y l⟩
  · simp only [map_add, hz, mul_add]; exact integral_add (intg hs hf l a) (intg hs hf l b)
  · simp only [map_smul, hz, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, integral_const_mul]
theorem IsFiniteCosetFunction.locallyConstantCompact_of_finiteCoset (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (h : IsFiniteCosetFunction K f) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f := by
  have lc := AdelicMatching.lc_of_right ho h.ri
  refine ⟨lc, AdelicMatching.cpt_of_lc lc (C := ⋃ c ∈ h.fin.toFinset, (fun x => c.out * x) '' (K : Set G))
    (h.fin.toFinset.isCompact_biUnion fun c _ => hc.image (by fun_prop)) fun x hx => ?_⟩
  obtain ⟨k, hk, e⟩ := out_mk K x
  have h1 : f ((x : G ⧸ K).out) ≠ 0 := by rw [e, h.ri k hk]; exact hx
  refine Set.mem_biUnion (h.fin.mem_toFinset.2 h1) ⟨k⁻¹, inv_mem hk, ?_⟩
  simp [e]
theorem integralOp_eq_smul_cosetSumOp (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (hs : SymplecticTransfer.Smooth ρ.π) (h : IsFiniteCosetFunction K f) {y} (hy : y ∈ fx ρ K) :
    SimpleTraceFormula.opR μ ρ f y = (μ.real K : ℂ) • Tq K ρ f y := dual_ext fun l => by
  rw [isOp (μ := μ) hs (h.locallyConstantCompact_of_finiteCoset ho hc) l y, h.tq h.fin.toFinset fun c hc => h.fin.mem_toFinset.2 hc]
  set S := h.fin.toFinset
  let A : G ⧸ K → Set G := fun c => (fun x => c.out⁻¹ * x) ⁻¹' (K : Set G)
  have mA : ∀ c, MeasurableSet (A c) := fun c => (ho.preimage (by fun_prop)).measurableSet
  have vA : ∀ c, μ.real (A c) = μ.real K := fun c => by
    simp only [Measure.real, A, measure_preimage_mul]
  have fA : ∀ c, μ (A c) ≠ ∞ := fun c => by
    rw [show μ (A c) = μ K by simp only [A, measure_preimage_mul]]; exact hc.measure_lt_top.ne
  have key : ∀ g, f g * l (ρ.π g y) = ∑ c ∈ S, (A c).indicator (fun _ => f c.out * l (ρ.π c.out y)) g := fun g => by
    have mem : ∀ c : G ⧸ K, g ∈ A c ↔ c = (g : G ⧸ K) := fun c => by
      show c.out⁻¹ * g ∈ K ↔ _
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    have r := apply_out_of_right_invariant (K := K) (s := fun x => f x * l (ρ.π x y)) (fun k hk x => by
      rw [h.ri k hk, map_mul, Module.End.mul_apply, (InertHeckeOperators.mem_fixedVectors_iff₄ ρ).1 hy k hk]) g
    by_cases m : (g : G ⧸ K) ∈ S
    · rw [Finset.sum_eq_single_of_mem _ m fun c _ ne => Set.indicator_of_notMem (fun q => ne ((mem c).1 q)) _,
        Set.indicator_of_mem ((mem _).2 rfl)]
      exact r.symm
    · rw [Finset.sum_eq_zero fun c hc => Set.indicator_of_notMem (fun q => m ((mem c).1 q ▸ hc)) _]
      have : f ((g : G ⧸ K).out) = 0 := by
        by_contra n
        exact m (h.fin.mem_toFinset.2 n)
      obtain ⟨k, hk, e⟩ := out_mk K g
      rw [e, h.ri k hk] at this
      simp [this]
  rw [show (fun g => f g * l (ρ.π g y)) = fun g => ∑ c ∈ S, (A c).indicator (fun _ => f c.out * l (ρ.π c.out y)) g from funext key,
    integral_finsetSum _ fun c _ => (integrable_indicator_iff (mA c)).2 (integrableOn_const (fA c))]
  simp only [integral_indicator_const _ (mA _), vA, map_smul, map_sum, smul_eq_mul, LinearMap.sum_apply,
    LinearMap.smul_apply, Complex.real_smul, Finset.mul_sum]
end op
end UnitaryBaseChange.CosetSumOperator
end
end
section
open scoped Topology Classical ENNReal
open MeasureTheory
open AutomorphicComparison (Rp)
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] {μ : Measure G} [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
  {ρ : Rp G} {f : G → ℂ} {J : Subgroup G}
theorem fin_cpt (ho : IsOpen (J : Set G)) {C : Set G} (hc : IsCompact C) : {c : G ⧸ J | c.out ∈ C}.Finite := by
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology ho
  refine (hc.image (QuotientGroup.continuous_mk (N := J))).finite_of_discrete.subset fun c hc => ?_
  exact ⟨_, hc, QuotientGroup.out_eq' c⟩
theorem Fs_of_LCC_of_right_invariant (ho : IsOpen (J : Set G)) (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (ri : ∀ k ∈ J, ∀ x, f (x * k) = f x) : IsFiniteCosetFunction J f :=
  ⟨ri, (fin_cpt ho hf.2).subset fun c hc => subset_tsupport f hc⟩
theorem isFiniteCosetFunction_indicator (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) : IsFiniteCosetFunction J (ind J) :=
  ⟨fun k hk x => ind_right hk x, (fin_cpt ho hc).subset fun c hc => by
    by_contra n
    exact hc (by simp only [ind]; exact if_neg n)⟩
theorem locallyConstantCompact_indicator₂ (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (ind J) := (isFiniteCosetFunction_indicator ho hc).locallyConstantCompact_of_finiteCoset ho hc
theorem p_fix (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (hs : SymplecticTransfer.Smooth ρ.π) {y} (hy : y ∈ fx ρ J) :
    SimpleTraceFormula.opR μ ρ (ind J) y = (μ.real J : ℂ) • y := dual_ext fun l => by
  rw [isOp (μ := μ) hs (locallyConstantCompact_indicator₂ ho hc) l y]
  have : (fun g => ind J g * l (ρ.π g y)) = (J : Set G).indicator fun _ => l y := by
    funext g
    by_cases m : g ∈ J
    · rw [Set.indicator_of_mem (by exact m), (InertHeckeOperators.mem_fixedVectors_iff₄ ρ).1 hy g m]; simp [ind, m]
    · rw [Set.indicator_of_notMem (by exact m)]; simp [ind, m]
  rw [this, integral_indicator_const _ ho.measurableSet]
  simp
theorem p_mem (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (hs : SymplecticTransfer.Smooth ρ.π) (y) :
    SimpleTraceFormula.opR μ ρ (ind J) y ∈ fx ρ J := (InertHeckeOperators.mem_fixedVectors_iff₄ ρ).2 fun k hk => dual_ext fun l => by
  have h1 := isOp (μ := μ) hs (locallyConstantCompact_indicator₂ ho hc) (l ∘ₗ ρ.π k) y
  have h2 := isOp (μ := μ) hs (locallyConstantCompact_indicator₂ ho hc) l y
  simp only [LinearMap.comp_apply] at h1
  rw [h1, h2, ← integral_mul_left_eq_self (μ := μ) (fun g => ind J g * l (ρ.π g y)) k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [ind_left hk, map_mul, Module.End.mul_apply]
theorem p_right (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (hs : SymplecticTransfer.Smooth ρ.π) {k} (hk : k ∈ J) (y) :
    SimpleTraceFormula.opR μ ρ (ind J) (ρ.π k y) = SimpleTraceFormula.opR μ ρ (ind J) y := dual_ext fun l => by
  rw [isOp (μ := μ) hs (locallyConstantCompact_indicator₂ ho hc) l, isOp (μ := μ) hs (locallyConstantCompact_indicator₂ ho hc) l y,
    ← integral_mul_right_eq_self (μ := μ) (fun g => ind J g * l (ρ.π g y)) k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [ind_right hk, map_mul, Module.End.mul_apply]
theorem dual_sys (μ : Measure G) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (hs : SymplecticTransfer.Smooth ρ.π)
    [FiniteDimensional ℂ (fx ρ J)] : ∃ (d : ℕ) (Y : Fin d → ρ.Y) (L : Fin d → ρ.Y →ₗ[ℂ] ℂ), (∀ i, Y i ∈ fx ρ J) ∧
      (∀ i, ∀ k ∈ J, ∀ y, L i (ρ.π k y) = L i y) ∧ ∀ y ∈ fx ρ J, ∑ i, L i y • Y i = y := by
  have hm : (μ.real J : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos (ho.measure_pos μ ⟨1, one_mem _⟩).ne' hc.measure_lt_top.ne).ne'
  let B := Module.finBasis ℂ (fx ρ J)
  let P : ρ.Y →ₗ[ℂ] fx ρ J := LinearMap.codRestrict (fx ρ J) ((μ.real J : ℂ)⁻¹ • SimpleTraceFormula.opR μ ρ (ind J))
    fun y => Submodule.smul_mem _ _ (p_mem ho hc hs y)
  have hP : ∀ y (hy : y ∈ fx ρ J), P y = ⟨y, hy⟩ := fun y hy => Subtype.ext (by
    simp only [P, LinearMap.codRestrict_apply, LinearMap.smul_apply]
    rw [p_fix ho hc hs hy, smul_smul, inv_mul_cancel₀ hm, one_smul])
  refine ⟨_, fun i => (B i : ρ.Y), fun i => B.coord i ∘ₗ P, fun i => (B i).2, fun i k hk y => ?_, fun y hy => ?_⟩
  · simp only [LinearMap.comp_apply]
    congr 1
    refine Subtype.ext ?_
    simp only [P, LinearMap.codRestrict_apply, LinearMap.smul_apply]
    rw [p_right ho hc hs hk]
  · simp only [LinearMap.comp_apply, hP y hy]
    conv_rhs => rw [show y = ((⟨y, hy⟩ : fx ρ J) : ρ.Y) from rfl, ← B.sum_repr ⟨y, hy⟩]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.coord_apply]
end UnitaryBaseChange.CosetSumOperator
end
end
section
open scoped Topology Classical
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {J J' : Subgroup G} {R : Rp G} {f : G → ℂ}
def LeftTranslateSpan (f : G → ℂ) : Submodule ℂ (G → ℂ) := Submodule.span ℂ (Set.range fun (g : G) x => f (g * x))
theorem fin_cosets (ho : IsOpen (J' : Set G)) (hc : IsCompact (J : Set G)) : {c : G ⧸ J' | c.out ∈ J}.Finite := by
  have : DiscreteTopology (G ⧸ J') := QuotientGroup.discreteTopology ho
  refine (hc.image (QuotientGroup.continuous_mk (N := J'))).finite_of_discrete.subset fun c hc => ?_
  exact ⟨_, hc, QuotientGroup.out_eq' c⟩
theorem fs_ind (hle : J' ≤ J) (ho : IsOpen (J' : Set G)) (hc : IsCompact (J : Set G)) : IsFiniteCosetFunction J' (ind J) :=
  ⟨fun k hk x => ind_right (hle hk) x, (fin_cosets ho hc).subset fun c hc => by
    by_contra n
    exact hc (by simp only [ind]; exact if_neg n)⟩
def nc (J J' : Subgroup G) : ℕ := Set.ncard {c : G ⧸ J' | c.out ∈ J}
theorem nc_pos_of_isOpen_of_isCompact (hle : J' ≤ J) (ho : IsOpen (J' : Set G)) (hc : IsCompact (J : Set G)) : 0 < nc J J' :=
  (Set.ncard_pos (fin_cosets ho hc)).2 ⟨((1 : G) : G ⧸ J'), by
    obtain ⟨k, hk, e⟩ := out_mk J' 1
    show Quotient.out _ ∈ J
    erw [e]; rw [one_mul]; exact hle hk⟩
theorem cosetSumOp_indicator_eq_index_smul (hle : J' ≤ J) (ho : IsOpen (J' : Set G)) (hc : IsCompact (J : Set G)) {y} (hy : y ∈ fx R J) :
    Tq J' R (ind J) y = (nc J J' : ℂ) • y := by
  have h := fin_cosets ho hc
  rw [(fs_ind hle ho hc).tq h.toFinset fun c hc => h.mem_toFinset.2 (by
    by_contra n
    exact hc (by simp only [ind]; exact if_neg n)), LinearMap.sum_apply]
  have e : ∀ c ∈ h.toFinset, ((ind J c.out • R.π c.out : Module.End ℂ R.Y)) y = y := fun c hc => by
    have m : c.out ∈ J := h.mem_toFinset.1 hc
    simp [ind, m, (InertHeckeOperators.mem_fixedVectors_iff₄ R).1 hy _ m]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nc, Set.ncard_eq_toFinset_card _ h, Nat.cast_smul_eq_nsmul]
theorem exists_cosetSum_eq_asAlgebraHom (ho : IsOpen (J : Set G)) (hl : ∀ k ∈ J, ∀ x, f (k * x) = f x) (hf : IsFiniteCosetFunction J f) (r : MonoidAlgebra ℂ G) :
    ∃ (e0 : G → ℂ) (J' : Subgroup G), J' ≤ J ∧ IsOpen (J' : Set G) ∧ (∀ k ∈ J', ∀ x, e0 (k * x) = e0 x) ∧ IsFiniteCosetFunction J e0 ∧
      (∀ g, (fun x => e0 (g * x)) ∈ LeftTranslateSpan f) ∧ ∀ (R : Rp G) y, y ∈ fx R J → Tq J R e0 y = R.π.asAlgebraHom r (Tq J R f y) := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    refine ⟨fun x => f (g⁻¹ * x), J ⊓ J.comap (MulAut.conj g⁻¹).toMonoidHom, inf_le_left, ?_, fun k hk x => ?_, hf.left g,
      fun h => Submodule.subset_span ⟨g⁻¹ * h, by funext x; simp [mul_assoc]⟩, fun R y hy => ?_⟩
    · rw [Subgroup.coe_inf]
      exact ho.inter (ho.preimage (by
        show Continuous fun x => g⁻¹ * x * g⁻¹⁻¹
        fun_prop))
    · have : g⁻¹ * k * g⁻¹⁻¹ ∈ J := hk.2
      show f (g⁻¹ * (k * x)) = f (g⁻¹ * x)
      rw [← hl _ this (g⁻¹ * x)]
      congr 1
      group
    · rw [cosetSumOp_left_translate hf g hy, Representation.asAlgebraHom_of]
  | add a b ha hb =>
    obtain ⟨a', Ja, a1, a2, a3, a4, a5, a6⟩ := ha
    obtain ⟨b', Jb, b1, b2, b3, b4, b5, b6⟩ := hb
    refine ⟨a' + b', Ja ⊓ Jb, inf_le_left.trans a1, ?_, fun k hk x => ?_, a4.add b4, fun g => ?_, fun R y hy => ?_⟩
    · rw [Subgroup.coe_inf]; exact a2.inter b2
    · simp [a3 k hk.1, b3 k hk.2]
    · exact Submodule.add_mem _ (a5 g) (b5 g)
    · rw [cosetSumOp_add a4 b4, LinearMap.add_apply, a6 R y hy, b6 R y hy, map_add, LinearMap.add_apply]
  | smul c a ha =>
    obtain ⟨a', Ja, a1, a2, a3, a4, a5, a6⟩ := ha
    refine ⟨c • a', Ja, a1, a2, fun k hk x => ?_, a4.smul c, fun g => Submodule.smul_mem _ c (a5 g), fun R y hy => ?_⟩
    · simp [a3 k hk]
    · rw [cosetSumOp_smul a4, LinearMap.smul_apply, a6 R y hy, map_smul, LinearMap.smul_apply]
theorem lft (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (hl : ∀ k ∈ J, ∀ x, f (k * x) = f x) (hf : IsFiniteCosetFunction J f)
    (r : MonoidAlgebra ℂ G) : ∃ e, (∀ k ∈ J, ∀ x, e (k * x) = e x) ∧ IsFiniteCosetFunction J e ∧ e ∈ LeftTranslateSpan f ∧ ∀ (R : Rp G) (y), y ∈ fx R J →
      (R.π.asAlgebraHom r (Tq J R f y) ∈ fx R J → Tq J R e y = R.π.asAlgebraHom r (Tq J R f y)) ∧
      (R.π.asAlgebraHom r (Tq J R f y) = 0 → Tq J R e y = 0) := by
  obtain ⟨e0, J', le', oJ, l0, fe0, sp, tr⟩ := exists_cosetSum_eq_asAlgebraHom ho hl hf r
  have fa := fs_ind le' oJ hc
  have np : (nc J J' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (nc_pos_of_isOpen_of_isCompact le' oJ hc).ne'
  refine ⟨(nc J J' : ℂ)⁻¹ • cv J' (ind J) e0, fun k hk x => ?_, (Fs_cv fa fe0).smul _, ?_, fun R y hy => ?_⟩
  · simp only [Pi.smul_apply]
    rw [cosetConvolution_left_invariant fa.ri l0 (ind_left hk)]
  · rw [cv_eq_sum_translate fa]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (sp _))
  · rw [cosetSumOp_smul (Fs_cv fa fe0), LinearMap.smul_apply, Tq_cv_eq_Tq_Tq fa fe0 hy, tr R y hy]
    refine ⟨fun m => ?_, fun z => ?_⟩
    · rw [cosetSumOp_indicator_eq_index_smul le' oJ hc m, smul_smul, inv_mul_cancel₀ np, one_smul]
    · rw [z, map_zero, smul_zero]
theorem dens_fam' {ι : Type} [Fintype ι] (ρ : ι → Rp G) (hi : ∀ k, SymplecticTransfer.Irred (ρ k).π)
    (hn : ∀ k k', AutomorphicRepresentationsGL.IsIsomorphicRep (ρ k) (ρ k') → k = k') (k₀ : ι) (W : ∀ k, Submodule ℂ (ρ k).Y)
    [∀ k, FiniteDimensional ℂ (W k)] : ∃ r : MonoidAlgebra ℂ G, ∀ k, ∀ y ∈ W k,
      (ρ k).π.asAlgebraHom r y = if k = k₀ then y else 0 := by
  let : ∀ k, Module (MonoidAlgebra ℂ G) (ρ k).Y := fun k => Module.compHom _ (ρ k).π.asAlgebraHom.toRingHom
  have sm : ∀ k (r : MonoidAlgebra ℂ G) (y : (ρ k).Y), r • y = (ρ k).π.asAlgebraHom r y := fun _ _ _ => rfl
  have sc : ∀ k (c : ℂ) (y : (ρ k).Y), (algebraMap ℂ (MonoidAlgebra ℂ G) c) • y = c • y := fun k c y => by
    rw [sm, AlgHom.commutes]; rfl
  have sg : ∀ k g (y : (ρ k).Y), (MonoidAlgebra.of ℂ G g) • y = (ρ k).π g y := fun k c y => by
    rw [sm, Representation.asAlgebraHom_of]
  clear_value this
  have : ∀ k, IsSimpleModule (MonoidAlgebra ℂ G) (ρ k).Y := fun k => by
    have := (hi k).1
    refine { eq_bot_or_eq_top := fun U => ?_ }
    let U' : Submodule ℂ (ρ k).Y :=
      { U.toAddSubmonoid with smul_mem' := fun c x h => by rw [← sc]; exact U.smul_mem _ h }
    rcases (hi k).2 U' fun g x h => by rw [← sg]; exact U.smul_mem _ h with e | e
    · exact .inl (eq_bot_iff.2 fun x h => (e.le h : x ∈ (⊥ : Submodule ℂ _)))
    · exact .inr (eq_top_iff.2 fun x _ => (e.ge trivial : x ∈ U'))
  choose S hS using fun k => (Submodule.fg_iff_finiteDimensional (W k)).2 inferInstance
  obtain ⟨r, hr⟩ := SimpleTraceFormula.SmoothConvolutionOperator.dens_abs (R := MonoidAlgebra ℂ G) (fun k => (ρ k).Y) (fun k k' ne S => by
    let S' : (ρ k).Y →ₗ[ℂ] (ρ k').Y :=
      { toFun := S, map_add' := S.map_add, map_smul' := fun c x => by rw [← sc, S.map_smul, sc]; rfl }
    by_contra h
    refine ne (hn k k' (LocalHarmonicAnalysis.iso_of_irreducible_of_ne_zero₂ (hi k) (hi k') (φ := S') (fun e => h (LinearMap.ext fun x => (LinearMap.congr_fun e x : S' x = _)))
      fun g x => ?_))
    rw [← sg, ← sg]; exact S.map_smul _ _) k₀ S
  refine ⟨r, fun k y hy => ?_⟩
  rw [← hS] at hy
  have := hr k
  simp only [sm] at this
  split_ifs at this ⊢
  · exact SimpleTraceFormula.SmoothConvolutionOperator.eq_span' _ LinearMap.id _ this hy
  · exact SimpleTraceFormula.SmoothConvolutionOperator.eq_span' _ 0 _ this hy
theorem dens_pair {ρ₀ ρ₁ : Rp G} (h₀ : SymplecticTransfer.Irred ρ₀.π) (h₁ : SymplecticTransfer.Irred ρ₁.π) (hn : ¬ AutomorphicRepresentationsGL.IsIsomorphicRep ρ₁ ρ₀) (W₀ : Submodule ℂ ρ₀.Y)
    (W₁ : Submodule ℂ ρ₁.Y) [FiniteDimensional ℂ W₀] [FiniteDimensional ℂ W₁] : ∃ r : MonoidAlgebra ℂ G,
    (∀ y ∈ W₀, ρ₀.π.asAlgebraHom r y = y) ∧ ∀ y ∈ W₁, ρ₁.π.asAlgebraHom r y = 0 := by
  let F : Bool → Rp G := fun b => match b with
    | true => ρ₀
    | false => ρ₁
  let W : ∀ b, Submodule ℂ (F b).Y := fun b => match b with
    | true => W₀
    | false => W₁
  have : ∀ b, FiniteDimensional ℂ (W b) := fun b => match b with
    | true => (inferInstance : FiniteDimensional ℂ W₀)
    | false => (inferInstance : FiniteDimensional ℂ W₁)
  have sym : ¬ AutomorphicRepresentationsGL.IsIsomorphicRep ρ₀ ρ₁ := fun ⟨e, he⟩ => hn ⟨e.symm, fun g y => e.injective (by simp [he])⟩
  obtain ⟨r, hr⟩ := dens_fam' F (fun b => by cases b <;> assumption) (fun a b h => by
    cases a <;> cases b <;> first | rfl | exact absurd h hn | exact absurd h sym) true W
  exact ⟨r, fun y hy => (hr true y hy).trans (if_pos rfl), fun y hy => (hr false y hy).trans (if_neg (by simp))⟩
theorem exists_monoidAlgebra_id_on_and_zero_on {ι : Type} [Fintype ι] {ρ₀ : Rp G} {F : ι → Rp G} (h₀ : SymplecticTransfer.Irred ρ₀.π) (h : ∀ i, SymplecticTransfer.Irred (F i).π)
    (hn : ∀ i, ¬ AutomorphicRepresentationsGL.IsIsomorphicRep (F i) ρ₀) (W₀ : Submodule ℂ ρ₀.Y) (W : ∀ i, Submodule ℂ (F i).Y) [FiniteDimensional ℂ W₀]
    [∀ i, FiniteDimensional ℂ (W i)] : ∃ r : MonoidAlgebra ℂ G,
    (∀ y ∈ W₀, ρ₀.π.asAlgebraHom r y = y) ∧ ∀ i, ∀ y ∈ W i, (F i).π.asAlgebraHom r y = 0 := by
  suffices H : ∀ s : Finset ι, ∃ r : MonoidAlgebra ℂ G,
      (∀ y ∈ W₀, ρ₀.π.asAlgebraHom r y = y) ∧ ∀ i ∈ s, ∀ y ∈ W i, (F i).π.asAlgebraHom r y = 0 by
    obtain ⟨r, a, b⟩ := H Finset.univ
    exact ⟨r, a, fun i => b i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun y _ => by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨r, a, b⟩ := ih
    have : FiniteDimensional ℂ ((W i).map ((F i).π.asAlgebraHom r)) := inferInstance
    obtain ⟨r', a', b'⟩ := dens_pair h₀ (h i) (hn i) W₀ ((W i).map ((F i).π.asAlgebraHom r))
    refine ⟨r' * r, fun y hy => ?_, fun k hk y hy => ?_⟩
    · rw [map_mul, Module.End.mul_apply, a y hy, a' y hy]
    · rw [map_mul, Module.End.mul_apply]
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact b' _ ⟨y, hy, rfl⟩
      · rw [b k hk y hy, map_zero]
end UnitaryBaseChange.CosetSumOperator
end
end
