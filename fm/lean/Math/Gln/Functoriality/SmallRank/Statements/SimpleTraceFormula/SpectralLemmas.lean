import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralIdentities
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.IsotypicTrace
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
section
open scoped Topology
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
open LocalHarmonicAnalysis SymplecticTransfer
def TensorTraceProduct : Prop := ∀ (H G₀ ι : Type) [Fintype ι] [DecidableEq ι] (G : ι → Type) [Group H] [TopologicalSpace H]
  [MeasurableSpace H] [LG H] [Group G₀] [TopologicalSpace G₀] [MeasurableSpace G₀] [LG G₀] [∀ k, Group (G k)]
  [∀ k, TopologicalSpace (G k)] [∀ k, MeasurableSpace (G k)] [∀ k, LG (G k)] (m : ∀ k, Measure (G k)) [∀ k, IsTwoSidedHaarMeasure (m k)]
  (e : H ≃ₜ* G₀ × ∀ k, G k) (π : UnitaryContinuousRep H) (Z : Submodule ℂ π.E) (X : URep G₀) (ρ : ∀ k, Rp (G k))
  (φ : ∀ k, (ρ k).Y →ₗ[ℂ] π.E), (∀ k, HasCompactOpenSubgroupBasis (G k)) → π.IrrSub Z → Has X π (TensorTestFunction.j1 e) Z →
  (∀ T ∈ BoundedIntertwiners X π (TensorTestFunction.j1 e), ∀ u, T u ∈ Z) → (∀ k, (ρ k).Good ∧ Admis (ρ k).π ∧ φ k ≠ 0 ∧ (∀ y, φ k y ∈ Z) ∧
    ∀ g y, φ k ((ρ k).π g y) = π.ρ (TensorTestFunction.j2 e (Pi.mulSingle k g)) (φ k y)) →
  ∀ f : ∀ k, G k → ℂ, (∀ k, IsLocallyConstantCompactSupport₂ (f k)) →
  ∀ (A : π.E →L[ℂ] π.E) (hA : ∀ g, Commute A ((π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)).L g)),
    A = Op (π.comp (TensorTestFunction.j2 e) (TensorTestFunction.j2_cont e)) (Measure.pi m) (fun x => ∏ k, f k (x k)) →
    FiniteDimensional ℂ (LinearMap.range (onM X (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) A hA)) ∧
    finiteRankTrace₃ (onM X (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) A hA) = ∏ k, trR (m k) (ρ k) (f k) ∧
    ((∀ k, opR (m k) (ρ k) (f k) ≠ 0) → onM X (π.comp (TensorTestFunction.j1 e) (TensorTestFunction.j1_cont e)) A hA ≠ 0)
def TensorOperatorProduct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ k, Group (G k)]
  [∀ k, TopologicalSpace (G k)] [∀ k, MeasurableSpace (G k)] [∀ k, LG (G k)] (m : ∀ k, Measure (G k)) [∀ k, IsTwoSidedHaarMeasure (m k)]
  (π : UnitaryContinuousRep (∀ k, G k)) (f : ∀ k, G k → ℂ) (c : ∀ k, Continuous (MonoidHom.mulSingle G k)), (∀ k, Integrable (f k) (m k)) →
  ∃ h : (↑(Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun Commute fun k =>
      Op (π.comp (MonoidHom.mulSingle G k) (c k)) (m k) (f k)),
    Op π (Measure.pi m) (fun x => ∏ k, f k (x k)) = Finset.univ.noncommProd _ h
def CompactOperatorTraceExpansion : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (π : UnitaryContinuousRep H),
  (∀ Z, π.IsClosedInvariant Z → Z ≠ ⊥ → ∃ Z' ≤ Z, π.IrrSub Z') → (∀ Z Z', π.IrrSub Z → π.IrrSub Z' → Z ≠ Z' → Z ⟂ Z') →
  (∀ (R : π.E →L[ℂ] π.E) (δ : ℝ), IsCompactOperator R → 0 < δ →
    {Z | π.IrrSub Z ∧ ∃ x ∈ Z, x ≠ 0 ∧ R x ∈ Z ∧ δ * ‖x‖ ≤ ‖R x‖}.Finite) ∧
  ∀ (T : π.E →L[ℂ] π.E) (c : ℂ) (s : Finset (Submodule ℂ π.E)) (p : Submodule ℂ π.E → π.E →L[ℂ] π.E), HasTr T c →
    (∀ Z ∈ s, π.IrrSub Z ∧ ∀ x, p Z x ∈ Z ∧ x - p Z x ∈ Zᗮ) → (∀ Z, π.IrrSub Z → Z ∉ s → ∀ x ∈ Z, T x = 0) →
    ∃ t : Submodule ℂ π.E → ℂ, (∀ Z ∈ s, HasTr (p Z * T * p Z) (t Z)) ∧ c = ∑ Z ∈ s, t Z
end SimpleTraceFormula
end
end
section
open scoped Topology
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.TensorProductTrace
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel
section comm
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] {μ : Measure H} [IsTwoSidedHaarMeasure μ]
theorem Op_comm (π : UnitaryContinuousRep H) {a : H → ℂ} (ha : Integrable a μ) (B : π.E →L[ℂ] π.E)
    (hB : ∀ g v, B (π.ρ g v) = π.ρ g (B v)) : Commute B (Op π μ a) := by
  ext v
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Op_eq π ha, Op_eq π ha,
    ← B.integral_comp_comm (π.op_int ha v)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_smul, hB]
end comm
section split
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ k, Group (G k)]
  [∀ k, TopologicalSpace (G k)] [∀ k, MeasurableSpace (G k)] [∀ k, LG (G k)]
def sp (k0 : ι) : (∀ k, G k) ≃ₜ* G k0 × ∀ k : {k // k ≠ k0}, G k :=
  { toFun := fun x => (x k0, fun k => x k.1)
    invFun := fun y k => if h : k = k0 then h ▸ y.1 else y.2 ⟨k, h⟩
    left_inv := fun x => by
      funext k; by_cases h : k = k0
      · subst h; simp
      · simp [h]
    right_inv := fun y => by
      refine Prod.ext (by simp) (funext fun k => ?_)
      simp [k.2]
    map_mul' := fun x y => rfl
    continuous_toFun := (continuous_apply k0).prodMk (continuous_pi fun k => continuous_apply _)
    continuous_invFun := continuous_pi fun k => by
      by_cases h : k = k0
      · subst h; simpa using continuous_fst
      · simp only [h, ↓reduceDIte]
        exact (continuous_apply (⟨k, h⟩ : {k // k ≠ k0})).comp continuous_snd }
theorem sp_apply_eq_prod (k0 : ι) (x : ∀ k, G k) : sp k0 x = (x k0, fun k : {k // k ≠ k0} => x k.1) := rfl
theorem j1_sp_eq_mulSingle (k0 : ι) (g : G k0) : TensorTestFunction.j1 (sp k0) g = Pi.mulSingle k0 g := by
  apply (sp k0).injective
  rw [TensorTestFunction.e_j1, sp_apply_eq_prod]
  refine Prod.ext (by simp) (funext fun k => ?_)
  simp [Pi.mulSingle_eq_of_ne k.2]
theorem j2_sp_mulSingle (k0 : ι) (k : {k // k ≠ k0}) (g : G k.1) :
    TensorTestFunction.j2 (sp k0) (Pi.mulSingle k g) = Pi.mulSingle k.1 g := by
  apply (sp k0).injective
  rw [TensorTestFunction.e_j2, sp_apply_eq_prod]
  refine Prod.ext (by simp [Pi.mulSingle_eq_of_ne k.2.symm]) (funext fun k' => ?_)
  by_cases h : k' = k
  · subst h; simp
  · have a : (Pi.mulSingle k g : ∀ k : {k // k ≠ k0}, G k) k' = 1 := Pi.mulSingle_eq_of_ne h _
    have b : (Pi.mulSingle k.1 g : ∀ k, G k) k'.1 = 1 := Pi.mulSingle_eq_of_ne (fun e => h (Subtype.ext e)) _
    exact a.trans b.symm
end split
section meas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ k, Group (G k)]
  [∀ k, TopologicalSpace (G k)] [∀ k, MeasurableSpace (G k)] [∀ k, LG (G k)]
  (m : ∀ k, Measure (G k)) [∀ k, IsTwoSidedHaarMeasure (m k)]
theorem map_measurePi_splitAt (k0 : ι) : (Measure.pi m).map (sp k0) = (m k0).prod (Measure.pi fun k : {k // k ≠ k0} => m k) := by
  have ms : Measurable (sp (G := G) k0).symm := (sp k0).symm.continuous.measurable
  have mf : Measurable (sp (G := G) k0) := (sp k0).continuous.measurable
  have : Measure.pi m = ((m k0).prod (Measure.pi fun k : {k // k ≠ k0} => m k)).map (sp k0).symm := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply ms (MeasurableSet.univ_pi hs)]
    have : (sp (G := G) k0).symm ⁻¹' Set.univ.pi s = s k0 ×ˢ Set.univ.pi fun k : {k // k ≠ k0} => s k := by
      ext y
      obtain ⟨x, rfl⟩ := (sp (G := G) k0).surjective y
      rw [Set.mem_preimage, ContinuousMulEquiv.symm_apply_apply]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, sp_apply_eq_prod, Subtype.forall]
      exact ⟨fun h => ⟨h _, fun k _ => h k⟩, fun h k => by
        by_cases e : k = k0
        · subst e; exact h.1
        · exact h.2 k e⟩
    rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
    congr 1
    exact (Finset.prod_subtype _ (fun x => by simp) fun k => m k (s k)).symm
  rw [this, Measure.map_map mf ms]
  simp
theorem Op_congr {H K : Type} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K] [MeasurableSpace K] [LG K]
    (π : UnitaryContinuousRep H) {j j' : K →* H} {c : Continuous j} {c' : Continuous j'} (h : j = j') (μ : Measure K) (a : K → ℂ) :
    Op (π.comp j c) μ a = Op (π.comp j' c') μ a := by subst h; rfl
theorem comm_Q (π : UnitaryContinuousRep (∀ k, G k)) (f : ∀ k, G k → ℂ) (c : ∀ k, Continuous (MonoidHom.mulSingle G k))
    (hf : ∀ k, Integrable (f k) (m k)) : (↑(Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun (Commute (S := π.E →L[ℂ] π.E)) fun k =>
      Op (π.comp (MonoidHom.mulSingle G k) (c k)) (m k) (f k)) := fun k _ k' _ hne => by
  refine Op_comm (π.comp _ (c k')) (hf k') _ fun g v => ?_
  have h := Op_comm (π.comp _ (c k)) (hf k) (π.L (Pi.mulSingle k' g)) fun g' v => by
    show π.ρ _ (π.ρ _ v) = π.ρ _ (π.ρ _ v)
    rw [← π.mul, ← π.mul]
    congr 2
    exact Pi.mulSingle_commute hne.symm _ _
  exact (DFunLike.congr_fun h.eq v).symm
theorem multiset_noncommProd_congr {M : Type} [Monoid M] {s t : Multiset M} (h : s = t) (c c') :
    s.noncommProd c = t.noncommProd c' := by subst h; rfl
theorem noncommProd_univ_of_isEmpty {M : Type} [Monoid M] [IsEmpty ι] (Q : ι → M) (h) : Finset.noncommProd Finset.univ Q h = 1 := by
  have : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty
  revert h; rw [this]; intro h; exact Finset.noncommProd_empty _ _
theorem noncommProd_univ_eq_mul_subtype {M : Type} [Monoid M] (Q : ι → M) (k0 : ι) (h) (h') : Finset.noncommProd Finset.univ Q h =
    Q k0 * Finset.noncommProd (Finset.univ : Finset {k // k ≠ k0}) (fun k => Q k.1) h' := by
  rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ k0) Q h]
  congr 1
  have e : (Finset.univ.erase k0).val.map Q = (Finset.univ : Finset {k // k ≠ k0}).val.map fun k => Q k.1 := by
    have : Finset.univ.erase k0 = (Finset.univ : Finset {k // k ≠ k0}).map (Function.Embedding.subtype _) := by
      ext x; simp
    rw [this, Finset.map_val, Multiset.map_map]; rfl
  exact multiset_noncommProd_congr e _ _
end meas
theorem opp_aux (n : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ k, Group (G k)]
    [∀ k, TopologicalSpace (G k)] [∀ k, MeasurableSpace (G k)] [∀ k, LG (G k)] (m : ∀ k, Measure (G k))
    [∀ k, IsTwoSidedHaarMeasure (m k)] (π : UnitaryContinuousRep (∀ k, G k)) (f : ∀ k, G k → ℂ) (c : ∀ k, Continuous (MonoidHom.mulSingle G k)),
    (∀ k, Integrable (f k) (m k)) → Fintype.card ι = n →
    ∀ h : (↑(Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun (Commute (S := π.E →L[ℂ] π.E)) fun k =>
      Op (π.comp (MonoidHom.mulSingle G k) (c k)) (m k) (f k)),
    Op π (Measure.pi m) (fun x => ∏ k, f k (x k)) = Finset.univ.noncommProd _ h := by
  induction n with
  | zero =>
    intro ι _ _ G _ _ _ _ m _ π f c hf hc h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hc
    have F1 : (fun x : ∀ k, G k => ∏ k, f k (x k)) = fun _ => 1 := by simp
    have i : Integrable (fun _ : ∀ k, G k => (1 : ℂ)) (Measure.pi m) := by
      rw [Measure.pi_of_empty m]; exact integrable_const _
    ext v
    rw [F1, Op_eq π i, Measure.pi_of_empty m, integral_dirac]
    have e : (isEmptyElim : ∀ k, G k) = 1 := funext fun k => isEmptyElim k
    simp only [e, one_smul]
    have : (π.ρ 1) v = v := π.one v
    rw [this]
    rw [noncommProd_univ_of_isEmpty]; rfl
  | succ n ih =>
    intro ι _ _ G _ _ _ _ m _ π f c hf hc h
    obtain ⟨k0⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    let F' : (∀ k : {k // k ≠ k0}, G k) → ℂ := fun y => ∏ k, f k.1 (y k)
    have iF : Integrable F' (Measure.pi fun k : {k // k ≠ k0} => m k) :=
      Integrable.fintype_prod_dep (f := fun k : {k // k ≠ k0} => f k.1) fun k => hf k.1
    have eF : (fun x : ∀ k, G k => ∏ k, f k (x k)) = TensorTestFunction.tp (sp k0) (f k0) F' := by
      funext x
      rw [TensorTestFunction.tp, sp_apply_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
      congr 1
      exact Finset.prod_subtype _ (fun x => by simp) fun k => f k (x k)
    rw [eF, TensorTestFunction.integratedOperator_tensorTestFunction (sp k0) (map_measurePi_splitAt m k0) π (hf k0) iF]
    have c' : ∀ k : {k // k ≠ k0}, Continuous (MonoidHom.mulSingle (fun k : {k // k ≠ k0} => G k) k) :=
      fun k => continuous_mulSingle (A := fun k : {k // k ≠ k0} => G k.1) k
    have cm := comm_Q (fun k : {k // k ≠ k0} => m k) (π.comp (TensorTestFunction.j2 (sp k0)) (TensorTestFunction.j2_cont _)) (fun k => f k.1) c'
      fun k => hf k.1
    have e2 := ih {k // k ≠ k0} (fun k => G k) (fun k => m k) (π.comp (TensorTestFunction.j2 (sp k0)) (TensorTestFunction.j2_cont _)) (fun k => f k.1) c'
      (fun k => hf k.1) (by simp [Fintype.card_subtype_compl, hc]) cm
    have h' : (↑(Finset.univ : Finset {k // k ≠ k0}) : Set {k // k ≠ k0}).Pairwise (Function.onFun (Commute (S := π.E →L[ℂ] π.E)) fun k =>
        Op (π.comp (MonoidHom.mulSingle G k.1) (c k.1)) (m k.1) (f k.1)) := fun a _ b _ hab =>
      h (Finset.mem_coe.2 (Finset.mem_univ _)) (Finset.mem_coe.2 (Finset.mem_univ _)) fun e => hab (Subtype.ext e)
    rw [noncommProd_univ_eq_mul_subtype _ k0 h h', e2, Op_congr π (j' := MonoidHom.mulSingle G k0) (c' := c k0) (MonoidHom.ext (j1_sp_eq_mulSingle k0))]
    congr 1
    refine Finset.noncommProd_congr rfl (fun k _ => ?_) _
    exact Op_congr π (j := (TensorTestFunction.j2 (sp k0)).comp (MonoidHom.mulSingle (fun k : {k // k ≠ k0} => G k.1) k)) (j' := MonoidHom.mulSingle G k.1)
      (c := (TensorTestFunction.j2_cont _).comp (c' k)) (c' := c k.1) (MonoidHom.ext (j2_sp_mulSingle (G := G) k0 k)) (m k.1) (f k.1)
theorem _root_.SimpleTraceFormula.opp : TensorOperatorProduct := fun ι _ _ G _ _ _ _ m _ π f c hf =>
  ⟨comm_Q m π f c hf, opp_aux _ ι G m π f c hf rfl _⟩
end SimpleTraceFormula.TensorProductTrace
end
end
section
open scoped Topology InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.TensorProductTrace
open LocalHarmonicAnalysis SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] (π : UnitaryContinuousRep H)
theorem orth_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u v : E} (h : ⟪u, v⟫_ℂ = 0) :
    ‖u‖ ≤ ‖u - v‖ := by
  rcases eq_or_ne u 0 with rfl | h0
  · simp
  have : ‖u‖ * ‖u‖ ≤ ‖u‖ * ‖u - v‖ := by
    have e : ‖⟪u, u - v⟫_ℂ‖ = ‖u‖ * ‖u‖ := by
      rw [inner_sub_right, h, sub_zero, inner_self_eq_norm_sq_to_K]
      simp [sq]
    rw [← e]
    exact norm_inner_le_norm _ _
  exact le_of_mul_le_mul_left this (norm_pos_iff.2 h0)
theorem orth_ci {W : Submodule ℂ π.E} (h : π.IsClosedInvariant W) : π.IsClosedInvariant Wᗮ := ⟨Submodule.isClosed_orthogonal W, fun g x hx => by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro z hz
  have := hx _ (h.2 g⁻¹ z hz)
  rw [← (π.ρ g).inner_map_map, ← π.mul, mul_inv_cancel, π.one] at this
  exact this⟩
theorem inf_ci {W W' : Submodule ℂ π.E} (h : π.IsClosedInvariant W) (h' : π.IsClosedInvariant W') : π.IsClosedInvariant (W ⊓ W') :=
  ⟨by simpa using h.1.inter h'.1, fun g x hx => ⟨h.2 g x hx.1, h'.2 g x hx.2⟩⟩
theorem fin_part (hb : ∀ Z Z', π.IrrSub Z → π.IrrSub Z' → Z ≠ Z' → Z ⟂ Z') (R : π.E →L[ℂ] π.E) (δ : ℝ)
    (hR : IsCompactOperator R) (hδ : 0 < δ) :
    {Z | π.IrrSub Z ∧ ∃ x ∈ Z, x ≠ 0 ∧ R x ∈ Z ∧ δ * ‖x‖ ≤ ‖R x‖}.Finite := by
  by_contra inf
  let e := Set.Infinite.natEmbedding _ inf
  have hx : ∀ n, ∃ a ∈ (e n).1, ‖a‖ ≤ 1 ∧ R a ∈ (e n).1 ∧ δ ≤ ‖R a‖ := fun n => by
    obtain ⟨x, h1, h2, h3, h4⟩ := (e n).2.2
    have p : 0 < ‖x‖ := norm_pos_iff.2 h2
    refine ⟨(‖x‖⁻¹ : ℂ) • x, Submodule.smul_mem _ _ h1, ?_, ?_, ?_⟩
    · rw [norm_smul]; simp [p.ne']
    · rw [map_smul]; exact Submodule.smul_mem _ _ h3
    · rw [map_smul, norm_smul]
      simp only [norm_inv, Complex.norm_real, norm_norm]
      rw [inv_mul_eq_div, le_div_iff₀ p]; exact h4
  choose a a1 a2 a3 a4 using hx
  obtain ⟨l, -, φ, hφ, ht⟩ := (hR.isCompact_closure_image_closedBall 1).tendsto_subseq
    (x := fun n => R (a n)) fun n => subset_closure ⟨a n, by simpa using a2 n, rfl⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (δ / 2) (half_pos hδ)
  have d : dist (R (a (φ N))) (R (a (φ (N + 1)))) < δ := by
    have := dist_triangle_right (R (a (φ N))) (R (a (φ (N + 1)))) l
    have h1 := hN N le_rfl
    have h2 := hN (N + 1) (Nat.le_succ N)
    simp only [Function.comp] at h1 h2
    linarith
  have ne : (e (φ N)).1 ≠ (e (φ (N + 1))).1 := fun h =>
    (hφ (Nat.lt_succ_self N)).ne (e.injective (Subtype.ext h))
  have o := (hb _ _ (e (φ N)).2.1 (e (φ (N + 1))).2.1 ne).inner_eq (a3 _) (a3 _)
  have := orth_le o
  rw [dist_eq_norm] at d
  linarith [a4 (φ N)]
theorem vanish (ha : ∀ Z, π.IsClosedInvariant Z → Z ≠ ⊥ → ∃ Z' ≤ Z, π.IrrSub Z') {W : Submodule ℂ π.E} (hW : π.IsClosedInvariant W)
    (T : π.E →L[ℂ] π.E) (hT : ∀ Z, π.IrrSub Z → Z ≤ W → ∀ x ∈ Z, T x = 0) : ∀ x ∈ W, T x = 0 := by
  let N : Submodule ℂ π.E :=
    { carrier := {x | x ∈ W ∧ ∀ g, T (π.ρ g x) = 0}
      add_mem' := fun a b => ⟨W.add_mem a.1 b.1, fun g => by simp [a.2 g, b.2 g]⟩
      zero_mem' := ⟨W.zero_mem, fun g => by simp⟩
      smul_mem' := fun c x a => ⟨W.smul_mem c a.1, fun g => by simp [a.2 g]⟩ }
  have hN : π.IsClosedInvariant N := by
    refine ⟨?_, fun g x hx => ⟨hW.2 g x hx.1, fun g' => by rw [← π.mul]; exact hx.2 _⟩⟩
    have : (N : Set π.E) = (W : Set π.E) ∩ ⋂ g, {x | T (π.ρ g x) = 0} := by
      ext x; simp [N]
    rw [this]
    exact hW.1.inter (isClosed_iInter fun g => isClosed_eq (T.continuous.comp (π.ρ g).continuous) continuous_const)
  have hP : W ⊓ Nᗮ = ⊥ := by
    by_contra ne
    obtain ⟨Z, hZ, hi⟩ := ha _ (inf_ci π hW (orth_ci π hN)) ne
    refine hi.2.1 ((Submodule.eq_bot_iff _).2 fun z hz => ?_)
    have zN : z ∈ N := ⟨(hZ hz).1, fun g => hT Z hi (hZ.trans inf_le_left) _ (hi.1.2 g z hz)⟩
    exact (Submodule.mem_bot ℂ).1 (N.inf_orthogonal_eq_bot.le ⟨zN, (hZ hz).2⟩)
  intro x hx
  haveI : CompleteSpace N := hN.1.completeSpace_coe
  obtain ⟨n, hn, r, hr, rfl⟩ := N.exists_add_mem_mem_orthogonal x
  have r0 : r = 0 := by
    have : r ∈ W ⊓ Nᗮ := ⟨by simpa using W.sub_mem hx hn.1, hr⟩
    rwa [hP, Submodule.mem_bot] at this
  subst r0
  simpa [π.one] using hn.2 1
theorem idem {Z : Submodule ℂ π.E} {p : π.E →L[ℂ] π.E} (h : ∀ x, p x ∈ Z ∧ x - p x ∈ Zᗮ) : p * p = p := by
  ext x
  have a := (h (p x)).2
  have b : p x - p (p x) ∈ Z := Z.sub_mem (h x).1 (h _).1
  have := (Submodule.mem_bot ℂ).1 (Z.inf_orthogonal_eq_bot.le ⟨b, a⟩)
  exact (sub_eq_zero.1 this).symm
theorem _root_.SimpleTraceFormula.exp : CompactOperatorTraceExpansion := by
  intro H _ _ _ π ha hb
  refine ⟨fun R δ hR hδ => fin_part π hb R δ hR hδ, ?_⟩
  intro T c s p hT hp hv
  obtain ⟨uq, ln, cy, -⟩ := traceCalculus_holds π.E
  let W : Submodule ℂ π.E := ⨅ Z ∈ s, Zᗮ
  have memW : ∀ x, x ∈ W ↔ ∀ Z ∈ s, x ∈ Zᗮ := fun x => by simp [W]
  have hW : π.IsClosedInvariant W := by
    refine ⟨?_, fun g x hx => (memW _).2 fun Z hZ => (orth_ci π (hp Z hZ).1.1).2 g x ((memW x).1 hx Z hZ)⟩
    have : (W : Set π.E) = ⋂ Z ∈ s, (Zᗮ : Set π.E) := by ext x; simp [memW]
    rw [this]
    exact isClosed_biInter fun Z _ => Submodule.isClosed_orthogonal Z
  have hvW := vanish π ha hW T fun Z hZ hZW x hx => hv Z hZ (fun hs => hZ.2.1 ((Submodule.eq_bot_iff _).2 fun z hz =>
    (Submodule.mem_bot ℂ).1 (Z.inf_orthogonal_eq_bot.le ⟨hz, (memW z).1 (hZW hz) Z hs⟩))) x hx
  have dec : ∀ x, T x = ∑ Z ∈ s, T (p Z x) := fun x => by
    have : x - ∑ Z ∈ s, p Z x ∈ W := (memW _).2 fun Z₀ h₀ => by
      rw [← Finset.add_sum_erase s _ h₀, ← sub_sub]
      refine Submodule.sub_mem _ ((hp Z₀ h₀).2 x).2 (Submodule.sum_mem _ fun Z hZ => ?_)
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hZ
      exact hb Z Z₀ (hp Z h2).1 (hp Z₀ h₀).1 h1 ((hp Z h2).2 x).1
    have := hvW _ this
    rw [map_sub, map_sum, sub_eq_zero] at this
    exact this
  have ex : ∀ Z ∈ s, ∃ t, HasTr (T * p Z) t ∧ HasTr (p Z * T * p Z) t := fun Z hZ => by
    obtain ⟨t, -, h2⟩ := cy T (p Z) c hT
    obtain ⟨t', h3, h4⟩ := cy _ (p Z) t h2
    rw [mul_assoc, idem π (hp Z hZ).2] at h4
    rw [← mul_assoc] at h3
    exact ⟨t, h2, uq _ _ _ h4 h2 ▸ h3⟩
  choose! t t1 t2 using ex
  have h0 : HasTr (0 : π.E →L[ℂ] π.E) 0 := by simpa using ln T T c c (-1) hT hT
  have hs : ∀ s' ⊆ s, HasTr (∑ Z ∈ s', T * p Z) (∑ Z ∈ s', t Z) := fun s' => by
    induction s' using Finset.induction_on with
    | empty => exact fun _ => by simpa using h0
    | insert a s' ha' ih =>
      intro hs'
      rw [Finset.sum_insert ha', Finset.sum_insert ha']
      simpa using ln _ _ _ _ 1 (t1 a (hs' (Finset.mem_insert_self _ _))) (ih fun x hx => hs' (Finset.mem_insert_of_mem hx))
  refine ⟨t, t2, uq T _ _ hT ?_⟩
  have : T = ∑ Z ∈ s, T * p Z := by
    ext x
    rw [dec x, ContinuousLinearMap.sum_apply]; rfl
  rw [this]
  exact hs s subset_rfl
end SimpleTraceFormula.TensorProductTrace
end
end
section
open scoped Topology InnerProductSpace ComplexConjugate
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsIdentity
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N SimpleTraceFormula.Sep SimpleTraceFormulaKernel TensorTestFunction
section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m : Measure G} [IsTwoSidedHaarMeasure m]
theorem tr_op (π : UnitaryContinuousRep G) {T : π.E →L[ℂ] π.E} (h : ∀ g, HasTr (π.L g * T) 0) {a : G → ℂ} (ia : Integrable a m) :
    HasTr (Op π m a * T) 0 := by
  obtain ⟨u, w, r, -⟩ := rep_of (show HasTr T 0 by
    have := h 1; rwa [show π.L 1 = 1 from ContinuousLinearMap.ext π.one, one_mul] at this)
  refine (r.left (Op π m a)).tr ?_
  have := hasSum_integral_of_dominated_convergence (μ := m) (F := fun i g => a g * ⟪w i, π.L g (u i)⟫_ℂ)
    (f := fun _ => (0 : ℂ)) (fun i g => ‖a g‖ * (‖w i‖ * ‖u i‖))
    (fun i => ia.1.mul (continuous_const.inner (π.cont _)).aestronglyMeasurable)
    (fun i => .of_forall fun g => by
      rw [norm_mul]; gcongr
      exact (norm_inner_le_norm _ _).trans (by rw [π.L_apply, LinearIsometryEquiv.norm_map]))
    (.of_forall fun g => r.nn.mul_left _) (by simp only [tsum_mul_left]; exact ia.norm.mul_const _)
    (.of_forall fun g => by simpa using (rep_hs r (h g)).mul_left (a g))
  simp only [integral_zero] at this
  refine (congrArg (HasSum · 0) (funext fun i => ?_)).mp this
  rw [Op_eq π ia, ← integral_inner (π.op_int ia _)]
  simp only [inner_smul_right, π.L_apply]
theorem op_zero (π : UnitaryContinuousRep G) {a : G → ℂ} (ia : Integrable a m) (h : ∀ g, HasTr (π.L g * Op π m a) 0) : Op π m a = 0 := by
  have := tr_op π h (adj_int ia)
  rw [Op_adj π ia] at this
  exact (pos this).2.2 rfl
theorem hom_op (X : URep G) (π : UnitaryContinuousRep G) {a : G → ℂ} (ia : Integrable a m) (j : BoundedIntertwiners X π (MonoidHom.id G)) :
    Op π m a ∘L j.1 = j.1 ∘L Op (ur X) m a := by
  ext u
  simp only [ContinuousLinearMap.comp_apply]
  rw [Op_eq π ia, Op_eq (ur X) ia, ← j.1.integral_comp_comm ((ur X).op_int ia u)]
  exact integral_congr_ae (.of_forall fun g => by simp only [map_smul]; rw [j.2 g u]; rfl)
theorem cmp (X : URep G) (π π' : UnitaryContinuousRep G) {A : π.E →L[ℂ] π.E} {A' : π'.E →L[ℂ] π'.E} (hA : ∀ g, Commute A (π.L g))
    (hA' : ∀ g, Commute A' (π'.L g)) {h : G → ℂ} (ih : Integrable h m) (h0 : Op (ur X) m h ≠ 0)
    (tr : ∀ g, ∃ t, HasTr (π.L g * Op π m h * A) t ∧ HasTr (π'.L g * Op π' m h * A') t)
    [FiniteDimensional ℂ (LinearMap.range (onM X π A hA))] [FiniteDimensional ℂ (LinearMap.range (onM X π' A' hA'))] :
    finiteRankTrace₃ (onM X π A hA) = finiteRankTrace₃ (onM X π' A' hA') := by
  choose t ht using tr
  have L : ∀ (π : UnitaryContinuousRep G) a b, π.L (a * b) = π.L a * π.L b := fun π a b => ContinuousLinearMap.ext (π.mul a b)
  have k : ∀ g, ∃ c, HasTr (IsotypicProjection₂ X π * (π.L g * Op π m h * A)) c ∧ HasTr (IsotypicProjection₂ X π' * (π'.L g * Op π' m h * A')) c :=
    fun g => exists_common_trace_isotypicProj_mul X π π' _ _ (fun a => t (a * g)) fun a => by
      simpa only [L, mul_assoc] using ht (a * g)
  have R : ∀ (π : UnitaryContinuousRep G) g (j : BoundedIntertwiners X π (MonoidHom.id G)),
      (π.L g * Op π m h) ∘L j.1 = j.1 ∘L ((ur X).L g * Op (ur X) m h) := fun π g j => by
    ext u
    have := congrArg (fun T : X.E →L[ℂ] π.E => T u) (hom_op X π ih j)
    simp only [ContinuousLinearMap.comp_apply] at this
    show π.ρ g (Op π m h (j.1 u)) = j.1 (X.ρ g _)
    rw [this, j.2]; rfl
  by_contra ne
  refine h0 (op_zero (ur X) ih fun g => ?_)
  obtain ⟨c, c1, c2⟩ := k g
  have a1 := trace_isotypic_cases_multiplicityOperator X A _ hA _ (R π g) c c1
  have a2 := trace_isotypic_cases_multiplicityOperator X A' _ hA' _ (R π' g) c c2
  have : ∃ s, HasTr ((ur X).L g * Op (ur X) m h) s := by
    by_cases z : onM X π A hA = 0
    · exact a2.2.1 fun z' => ne (by rw [z, z', SmoothConvolutionOperator.finiteRankTrace_zero, SmoothConvolutionOperator.finiteRankTrace_zero])
    · exact a1.2.1 z
  obtain ⟨s, hs⟩ := this
  have : s = 0 := by
    by_contra n
    exact ne (mul_left_cancel₀ n ((a1.2.2 s hs).symm.trans (a2.2.2 s hs)))
  exact this ▸ hs
end
section
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] {Γ : Subgroup H} [Countable Γ]
  {μ : Measure H} [IsTwoSidedHaarMeasure μ] {D : Set H} {𝒩 : Set (Subgroup H)} (hD : IsFundamentalDomain Γ D μ)
theorem untwisted_trace_formula (fin : μ D < ⊤) (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {φ} (h : Adm 𝒩 hD φ) :
    HasTr (Op (LC 𝒩 hD) μ φ) (∫ x in D, AutomorphicKernel Γ φ x x ∂μ) := by
  obtain ⟨I, hI, k⟩ := twistedKernelTraceFormula_of_traceCalculus traceCalculus_holds H Γ μ D 𝒩 hD fin disc (.refl H) ⟨Measure.map_id, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  have : (I.toContinuousLinearEquiv : (LC 𝒩 hD).E →L[ℂ] (LC 𝒩 hD).E) = 1 := ContinuousLinearMap.ext fun v =>
    (denseRange_jH (cuspidalL2Space_closed_invariant hD)).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun f => hI.fn f f rfl
  have a := (k φ h).2.2
  rwa [this, one_mul] at a
variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G'] [TopologicalSpace G']
  [MeasurableSpace G'] [LG G'] (e : H ≃ₜ* G × G') {m : Measure G} [IsTwoSidedHaarMeasure m] {m' : Measure G'} [IsTwoSidedHaarMeasure m']
theorem comm12 (π : UnitaryContinuousRep H) {f : G' → ℂ} (jf : Integrable f m') (g) :
    Commute (Op (π.comp (j2 e) (j2_cont e)) m' f) ((π.comp (j1 e) (j1_cont e)).L g) := by
  ext v
  show Op (π.comp (j2 e) (j2_cont e)) m' f (π.ρ (j1 e g) v) = π.L (j1 e g) (Op (π.comp (j2 e) (j2_cont e)) m' f v)
  rw [Op_eq _ jf, Op_eq _ jf, ← (π.L _).integral_comp_comm ((π.comp (j2 e) (j2_cont e)).op_int jf v)]
  refine integral_congr_ae (.of_forall fun b => ?_)
  show f b • π.ρ (j2 e b) (π.ρ _ v) = π.L _ (f b • π.ρ (j2 e b) v)
  rw [map_smul, π.L_apply, ← π.mul, ← π.mul, (generates_factorInclusions e).comm]
theorem side (hm : μ.map e = m.prod m') (fin : μ D < ⊤) (disc : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
    {h f} (ih : Integrable h m) (jf : Integrable f m') (g) (a : Adm 𝒩 hD (tp e (fun y => h (g⁻¹ * y)) f)) :
    HasTr (((LC 𝒩 hD).comp (j1 e) (j1_cont e)).L g * Op ((LC 𝒩 hD).comp (j1 e) (j1_cont e)) m h *
      Op ((LC 𝒩 hD).comp (j2 e) (j2_cont e)) m' f) (∫ x in D, AutomorphicKernel Γ (tp e (fun y => h (g⁻¹ * y)) f) x x ∂μ) := by
  rw [← Op_left _ ih, ← integratedOperator_tensorTestFunction e hm _ (ih.comp_mul_left _) jf]
  exact untwisted_trace_formula hD fin disc a
end
end SimpleTraceFormula.JacquetLanglandsIdentity
end
end
