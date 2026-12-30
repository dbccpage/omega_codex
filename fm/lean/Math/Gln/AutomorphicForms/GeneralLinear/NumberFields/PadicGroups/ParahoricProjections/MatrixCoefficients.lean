import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.HilbertSpaceLimit
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.CuspidalClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff InnerProductSpace

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top Base Loc
open RamanujanBound.Change.Spectral (L2 Rep right cusp)
namespace Op
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

lemma ex_rep {φ : G k m → ℂ} (h : Arcs.Aut φ) (h2 : Arcs.n2 φ < ⊤) : ∃ w : L2 m k, Rep w φ :=
  RamanujanBound.Change.Spectral.exists_rep h2 h.2
lemma mem_cusp {φ : G k m → ℂ} {w : L2 m k} (hw : Rep w φ) (h : Grand.Cusp.IsCusp φ) : w ∈ cusp m k := by
  refine hw.mem_cusp.2 fun j κ h0 hj hκ => ?_
  rw [RamanujanBound.Change.Spectral.constant_conv hκ h.continuous, show RamanujanBound.Change.Spectral.constant j φ = fun _ => 0 from funext fun g => h.cuspidal j h0 hj g]
  simp [RamanujanBound.Cusp.Bounded.conv]

def coef (u w : L2 m k) (g : G k m) : ℂ := ⟪u, right g w⟫_ℂ
def tr (μ : G k m →₀ ℂ) : L2 m k →L[ℂ] L2 m k := μ.sum fun y c => c • right y
lemma tr_apply (μ : G k m →₀ ℂ) (w : L2 m k) : tr μ w = μ.sum fun y c => c • right y w := by simp [tr, Finsupp.sum]
lemma coef_right (u w : L2 m k) (g y : G k m) : coef u (right y w) g = coef u w (g * y) := by rw [coef, coef, map_mul]; rfl
lemma coef_tr (μ : G k m →₀ ℂ) (u w : L2 m k) : coef u (tr μ w) = act μ (coef u w) := funext fun g => by
  simp only [act, ← coef_right]
  simp [coef, tr_apply, Finsupp.sum]
lemma coef_one (u w : L2 m k) : coef u w 1 = ⟪u, w⟫_ℂ := by rw [coef, map_one]; rfl
lemma coef_zero (u : L2 m k) : coef u 0 = 0 := funext fun g => by simp [coef]
lemma coef_smul (c : ℂ) (u w : L2 m k) : coef u (c • w) = c • coef u w := funext fun g => by simp [coef]
lemma coef_ext {w y : L2 m k} (h : ∀ u, coef u w = coef u y) : w = y := ext_inner_left ℂ fun u => by rw [← coef_one, h, coef_one]
lemma coef_fix {u : L2 m k} {g : G k m} (h : right g⁻¹ u = u) (w : L2 m k) : coef u w g = ⟪u, w⟫_ℂ := by
  rw [coef, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, RamanujanBound.Change.Spectral.unitary_right g, h]
lemma rep_tr {φ : G k m → ℂ} {w : L2 m k} (hw : Rep w φ) (μ : G k m →₀ ℂ) : Rep (tr μ w) (act μ φ) := by
  rw [tr_apply]; exact RamanujanBound.Change.Spectral.rep_sum _ fun y => (hw.right y).smul _
lemma tr_cusp (μ : G k m →₀ ℂ) {w : L2 m k} (h : w ∈ cusp m k) : tr μ w ∈ cusp m k := by
  rw [tr_apply]; exact sum_mem fun y _ => Submodule.smul_mem _ _ ((RamanujanBound.Change.Spectral.stable_cusp (U := .univ)).1 _ (.inl trivial) _ h)
lemma boundedContinuous_sub_act {φ : G k m → ℂ} (h : Arcs.Bc φ) (μ : G k m →₀ ℂ) : Arcs.Bc (φ - act μ φ) := by
  obtain ⟨c, C, b⟩ := h
  refine ⟨c.sub (continuous_finsetSum _ fun y _ => continuous_const.mul (c.comp (continuous_mul_const y))), C + ∑ y ∈ μ.support, ‖μ y‖ * C, fun g => ?_⟩
  exact norm_sub_le_of_le (b g) (norm_sum_le_of_le _ fun y _ => norm_mul_le_of_le le_rfl (b _))

variable [AdeleTopologyProperties k] {M : (Ad k)ˣ} {R : Set (G k m →₀ ℂ)}
variable (M R) in
def MatrixCoefficientCondition (φ : G k m → ℂ) : Prop := Lev Set.univ M φ ∧ ∀ μ ∈ R, act μ φ = 0
lemma isCuspidalLevelRelationVector_iff {w : L2 m k} : IsCuspidalLevelRelationVector M R w ↔ w ∈ cusp m k ∧ ∀ u, MatrixCoefficientCondition M R (coef u w) := by
  refine and_congr_right' ⟨fun h u => ⟨fun y g e => by rw [← coef_right, h.1 y e], fun μ e => by rw [← coef_tr, tr_apply, h.2 μ e, coef_zero]⟩,
    fun h => ⟨fun y e => coef_ext fun u => funext fun g => by rw [coef_right, (h u).1 y g e], fun μ e => coef_ext fun u => ?_⟩⟩
  rw [← tr_apply, coef_tr, (h u).2 μ e, coef_zero]
lemma isCuspidalLevelRelationVector_of_rep {φ : G k m → ℂ} {w : L2 m k} (hw : Rep w φ) (hc : w ∈ cusp m k) (h : MatrixCoefficientCondition M R φ) : IsCuspidalLevelRelationVector M R w :=
  ⟨hc, fun y e => ((hw.right y).congr fun g => h.1 y g e).ext hw, fun μ e => by
    rw [← tr_apply]; exact (h.2 μ e ▸ rep_tr hw μ).ext RamanujanBound.Change.Spectral.rep_zero⟩
variable (M R) in
def sp : Submodule ℂ (L2 m k) where
  carrier := {w | IsCuspidalLevelRelationVector M R w}
  add_mem' a b := ⟨add_mem a.1 b.1, fun y e => by rw [map_add, a.2.1 y e, b.2.1 y e], fun μ e => by
    rw [← tr_apply, map_add, tr_apply, tr_apply, a.2.2 μ e, b.2.2 μ e, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun y _ => map_zero _, fun μ _ => by rw [← tr_apply, map_zero]⟩
  smul_mem' c w a := ⟨Submodule.smul_mem _ _ a.1, fun y e => by rw [map_smul, a.2.1 y e], fun μ e => by
    rw [← tr_apply, map_smul, tr_apply, a.2.2 μ e, smul_zero]⟩
lemma complete : CompleteSpace (sp M R) := by
  refine IsClosed.completeSpace_coe (s := {w | IsCuspidalLevelRelationVector M R w}) (hs := ?_)
  simp only [IsCuspidalLevelRelationVector, ← tr_apply, Set.ofPred_and, Set.ofPred_forall]
  exact RamanujanBound.Change.Spectral.isClosed_cusp.inter ((isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_eq (right y).continuous continuous_id).inter
    (isClosed_iInter fun μ => isClosed_iInter fun _ => isClosed_eq (tr μ).continuous continuous_const))

lemma ex_cyc {v : Pl k} (B : IwahoriBraidRelations v m) {ε : ℝ} (hε : ε ^ 2 = q v / (q v + 1) ^ 2) (h1 : ∀ φ, MatrixCoefficientCondition M R φ → Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v m) φ)
    (h2 : ∀ φ i, MatrixCoefficientCondition M R φ → MatrixCoefficientCondition M R (eP v (finitePlaceEmbedding v) i φ)) : ∃ e : Fin m → Module.End ℂ (sp M R), Cyc ε e ∧
    (∀ i u w, coef u (e i w).1 = eP v (finitePlaceEmbedding v) i (coef u w.1)) ∧ ∀ i w φ, Rep w.1 φ → Rep (e i w).1 (eP v (finitePlaceEmbedding v) i φ) := by
  choose μ hs hμ using B.fin
  have O (w : sp M R) (u) := (isCuspidalLevelRelationVector_iff.1 w.2).2 u
  let e (i) : Module.End ℂ (sp M R) := (tr ((μ i).mapDomain (finitePlaceEmbedding v))).toLinearMap.restrict fun w hw =>
    isCuspidalLevelRelationVector_iff.2 ⟨tr_cusp _ hw.1, fun u => by
      rw [ContinuousLinearMap.coe_coe, coef_tr, ← hμ]; exact h2 _ i (O ⟨w, hw⟩ u)⟩
  have c i u w : coef u (e i w).1 = eP v (finitePlaceEmbedding v) i (coef u w.1) := by rw [hμ]; exact coef_tr ..
  have r (w : sp M R) (u) := rel (finitePlaceEmbedding v) B (h1 _ (O w u))
  have s i u w : ⟪e i u, e i w⟫_ℂ = ⟪e i u, w⟫_ℂ := by
    obtain ⟨J, hJ⟩ := (B.grp.2.2 i).2
    have := congrFun (eP_one_eq_one (finitePlaceEmbedding v) B i) (1 : G k m)
    rw [Submodule.coe_inner, Submodule.coe_inner, ← coef_one, c, hμ, act_eq (F' := 1) (g' := 1) (c := ⟪(e i u).1, w.1⟫_ℂ), ← hμ, this]
    · exact mul_one _
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    have hx' : x⁻¹ ∈ para v i := by have := hs i hx; rw [← hJ] at this ⊢; exact J.inv_mem this
    rw [one_mul, coef_fix (coef_ext fun z => funext fun g => by rw [coef_right, c, ← map_inv, (r u z i).1 _ hx'])]
    exact (mul_one _).symm
  refine ⟨e, ⟨fun i => ⟨fun u w => ?_, LinearMap.ext fun w => Subtype.ext (coef_ext fun u => ?_)⟩, fun i j => ?_⟩, c, fun i w φ h => by rw [hμ]; exact rep_tr h _⟩
  · rw [← s, ← inner_conj_symm u, ← s i w u, inner_conj_symm]
  · rw [Module.End.mul_apply, c, c]; exact (r w u i).2.1
  · split_ifs with d
    · refine fun w z => Subtype.ext (coef_ext fun u => ?_)
      have := (r w u i).2.2 j
      rw [ite_eq_left d] at this
      rw [Submodule.coe_smul, coef_smul, c, c, c, this (by rw [← c, z]; exact coef_zero u), ← hε]
      funext g; simp
    · refine LinearMap.ext fun w => Subtype.ext (coef_ext fun u => ?_)
      have := (r w u i).2.2 j
      rw [ite_eq_right d] at this
      rw [Module.End.mul_apply, Module.End.mul_apply, c, c, c, c, this]

omit [AdeleTopologyProperties k] in
lemma eP_comm_of_ne {v w : Pl k} (B : IwahoriBraidRelations v m) (B' : IwahoriBraidRelations w m) (h : v ≠ w) (i j) (φ : G k m → ℂ) :
    eP v (finitePlaceEmbedding v) i (eP w (finitePlaceEmbedding w) j φ) = eP w (finitePlaceEmbedding w) j (eP v (finitePlaceEmbedding v) i φ) := by
  obtain ⟨a, -, ha⟩ := B.fin i
  obtain ⟨b, -, hb⟩ := B'.fin j
  funext g
  simp only [ha, hb, act_mapDomain₂, Finsupp.mul_sum]
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun y _ => Finsupp.sum_congr fun x _ => ?_
  rw [mul_left_comm, mul_assoc g, mul_assoc g, (comm_jFin (((adelicAnalysis_aux_three_holds k m).jF w y).2.2 v h) x).eq]

theorem ex_lim (he : Even m) (hm : 4 ≤ m) (hb : St_braid k) (D : Data k n) (h1 : ∀ φ, MatrixCoefficientCondition M R φ → ∀ v ∈ D.L, Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v m) φ ∧ ∀ i, MatrixCoefficientCondition M R (eP v (finitePlaceEmbedding v) i φ))
    {φ : G k m → ℂ} {w : L2 m k} (hw : Rep w φ) (hH : IsCuspidalLevelRelationVector M R w) (hφ : Arcs.Bc φ) (ho : D.OddK φ) (t : ℕ) :
    Arcs.Bc (D.LL t φ) ∧ ∃ y z : L2 m k, Rep (y + z) (D.LL t φ) ∧ IsCuspidalLevelRelationVector M R y ∧ IsCuspidalLevelRelationVector M R z ∧ (∀ u, ∀ v ∈ D.L, ∀ i, eP v (finitePlaceEmbedding v) i (coef u y) = 0) ∧ ‖y‖ ≤ ‖w‖ ∧
      ‖z‖ ≤ D.L.card * (2 * m * (D.ℓ : ℝ) ^ (-t / 4 : ℝ) * ‖w‖) := by
  obtain ⟨ε, e0, e8, e2, e4⟩ := eps (l := D.ℓ) (by exact_mod_cast D.big.1)
  have := complete (M := M) (R := R)
  choose! e c1 c2 c3 using fun v (hv : v ∈ D.L) => ex_cyc (M := M) (R := R) (hb v m he hm) (ε := ε) (by rw [(D.big.2.2.2 v hv).1, e2])
    (fun φ o => (h1 φ o v hv).1) fun φ i o => (h1 φ o v hv).2 i
  obtain ⟨y, a1, a2, a3, -⟩ := lim_list he hm e0 e8 e D.L.toList D.L.nodup_toList (fun v hv => c1 v (Finset.mem_toList.1 hv))
    (fun v hv u hu d i j => LinearMap.ext fun x => Subtype.ext (coef_ext fun z => by
      rw [Finset.mem_toList] at hv hu
      rw [Module.End.mul_apply, Module.End.mul_apply, c2 v hv, c2 u hu, c2 u hu, c2 v hv, eP_comm_of_ne (hb v m he hm) (hb u m he hm) d])) ⟨w, hH⟩
    fun v hv i o => Subtype.ext ((ho v (Finset.mem_toList.1 hv) i o ▸ c3 v (Finset.mem_toList.1 hv) i ⟨w, hH⟩ φ hw).ext RamanujanBound.Change.Spectral.rep_zero)
  have key (l : List (Pl k)) (hl : ∀ v ∈ l, v ∈ D.L) : Rep (l.foldr (fun v => Layer.L (e v) t) ⟨w, hH⟩).1 (l.foldr (fun v => lay v (finitePlaceEmbedding v) t) φ) ∧
      Arcs.Bc (l.foldr (fun v => lay v (finitePlaceEmbedding v) t) φ) := by
    induction l with
    | nil => exact ⟨hw, hφ⟩
    | cons v l ih =>
      rw [List.foldr_cons, List.foldr_cons, ← Layer.L_apply]
      refine layers_rel (fun (x : sp M R) ψ => Rep x.1 ψ ∧ Arcs.Bc ψ) (fun i x ψ h => ⟨?_, ?_⟩) (ih fun u c => hl u (by simp [c])) t
      · rw [Submodule.coe_sub, sub_eq_add_neg, ← neg_one_smul ℂ]
        exact (h.1.add ((c3 v (hl v (by simp)) i x ψ h.1).smul (-1))).congr fun g => by simp [sub_eq_add_neg]
      · obtain ⟨a, -, ha⟩ := (hb v m he hm).fin i
        rw [ha]; exact boundedContinuous_sub_act h.2 _
  obtain ⟨k1, k2⟩ := key D.L.toList fun v => Finset.mem_toList.1
  refine ⟨k2, y.1, (D.L.toList.foldr (fun v => Layer.L (e v) t) ⟨w, hH⟩ - y).1, ?_, y.2, Subtype.prop _, fun u v hv i => ?_, a1, (a3 t).trans ?_⟩
  · rw [Submodule.coe_sub, add_sub_cancel]; exact k1
  · rw [← c2 v hv, a2 v (Finset.mem_toList.2 hv)]; exact coef_zero u
  · rw [Finset.length_toList]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (e4 t) (by positivity)) (norm_nonneg _)) (by positivity)

end Op
end GeneralLinearForms.Steinberg
