import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LinearForm
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PadicEmbeddings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Adeles
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.LinearFormBound
open ArtinAllFieldsProofs.Z
open ArtinSoluble.X.Katz (SquareMatrix₂ integralMatricesOff Reads mix cut)

variable {K : Type} [Field K] [NumberField K] {S T : Set (FinitePlaceType K)} {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)}

theorem matrix_ext₂ {y z : SquareMatrix₂ 1 (FiniteAdeles₆ K)} (h : ∀ w, y 0 0 w = z 0 0 w) : y = z := Matrix.ext fun i j => by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact ArtinSoluble.Z.K.Ad.ev_ext h

theorem idem_smul_at (P : Set (FinitePlaceType K)) (y : SquareMatrix₂ 1 (FiniteAdeles₆ K)) (w : FinitePlaceType K) :
    (ArtinSoluble.Z.K.idem P • y) 0 0 w = if w ∈ P then y 0 0 w else 0 := by
  change ArtinSoluble.Z.K.Ad.ev w (ArtinSoluble.Z.K.idem P * y 0 0) = _
  rw [map_mul, ArtinSoluble.Z.K.Ad.ev_idem]
  split_ifs
  · exact one_mul _
  · exact zero_mul _

theorem mix_at (P : Set (FinitePlaceType K)) (y z : SquareMatrix₂ 1 (FiniteAdeles₆ K)) (w : FinitePlaceType K) :
    (mix P y z) 0 0 w = if w ∈ P then y 0 0 w else z 0 0 w := by
  change (ArtinSoluble.Z.K.idem P • y) 0 0 w + (ArtinSoluble.Z.K.idem Pᶜ • z) 0 0 w = _
  rw [idem_smul_at, idem_smul_at]
  by_cases h : w ∈ P <;> simp [h]

theorem reads_iff {x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} {y : SquareMatrix₂ 1 (FiniteAdeles₆ K)} :
    Reads S T x y ↔ ∀ w ∈ S, y 0 0 w = if w ∈ T then x⁻¹.val 0 0 w else x.val 0 0 w := by
  constructor
  · intro h w hw
    have h1 := congrArg (fun m : SquareMatrix₂ 1 (FiniteAdeles₆ K) => m 0 0 w) h
    simpa only [idem_smul_at, if_pos hw, mix_at] using h1
  · intro h
    refine matrix_ext₂ fun w => ?_
    rw [idem_smul_at, idem_smul_at, mix_at]
    split_ifs with hw hT
    · simpa [hT] using h w hw
    · simpa [hT] using h w hw
    · rfl

theorem at_mul (x y : SquareMatrix₂ 1 (FiniteAdeles₆ K)) (w : FinitePlaceType K) : (x * y) 0 0 w = x 0 0 w * y 0 0 w := by
  rw [Matrix.mul_apply, Fin.sum_univ_one]; rfl

theorem at_inv (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (w : FinitePlaceType K) : x.val 0 0 w * x⁻¹.val 0 0 w = 1 := by
  rw [← at_mul, Units.mul_inv]; rfl

theorem inv_at (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (w : FinitePlaceType K) : x⁻¹.val 0 0 w = (x.val 0 0 w)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (at_inv x w)).symm

theorem det_at (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (w : FinitePlaceType K) : (Matrix.GeneralLinearGroup.det x).val w = x.val 0 0 w := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]

theorem cpt_at (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (w : FinitePlaceType K) : (ArtinGalois.Z.cpt w x).val 0 0 = x.val 0 0 w := rfl

theorem valued_le_one_of_mem_integralGLOne {x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} {w : FinitePlaceType K} (h : ArtinGalois.Z.cpt w x ∈ RamanujanSelberg.KO w 1) :
    Valued.v (x.val 0 0 w) ≤ 1 ∧ Valued.v (x⁻¹.val 0 0 w) ≤ 1 := by
  obtain ⟨g, e⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← cpt_at, ← e]
    exact (g.val 0 0).2
  · rw [← cpt_at, map_inv, ← e, ← map_inv]
    exact (g⁻¹.val 0 0).2

theorem valuation_eq_one_of_mem_KO {x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} {w : FinitePlaceType K} (h : ArtinGalois.Z.cpt w x ∈ RamanujanSelberg.KO w 1) : Valued.v (x.val 0 0 w) = 1 := by
  refine le_antisymm (valued_le_one_of_mem_integralGLOne h).1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (x.val 0 0 w * x⁻¹.val 0 0 w) := by rw [at_inv]; exact (map_one _).symm
    _ = Valued.v (x.val 0 0 w) * Valued.v (x⁻¹.val 0 0 w) := map_mul _ _ _
    _ ≤ Valued.v (x.val 0 0 w) * 1 := mul_le_mul_right (valued_le_one_of_mem_integralGLOne h).2 _
    _ = _ := mul_one _

theorem v_le_one {w : FinitePlaceType K} {a : w.adicCompletion K} : Valued.v a ≤ 1 ↔ ‖a‖ ≤ 1 := by
  have h := ArtinSoluble.Z.K.Ad.v_le (z := a) (m := (1 : K))
  rwa [map_one, map_one, norm_one] at h

theorem ints_eq_description : integralMatricesOff (N := 1) S = Set.univ.pi fun _ : Fin 1 => ArtinSoluble.Z.K.box (n := Fin 1) Sᶜ (0 : Fin 1 → FiniteAdeles₆ K) 1 := by
  have e (w : FinitePlaceType K) (x : FiniteAdeles₆ K) : Valued.v (x w - 0) ≤ w.valuation K 1 ↔ ‖x w‖ ≤ 1 := by
    rw [map_one, sub_zero]; exact v_le_one
  exact Set.ext fun y => ⟨fun h i _ j w m => (e _ _).2 (h w m i j), fun h w m i j => (e _ _).1 (h i trivial j w m)⟩

theorem isCompact_integralMatrices₂ : IsCompact (integralMatricesOff (K := K) (N := 1) ∅) := by
  rw [ints_eq_description, Set.compl_empty]
  exact isCompact_univ_pi fun _ => ArtinSoluble.Z.K.Ad.isCompact_box _ _

theorem isOpen_integralMatrices₂ (S : Set (FinitePlaceType K)) : IsOpen (integralMatricesOff (K := K) (N := 1) S) := by
  rw [ints_eq_description]
  exact isOpen_set_pi Set.finite_univ fun _ _ => (ArtinSoluble.Z.K.Ad.isClopen_box _ _ one_ne_zero).2

theorem compact_U (hU : ArtinAllFieldsProofs.Z.X.IsOpenIn U) : IsCompact (U : Set (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) := by
  have k : IsCompact ((Units.embedProduct (SquareMatrix₂ 1 (FiniteAdeles₆ K))) ⁻¹' (integralMatricesOff ∅ ×ˢ (MulOpposite.op '' integralMatricesOff ∅))) :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage (isCompact_integralMatrices₂.prod (isCompact_integralMatrices₂.image MulOpposite.continuous_op))
  refine k.of_isClosed_subset (U.isClosed_of_isOpen hU.1) fun x hx => ⟨fun w _ i j => ?_, x⁻¹.val, fun w _ i j => ?_, rfl⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact v_le_one.1 (valued_le_one_of_mem_integralGLOne (hU.2 x hx w)).1
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact v_le_one.1 (valued_le_one_of_mem_integralGLOne (hU.2 x hx w)).2

theorem isOpen_reads (fin : S.Finite) (hU : ArtinAllFieldsProofs.Z.X.IsOpenIn U) :
    IsOpen {y : SquareMatrix₂ 1 (FiniteAdeles₆ K) | ∃ x : U, Reads S T x.1 y} := by
  refine isOpen_iff_mem_nhds.2 fun y ⟨x, r⟩ => ?_
  have ho : (U : Set (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) ∈ 𝓝 x.1 := hU.1.mem_nhds x.2
  rw [(Units.isEmbedding_embedProduct (M := SquareMatrix₂ 1 (FiniteAdeles₆ K))).isInducing.nhds_eq_comap] at ho
  obtain ⟨W, hW, sub⟩ := mem_comap.1 ho
  let g (z : SquareMatrix₂ 1 (FiniteAdeles₆ K)) (w : FinitePlaceType K) : w.adicCompletion K := if w ∈ T then (z 0 0 w)⁻¹ else z 0 0 w
  let sg (w : FinitePlaceType K) : w.adicCompletion K → FiniteAdeles₆ K := RestrictedProduct.single (fun v : FinitePlaceType K => v.adicCompletionIntegers K) w
  let ext (u : SquareMatrix₂ 1 (FiniteAdeles₆ K)) (f : ∀ w : FinitePlaceType K, w.adicCompletion K) : SquareMatrix₂ 1 (FiniteAdeles₆ K) := Matrix.of fun _ _ =>
    ArtinSoluble.Z.K.idem Sᶜ * u 0 0 + ∑ w ∈ fin.toFinset, sg w (f w)
  have ev_ext (u f) (v : FinitePlaceType K) : (ext u f) 0 0 v = if v ∈ S then f v else u 0 0 v := by
    change ArtinSoluble.Z.K.Ad.ev v (ArtinSoluble.Z.K.idem Sᶜ * u 0 0 + ∑ w ∈ fin.toFinset, sg w (f w)) = _
    rw [map_add, map_mul, map_sum, ArtinSoluble.Z.K.Ad.ev_idem]
    have e (w : FinitePlaceType K) (a : w.adicCompletion K) : ArtinSoluble.Z.K.Ad.ev v (sg w a) = Pi.single (M := fun v : FinitePlaceType K => v.adicCompletion K) w a v := rfl
    by_cases hv : v ∈ S
    · rw [Finset.sum_eq_single v (fun w _ n => by rw [e, Pi.single_eq_of_ne n.symm]) (fun n => absurd (fin.mem_toFinset.2 hv) n), e, Pi.single_eq_same]
      simp [hv]
    · rw [Finset.sum_eq_zero fun w hw => by rw [e, Pi.single_eq_of_ne fun h => hv (by rw [h]; exact fin.mem_toFinset.1 hw)]]
      simp only [Set.mem_compl_iff, hv, not_false_eq_true, if_true, one_mul, add_zero, if_false]; rfl
  have gy : ∀ w ∈ S, g y w = x.1.val 0 0 w := fun w hw => by
    have := reads_iff.1 r w hw
    by_cases h : w ∈ T
    · simp only [g, if_pos h]; rw [this, if_pos h, inv_at, inv_inv]
    · simp only [g, if_neg h]; rw [this, if_neg h]
  have ey : ext x.1.val (g y) = x.1.val := matrix_ext₂ fun v => by
    rw [ev_ext]; split_ifs with hv; exacts [gy v hv, rfl]
  have ey' : ext x.1⁻¹.val (fun w => (g y w)⁻¹) = x.1⁻¹.val := matrix_ext₂ fun v => by
    rw [ev_ext]; split_ifs with hv; exacts [by rw [gy v hv, inv_at], rfl]
  have cz (w : FinitePlaceType K) : Continuous fun z : SquareMatrix₂ 1 (FiniteAdeles₆ K) => z 0 0 w :=
    (ArtinSoluble.Z.K.Ad.continuous_ev w).comp (continuous_id.matrix_elem 0 0)
  have ne : ∀ w ∈ S, y 0 0 w ≠ 0 := fun w hw h0 => by
    have h1 := gy w hw
    have h2 : g y w = 0 := by simp only [g, h0, inv_zero, ite_self]
    have := at_inv x.1 w
    rw [← h1, h2, zero_mul] at this
    exact zero_ne_one this
  have cg : ∀ w ∈ S, ContinuousAt (fun z => g z w) y := fun w hw => by
    simp only [g]; split_ifs
    · exact (cz w).continuousAt.inv₀ (ne w hw)
    · exact (cz w).continuousAt
  have g0 : ∀ w ∈ S, g y w ≠ 0 := fun w hw => by
    simp only [g]; split_ifs
    · exact inv_ne_zero (ne w hw)
    · exact ne w hw
  have cext (u : SquareMatrix₂ 1 (FiniteAdeles₆ K)) (f : SquareMatrix₂ 1 (FiniteAdeles₆ K) → ∀ w : FinitePlaceType K, w.adicCompletion K) (hf : ∀ w ∈ S, ContinuousAt (fun z => f z w) y) :
      ContinuousAt (fun z => ext u (f z)) y := by
    refine continuousAt_pi.2 fun _ => continuousAt_pi.2 fun _ => ?_
    refine continuousAt_const.add (tendsto_finsetSum _ fun w hw => ?_)
    exact (ArtinSoluble.L.Op.AdelicRules.continuous_rsingle (fun v : FinitePlaceType K => v.adicCompletionIntegers K) w).continuousAt.comp (hf w (fin.mem_toFinset.1 hw))
  have t : Tendsto (fun z => (ext x.1.val (g z), MulOpposite.op (ext x.1⁻¹.val fun w => (g z w)⁻¹))) (𝓝 y)
      (𝓝 (Units.embedProduct _ x.1)) := by
    have c : ContinuousAt (fun z => (ext x.1.val (g z), MulOpposite.op (ext x.1⁻¹.val fun w => (g z w)⁻¹))) y :=
      (cext _ g cg).prodMk (MulOpposite.continuous_op.continuousAt.comp (cext _ (fun z w => (g z w)⁻¹) fun w hw => (cg w hw).inv₀ (g0 w hw)))
    unfold ContinuousAt at c
    simp only [ey, ey'] at c
    exact c
  filter_upwards [t hW, fin.eventually_all.2 fun w hw => (cg w hw).eventually_ne (g0 w hw)] with z hz hz0
  have m1 : ext x.1.val (g z) * ext x.1⁻¹.val (fun w => (g z w)⁻¹) = 1 := matrix_ext₂ fun v => by
    rw [at_mul, ev_ext, ev_ext]; split_ifs with hv
    · exact mul_inv_cancel₀ (hz0 v hv)
    · exact at_inv x.1 v
  have m2 : ext x.1⁻¹.val (fun w => (g z w)⁻¹) * ext x.1.val (g z) = 1 := matrix_ext₂ fun v => by
    rw [at_mul, mul_comm, ← at_mul, m1]
  let x' : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 := ⟨_, _, m1, m2⟩
  refine ⟨⟨x', sub (show Units.embedProduct _ x' ∈ W from hz)⟩, reads_iff.2 fun w hw => ?_⟩
  change z 0 0 w = if w ∈ T then (ext x.1⁻¹.val fun w => (g z w)⁻¹) 0 0 w else (ext x.1.val (g z)) 0 0 w
  rw [ev_ext, ev_ext, if_pos hw, if_pos hw]
  split_ifs with h <;> simp [g, h]

end ArtinAllFieldsLemmas.LinearFormBound
