import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.VanishingMoments
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Convergence
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.HolomorphicFamilies
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.AJacB
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0 RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
abbrev Bk (k : RP K → Fin m → ℕ) := {p : RP K × Fin m // 0 < k p.1 p.2}
def vx (k : RP K → Fin m → ℕ) (x : Bk k → ℝ) (w : RP K) (i : Fin m) : ℝ := if h : 0 < k w i then x ⟨(w, i), h⟩ else 0
def nI (k : RP K → Fin m → ℕ) (x : Bk k → ℝ) : ArchimedeanGL₃ K m := (fun w => nS (vx k x w), fun _ => 1)
def BlockLowerUnipotent (k : RP K → Fin m → ℕ) (x : Bk k → ℝ) : ArchimedeanGL₃ K m := ArchimedeanAntidiagonal K m * nI k x * ArchimedeanAntidiagonal K m
theorem bd_lb {k : RP K → Fin m → ℕ} (hk : IsDiscreteSeriesBlockData k) (w : RP K) : HasDisjointPairBlocks (k w) := fun i hi => hk w i hi
def sI {k : RP K → Fin m → ℕ} (hk : IsDiscreteSeriesBlockData k) : ArchimedeanGL₃ K m := (fun w => sM (bd_lb hk w), fun _ => 1)
def chB {k : RP K → Fin m → ℕ} (x : Bk k → ℝ) : ℂ := Complex.exp ((2 * Real.pi * ∑ p, x p : ℝ) * Complex.I)
def BlockIntegral₂ (k : RP K → Fin m → ℕ) (f : ArchimedeanGL₃ K m → ℂ) (h : ArchimedeanGL₃ K m) : ℂ := ∫ x : Bk k → ℝ, f (BlockLowerUnipotent k x * h) * chB x
def rc (k : RP K → Fin m → ℕ) (c : Par K m) : Sg K m := (fun w i => ((cn k c).1 w i).re, fun w i => ((cn k c).2 w i).re)
def ent {n : ℕ} (y : AboveDiagonalIndex₃ n → ℝ) (a : Fin n) : ℝ := sU y (nx a).rev a.rev
def bx (q u : ℝ) : ℝ := if q ≤ u ∧ u ≤ q + 1 then 1 else 0
end UnitaryWhittaker.AJacB
namespace UnitaryWhittaker
open SymplecticTransfer AutomorphicRepresentationsGL AJacB LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac AJac0 RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
def JacquetInnerIntegralDecay : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) e l (k : RP K → Fin m → ℕ) (hk : IsDiscreteSeriesBlockData k),
  (∀ w (i j : Fin m), 0 < k w i → j.val = i.val + 1 → (e w i + e w j + k w i + 1) % 2 = 0) →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ c f, Sect e l (bp k c) f → Blk k f →
    (∀ (x : Bk k → ℝ) g S, (∀ κ, ‖f (kI κ * g)‖ ≤ S) → ‖f (BlockLowerUnipotent k x * g)‖ ≤ C * S * ∏ p : Bk k, wt (k p.1.1 p.1.2) (x p)) ∧
    ∀ M : ℝ, (∀ κ, ‖f (kI κ)‖ ≤ M) → ∀ h, ‖BlockIntegral₂ k f h‖ ≤ C * M * AJac0.ArchimedeanLocalProduct (rc k c) (sI hk * h)
def JacquetOuterIntegralFubini : Prop := ∀ (n : ℕ) (k : Fin n → ℕ) (h : HasDisjointPairBlocks k) (σ : Fin n → ℝ), (∀ i, 0 < k i → σ (nx i) = σ i) →
  (∀ a b : Fin n, a < b → ¬ (0 < k a ∧ b = nx a) → σ b < σ a) → ∃ T : ℝ, 0 ≤ T ∧ ∀ (t : Fin n → ℝ) (ht : ∀ a, t a ≠ 0) (q : Fin n → ℝ),
    Integrable (fun y : AboveDiagonalIndex₃ n → ℝ => (∏ a, if 0 < k a then bx (q a) (ent y a) else 1) * ph σ (sM h * Jn n ℝ * uG y * dg t ht)) ∧
    ∫ y : AboveDiagonalIndex₃ n → ℝ, (∏ a, if 0 < k a then bx (q a) (ent y a) else 1) * ph σ (sM h * Jn n ℝ * uG y * dg t ht) =
      ph (fun a => σ a.rev) (dg t ht) * T
def BlockJacquetIntegralAssembly : Prop := JacquetInnerIntegralDecay → JacquetOuterIntegralFubini → JacquetGindikinKarpelevichOpenCone → BlockJacquetIntegralOfParity
end UnitaryWhittaker
end
end
section
open Matrix MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.JacquetOuterIntegral
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0 UnitaryWhittaker.AJacB
variable {n : ℕ} {k : Fin n → ℕ}
def isB (k : Fin n → ℕ) (p : AboveDiagonalIndex₃ n) : Prop := 0 < k p.1.2.rev ∧ p.1.1 = (nx p.1.2.rev).rev
abbrev BlockPosition (k : Fin n → ℕ) := {p : AboveDiagonalIndex₃ n // isB k p}
abbrev Rb (k : Fin n → ℕ) := {p : AboveDiagonalIndex₃ n // ¬ isB k p}
def jn (x : BlockPosition k → ℝ) (z : Rb k → ℝ) : AboveDiagonalIndex₃ n → ℝ := fun p => if h : isB k p then x ⟨p, h⟩ else z ⟨p, h⟩
theorem jn_blockPosition (x : BlockPosition k → ℝ) (z : Rb k → ℝ) (p : BlockPosition k) : jn x z p.1 = x p := by simp [jn, p.2]
theorem jn_apply_Rb (x : BlockPosition k → ℝ) (z : Rb k → ℝ) (p : Rb k) : jn x z p.1 = z p := by simp [jn, p.2]
def j0 : (Rb k → ℝ) →ₗ[ℝ] (AboveDiagonalIndex₃ n → ℝ) where
  toFun z := jn 0 z
  map_add' x y := funext fun p => by
    simp only [jn, Pi.add_apply]; split_ifs <;> simp
  map_smul' c y := funext fun p => by
    simp only [jn, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
theorem j0_apply (z : Rb k → ℝ) : j0 z = jn 0 z := rfl
def rs : (AboveDiagonalIndex₃ n → ℝ) →ₗ[ℝ] (Rb k → ℝ) where
  toFun y p := y p.1
  map_add' x y := rfl
  map_smul' c y := rfl
theorem restrictToRadical_apply (y : AboveDiagonalIndex₃ n → ℝ) (p : Rb k) : rs y p = y p.1 := rfl
theorem inclusion_restrictToRadical {y : AboveDiagonalIndex₃ n → ℝ} (hy : ∀ p, isB k p → y p = 0) : j0 (k := k) (rs y) = y := funext fun p => by
  by_cases q : isB k p
  · exact (jn_blockPosition (0 : BlockPosition k → ℝ) (rs y) ⟨p, q⟩).trans (hy p q).symm
  · exact jn_apply_Rb 0 (rs y) ⟨p, q⟩
theorem lT_sU_eq_zero_of_isB (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) (y : AboveDiagonalIndex₃ n → ℝ) (p : AboveDiagonalIndex₃ n) (hp : isB k p) :
    lT (sU (BlockRootCoordinates v)) y p = 0 := by
  rw [leftMulStrictUpper_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [sU_Yv_apply_eq_ite h hv]
  split_ifs with e
  · by_cases z : v d.rev = 0
    · simp [z]
    · have t := sup_top hv z
      have e' : nx d.rev = nx p.1.2.rev := by
        have := hp.2
        rw [this] at e
        exact Fin.rev_injective e.symm
      have e2 : d.rev = p.1.2.rev := Fin.ext (by
        have a1 := nx_val_eq_succ h t
        have a2 := nx_val_eq_succ h hp.1
        rw [e'] at a1
        omega)
      have e3 : d = p.1.2 := Fin.rev_injective e2
      rw [e3, St_sU y _ _ le_rfl, mul_zero]
  · simp
def BlockTranslationLinearPart (v : Fin n → ℝ) : (Rb k → ℝ) →ₗ[ℝ] (Rb k → ℝ) := rs ∘ₗ lT (sU (BlockRootCoordinates v)) ∘ₗ j0
def OneAddBlockTranslation (v : Fin n → ℝ) : (Rb k → ℝ) →ₗ[ℝ] (Rb k → ℝ) := 1 + BlockTranslationLinearPart v
theorem Wv_sq_of_sup (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) : (BlockTranslationLinearPart (k := k) v) ^ 2 = 0 := by
  refine LinearMap.ext fun z => ?_
  rw [pow_two, Module.End.mul_apply]
  simp only [BlockTranslationLinearPart, LinearMap.comp_apply]
  rw [inclusion_restrictToRadical (lT_sU_eq_zero_of_isB h hv _), ← leftMulStrictUpper_mul _ (blockTriangular_of_strictUpper (St_sU _)), sq_zero h hv hv]
  ext p
  simp [restrictToRadical_apply, leftMulStrictUpper_apply]
theorem Mv_nil (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) : IsNilpotent (OneAddBlockTranslation (k := k) v - 1) :=
  ⟨2, by rw [OneAddBlockTranslation, add_sub_cancel_left, Wv_sq_of_sup h hv]⟩
theorem Mv_mp (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) : MeasurePreserving (OneAddBlockTranslation (k := k) v) volume volume :=
  unip_mp volume _ (Mv_nil h hv)
theorem lT_uG_eq_add_lT_sU (v : Fin n → ℝ) (y : AboveDiagonalIndex₃ n → ℝ) (p : AboveDiagonalIndex₃ n) : lT (uG (BlockRootCoordinates v)).val y p = y p + lT (sU (BlockRootCoordinates v)) y p := by
  rw [leftMulStrictUpper_apply, leftMulStrictUpper_apply, unitriangularOf_val, add_mul, one_mul, Matrix.add_apply, strictUpper_apply]
theorem nS_mul_uG_jn_zero (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) {x : BlockPosition k → ℝ} (hx : BlockRootCoordinates v = jn x 0) (z : Rb k → ℝ) :
    nS v * uG (jn 0 z) = uG (jn x (OneAddBlockTranslation v z)) := by
  show uG (BlockRootCoordinates v) * uG (jn 0 z) = _
  rw [mul_uG_eq_uG_lT_add_cU (unitriangularOf_unipotent _) (jn 0 z)]
  congr 1
  funext p
  rw [Pi.add_apply, lT_uG_eq_add_lT_sU, cU_uG_eq_self, congrFun hx p]
  by_cases q : isB k p
  · rw [lT_sU_eq_zero_of_isB h hv _ p q, jn_blockPosition 0 _ ⟨p, q⟩, jn_blockPosition x _ ⟨p, q⟩, jn_blockPosition x _ ⟨p, q⟩]; simp
  · rw [jn_apply_Rb 0 _ ⟨p, q⟩, jn_apply_Rb x _ ⟨p, q⟩, jn_apply_Rb x _ ⟨p, q⟩]
    simp [OneAddBlockTranslation, BlockTranslationLinearPart, restrictToRadical_apply, j0_apply]
theorem ph_jn_Mv_eq_ph_jn_zero (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) {x : BlockPosition k → ℝ} (hx : BlockRootCoordinates v = jn x 0) (σ : Fin n → ℝ) (d : G ℝ n) (z : Rb k → ℝ) :
    ph σ (sM h * Jn n ℝ * uG (jn x (OneAddBlockTranslation v z)) * d) = ph σ (sM h * Jn n ℝ * uG (jn 0 z) * d) := by
  have j : Jn n ℝ * Jn n ℝ = 1 := SymplecticTransfer.Jn_mul_self_eq_one
  have s := sM_mul_self h
  rw [← nS_mul_uG_jn_zero h hv hx]
  have : sM h * Jn n ℝ * (nS v * uG (jn 0 z)) * d = nU h v * (sM h * Jn n ℝ * uG (jn 0 z) * d) := by
    calc _ = sM h * (Jn n ℝ * nS v * 1) * 1 * uG (jn 0 z) * d := by group
      _ = sM h * (Jn n ℝ * nS v * (Jn n ℝ * Jn n ℝ)) * 1 * uG (jn 0 z) * d := by rw [j]
      _ = sM h * Lw v * 1 * Jn n ℝ * uG (jn 0 z) * d := by rw [Lw]; group
      _ = sM h * Lw v * (sM h * sM h) * Jn n ℝ * uG (jn 0 z) * d := by rw [s]
      _ = _ := by rw [nU]; group
  rw [this, ph_unipotent_mul _ (uniT_nU h hv)]
end UnitaryWhittaker.JacquetOuterIntegral
end
end
section
open Matrix MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.JacquetOuterIntegral
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0 UnitaryWhittaker.AJacB
variable {n : ℕ} {k : Fin n → ℕ}
theorem rev_nextIndex_lt (h : HasDisjointPairBlocks k) {a : Fin n} (t : 0 < k a) : (nx a).rev < a.rev := Fin.rev_lt_rev.2 (lt_nx_of_pos h t)
def eS (h : HasDisjointPairBlocks k) : {a : Fin n // 0 < k a} ≃ BlockPosition k where
  toFun a := ⟨⟨((nx a.1).rev, a.1.rev), rev_nextIndex_lt h a.2⟩, by simpa [isB] using a.2⟩
  invFun s := ⟨s.1.1.2.rev, s.2.1⟩
  left_inv a := Subtype.ext (by simp)
  right_inv s := Subtype.ext (Subtype.ext (Prod.ext (by simpa using s.2.2.symm) (by simp)))
theorem prod_S (h : HasDisjointPairBlocks k) (c : Fin n → ℝ) : (∏ a, if 0 < k a then c a else 1) = ∏ s : BlockPosition k, c s.1.1.2.rev := by
  rw [← Finset.prod_filter, Finset.prod_subtype (Finset.univ.filter fun a => 0 < k a) (p := fun a => 0 < k a) (by simp)]
  refine Fintype.prod_equiv (eS h) _ _ fun a => ?_
  simp [eS]
theorem ent_S (s : BlockPosition k) (y : AboveDiagonalIndex₃ n → ℝ) : ent y s.1.1.2.rev = y s.1 := by
  unfold AJacB.ent
  rw [Fin.rev_rev, ← s.2.2, strictUpper_apply]
def vj (x : BlockPosition k → ℝ) : Fin n → ℝ := fun a => if 0 < k a then ent (jn x 0) a else 0
theorem sup_vj (x : BlockPosition k → ℝ) : Sup k (vj x) := fun a ha => by simp [vj, ha]
theorem Yv_vj_eq_jn (x : BlockPosition k → ℝ) : BlockRootCoordinates (vj x) = jn x 0 := funext fun p => by
  by_cases q : isB k p
  · rw [BlockRootCoordinates, if_pos q.2, vj, if_pos q.1]
    exact ent_S ⟨p, q⟩ _
  · rw [jn_apply_Rb x 0 ⟨p, q⟩, BlockRootCoordinates]
    split_ifs with e
    · rw [vj, if_neg (fun t => q ⟨t, e⟩)]; rfl
    · rfl
def bw (q : Fin n → ℝ) (y : AboveDiagonalIndex₃ n → ℝ) : ℝ := ∏ a, if 0 < k a then bx (q a) (ent y a) else 1
def BlockPositionProduct₂ (q : Fin n → ℝ) (x : BlockPosition k → ℝ) : ℝ := ∏ s : BlockPosition k, bx (q s.1.1.2.rev) (x s)
theorem bw_jn_eq (h : HasDisjointPairBlocks k) (q : Fin n → ℝ) (x : BlockPosition k → ℝ) (z : Rb k → ℝ) : bw (k := k) q (jn x z) = BlockPositionProduct₂ q x := by
  rw [bw, prod_S h (fun a => bx (q a) (ent (jn x z) a))]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [ent_S, jn_blockPosition]
theorem bx_nonneg₃ (q u : ℝ) : 0 ≤ bx q u := by
  unfold bx; split_ifs <;> norm_num
theorem bx_eq_indicator_const (q : ℝ) : bx q = (Set.Icc q (q + 1)).indicator (fun _ => (1 : ℝ)) := funext fun u => by
  simp [bx, Set.indicator, Set.mem_Icc]
theorem measurable_bx (q : ℝ) : Measurable (bx q) := by
  rw [bx_eq_indicator_const]; exact measurable_const.indicator measurableSet_Icc
theorem integrable_bx (q : ℝ) : Integrable (bx q) := by
  rw [bx_eq_indicator_const]
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
theorem integral_bx (q : ℝ) : ∫ u, bx q u = 1 := by
  rw [bx_eq_indicator_const, integral_indicator measurableSet_Icc, setIntegral_const]
  simp
theorem Bx_nonneg₂ (q : Fin n → ℝ) (x : BlockPosition k → ℝ) : 0 ≤ BlockPositionProduct₂ q x := Finset.prod_nonneg fun s _ => bx_nonneg₃ _ _
theorem measurable_blockPositionProduct (q : Fin n → ℝ) : Measurable (BlockPositionProduct₂ (k := k) q) :=
  Finset.measurable_prod _ fun s _ => (measurable_bx _).comp (measurable_pi_apply s)
theorem integrable_blockPositionProduct (q : Fin n → ℝ) : Integrable (BlockPositionProduct₂ (k := k) q) :=
  Integrable.fintype_prod (f := fun s : BlockPosition k => bx (q s.1.1.2.rev)) (μ := fun _ => volume) fun s => integrable_bx _
theorem integral_Bx (q : Fin n → ℝ) : ∫ x, BlockPositionProduct₂ (k := k) q x = 1 := by
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun s : BlockPosition k => bx (q s.1.1.2.rev)) (μ := fun _ => volume)
  simp only [integral_bx, Finset.prod_const_one] at this
  exact this
theorem continuous_jn : Continuous (fun u : (BlockPosition k → ℝ) × (Rb k → ℝ) => jn u.1 u.2) := continuous_pi fun p => by
  unfold jn
  split_ifs
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd
def jE (k : Fin n → ℕ) : ((BlockPosition k → ℝ) × (Rb k → ℝ)) ≃ᵐ (AboveDiagonalIndex₃ n → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : AboveDiagonalIndex₃ n => ℝ) (isB k)).symm
theorem jE_apply_eq_jn (u : (BlockPosition k → ℝ) × (Rb k → ℝ)) : jE k u = jn u.1 u.2 := rfl
theorem measurePreserving_jE : MeasurePreserving (jE k) (volume.prod volume) volume :=
  (volume_preserving_piEquivPiSubtypeProd (fun _ : AboveDiagonalIndex₃ n => ℝ) (isB k)).symm
section
variable (h : HasDisjointPairBlocks k) (Φ : (AboveDiagonalIndex₃ n → ℝ) → ℝ) (hc : Continuous Φ)
  (hs : ∀ (x : BlockPosition k → ℝ) (z : Rb k → ℝ), Φ (jn x (OneAddBlockTranslation (vj x) z)) = Φ (jn 0 z))
  (hi : Integrable fun z : Rb k → ℝ => Φ (jn 0 z))
include h hc hs
theorem cx (x : BlockPosition k → ℝ) : Continuous fun w : Rb k → ℝ => Φ (jn x w) :=
  hc.comp (continuous_jn.comp (Continuous.prodMk_right x))
theorem integrable_join_of_integrable_join_zero (hi : Integrable fun z : Rb k → ℝ => Φ (jn 0 z)) (x : BlockPosition k → ℝ) : Integrable fun w : Rb k → ℝ => Φ (jn x w) := by
  have m := Mv_mp (k := k) h (sup_vj x)
  refine (m.integrable_comp (cx h Φ hc hs x).aestronglyMeasurable).1 ?_
  have e : (fun w : Rb k → ℝ => Φ (jn x w)) ∘ (OneAddBlockTranslation (vj x)) = fun z => Φ (jn 0 z) := funext (hs x)
  rw [e]; exact hi
theorem vw (x : BlockPosition k → ℝ) : ∫ w : Rb k → ℝ, Φ (jn x w) = ∫ z : Rb k → ℝ, Φ (jn 0 z) := by
  have m := Mv_mp (k := k) h (sup_vj x)
  have e := integral_map (μ := volume) m.measurable.aemeasurable
    (f := fun w : Rb k → ℝ => Φ (jn x w)) (by rw [m.map_eq]; exact (cx h Φ hc hs x).aestronglyMeasurable)
  rw [m.map_eq] at e
  rw [e]
  exact integral_congr_ae (.of_forall (hs x))
end
def fB (q : Fin n → ℝ) (Φ : (AboveDiagonalIndex₃ n → ℝ) → ℝ) (u : (BlockPosition k → ℝ) × (Rb k → ℝ)) : ℝ := BlockPositionProduct₂ q u.1 * Φ (jn u.1 u.2)
theorem blockFunction_eq (h : HasDisjointPairBlocks k) (q : Fin n → ℝ) (Φ : (AboveDiagonalIndex₃ n → ℝ) → ℝ) :
    fB (k := k) q Φ = (fun y => bw (k := k) q y * Φ y) ∘ jE k := funext fun u => by
  simp only [fB, Function.comp, jE_apply_eq_jn, bw_jn_eq h]
theorem measurable_fB (q : Fin n → ℝ) (Φ : (AboveDiagonalIndex₃ n → ℝ) → ℝ) (hc : Continuous Φ) : Measurable (fB (k := k) q Φ) := by
  have m1 : Measurable fun u : (BlockPosition k → ℝ) × (Rb k → ℝ) => BlockPositionProduct₂ (k := k) q u.1 := (measurable_blockPositionProduct q).comp measurable_fst
  have m2 : Measurable fun u : (BlockPosition k → ℝ) × (Rb k → ℝ) => Φ (jn u.1 u.2) := (hc.comp continuous_jn).measurable
  exact m1.mul m2
theorem integral_norm_fB (h : HasDisjointPairBlocks k) (Φ : (AboveDiagonalIndex₃ n → ℝ) → ℝ) (hc : Continuous Φ) (hp : ∀ y, 0 ≤ Φ y)
    (hs : ∀ (x : BlockPosition k → ℝ) (z : Rb k → ℝ), Φ (jn x (OneAddBlockTranslation (vj x) z)) = Φ (jn 0 z)) (q : Fin n → ℝ) (x : BlockPosition k → ℝ) :
    ∫ w : Rb k → ℝ, ‖fB (k := k) q Φ (x, w)‖ = BlockPositionProduct₂ q x * ∫ z : Rb k → ℝ, Φ (jn 0 z) := by
  have : ∀ w : Rb k → ℝ, ‖fB q Φ (x, w)‖ = BlockPositionProduct₂ q x * Φ (jn x w) := fun w =>
    Real.norm_of_nonneg (mul_nonneg (Bx_nonneg₂ _ _) (hp _))
  simp only [this]
  rw [integral_const_mul, vw h Φ hc hs]
theorem integrable_fB (h : HasDisjointPairBlocks k) (Φ : (AboveDiagonalIndex₃ n → ℝ) → ℝ) (hc : Continuous Φ) (hp : ∀ y, 0 ≤ Φ y)
    (hs : ∀ (x : BlockPosition k → ℝ) (z : Rb k → ℝ), Φ (jn x (OneAddBlockTranslation (vj x) z)) = Φ (jn 0 z))
    (hi : Integrable fun z : Rb k → ℝ => Φ (jn 0 z)) (q : Fin n → ℝ) : Integrable (fB (k := k) q Φ) (volume.prod volume) := by
  refine (integrable_prod_iff (measurable_fB q Φ hc).aestronglyMeasurable).2 ⟨.of_forall fun x => ?_, ?_⟩
  · exact (integrable_join_of_integrable_join_zero h Φ hc hs hi x).const_mul (BlockPositionProduct₂ q x)
  · have := (integrable_blockPositionProduct (k := k) q).mul_const (∫ z : Rb k → ℝ, Φ (jn 0 z))
    exact this.congr (.of_forall fun x => (integral_norm_fB h Φ hc hp hs q x).symm)
theorem fubini_along_blocks (h : HasDisjointPairBlocks k) (Φ : (AboveDiagonalIndex₃ n → ℝ) → ℝ) (hc : Continuous Φ) (hp : ∀ y, 0 ≤ Φ y)
    (hs : ∀ (x : BlockPosition k → ℝ) (z : Rb k → ℝ), Φ (jn x (OneAddBlockTranslation (vj x) z)) = Φ (jn 0 z))
    (hi : Integrable fun z : Rb k → ℝ => Φ (jn 0 z)) (q : Fin n → ℝ) :
    Integrable (fun y => bw (k := k) q y * Φ y) ∧ ∫ y, bw (k := k) q y * Φ y = ∫ z : Rb k → ℝ, Φ (jn 0 z) := by
  have fI := integrable_fB h Φ hc hp hs hi q
  refine ⟨?_, ?_⟩
  · rw [blockFunction_eq h] at fI
    exact (measurePreserving_jE.integrable_comp_emb (jE k).measurableEmbedding).1 fI
  · rw [← measurePreserving_jE.integral_comp (jE k).measurableEmbedding]
    have e1 : ∀ u, bw (k := k) q (jE k u) * Φ (jE k u) = fB q Φ u := fun u => congrFun (blockFunction_eq h q Φ).symm u
    simp only [e1]
    rw [integral_prod _ fI]
    have e2 : ∀ x : BlockPosition k → ℝ, ∫ w : Rb k → ℝ, fB q Φ (x, w) = BlockPositionProduct₂ q x * ∫ z : Rb k → ℝ, Φ (jn 0 z) := fun x => by
      simp only [fB]
      rw [integral_const_mul, vw h Φ hc hs]
    simp only [e2]
    rw [integral_mul_const, integral_Bx, one_mul]
end UnitaryWhittaker.JacquetOuterIntegral
end
end
section
open Matrix MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.JacquetOuterIntegral
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0 UnitaryWhittaker.AJacB
variable {n : ℕ} {k : Fin n → ℕ}
theorem isB_iff (p : AboveDiagonalIndex₃ n) : isB k p ↔ 0 < k p.1.2.rev ∧ p.1.1.rev = nx p.1.2.rev :=
  and_congr_right fun _ => ⟨fun e => by rw [e, Fin.rev_rev], fun e => by rw [← e, Fin.rev_rev]⟩
theorem sig_lt (h : HasDisjointPairBlocks k) {σ : Fin n → ℝ} (h1 : ∀ i, 0 < k i → σ (nx i) = σ i)
    (h2 : ∀ a b : Fin n, a < b → ¬ (0 < k a ∧ b = nx a) → σ b < σ a) (a c : Fin n) :
    σ a < σ c ↔ pe k c < pe k a ∧ ¬ (0 < k (pe k c) ∧ pe k a = nx (pe k c)) := by
  constructor
  · intro l
    have ca : c < a := by
      by_contra z
      rcases (not_lt.1 z).lt_or_eq with y | y
      · by_cases b : 0 < k a ∧ c = nx a
        · rw [b.2, h1 a b.1] at l; exact lt_irrefl _ l
        · exact lt_asymm l (h2 a c y b)
      · rw [y] at l; exact lt_irrefl _ l
    have nb : ¬ (0 < k c ∧ a = nx c) := fun b => by
      rw [b.2, h1 c b.1] at l; exact lt_irrefl _ l
    rcases pe_lt_pe_or_swapped_of_lt h ca with r | ⟨i, t, e1, e2⟩
    · refine ⟨r, fun b => ?_⟩
      have ea : a = pe k c := by rw [← pe_involutive h a, b.2, pe_nx_eq_self_of_pos h b.1]
      have e3 : pe k a = c := by rw [ea, pe_involutive h c]
      have t' : 0 < k a := by rw [ea]; exact b.1
      have e4 : c = nx a := by
        have := b.2
        rw [← ea, e3] at this
        exact this
      exact absurd ca (not_lt.2 (e4 ▸ (lt_nx_of_pos h t').le))
    · have ea : a = nx i := by rw [← pe_involutive h a, e1, pe_eq_nx_of_pos t]
      have ec : c = i := by rw [← pe_involutive h c, e2, pe_nx_eq_self_of_pos h t]
      exact absurd ⟨ec ▸ t, ec ▸ ea⟩ nb
  · rintro ⟨l, nb⟩
    rcases pe_lt_pe_or_swapped_of_lt h l with r | ⟨i, t, e1, e2⟩
    · rw [pe_involutive h, pe_involutive h] at r
      refine h2 c a r fun b => ?_
      have e1 : pe k c = a := by rw [pe_eq_nx_of_pos b.1, ← b.2]
      have e2 : pe k a = c := by rw [← e1, pe_involutive h]
      rw [e1, e2] at l
      exact lt_asymm l r
    · rw [pe_involutive h] at e1 e2
      exfalso
      apply nb
      rw [e1, e2, pe_nx_eq_self_of_pos h t, pe_eq_nx_of_pos t]
      exact ⟨t, rfl⟩
def eR (h : HasDisjointPairBlocks k) {σ : Fin n → ℝ} (H : ∀ a c, σ a < σ c ↔ pe k c < pe k a ∧ ¬ (0 < k (pe k c) ∧ pe k a = nx (pe k c))) : Rb k ≃ OppositeRadicalPosition₂ σ where
  toFun p := ⟨(pe k p.1.1.1.rev, pe k p.1.1.2.rev), (H _ _).2 (by
    rw [pe_involutive h, pe_involutive h]
    exact ⟨Fin.rev_lt_rev.2 p.1.2, fun b => p.2 ((isB_iff _).2 b)⟩)⟩
  invFun q := ⟨⟨((pe k q.1.1).rev, (pe k q.1.2).rev), Fin.rev_lt_rev.2 ((H _ _).1 q.2).1⟩, fun b => by
    have := (isB_iff _).1 b
    simp only [Fin.rev_rev] at this
    exact ((H _ _).1 q.2).2 this⟩
  left_inv p := Subtype.ext (Subtype.ext (by simp [pe_involutive h _]))
  right_inv q := Subtype.ext (by simp [pe_involutive h _])
def RadicalConjugatingElement (h : HasDisjointPairBlocks k) : G ℝ n := sM h * Jn n ℝ
theorem Pq_mul_apply (h : HasDisjointPairBlocks k) (A : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) : ((RadicalConjugatingElement h).val * A) a c = A (pe k a).rev c := by
  rw [RadicalConjugatingElement, Units.val_mul, Matrix.mul_assoc, sM_mul_apply_eq_permute_rows, AJac0.J_mul]
theorem mul_Pq_apply (h : HasDisjointPairBlocks k) (A : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) : (A * (RadicalConjugatingElement h).val) a c = A a (pe k c.rev) := by
  rw [RadicalConjugatingElement, Units.val_mul, ← Matrix.mul_assoc, AJac0.mul_J, mul_sM_apply]
theorem Pq_mem_KK (h : HasDisjointPairBlocks k) : RadicalConjugatingElement h ∈ MaximalCompactGL ℝ n := mul_mem (sM_mem_maximalCompact h) J_K
theorem nQ_mul_Pq (h : HasDisjointPairBlocks k) {σ : Fin n → ℝ} (ha : Antitone (nu σ))
    (H : ∀ a c, σ a < σ c ↔ pe k c < pe k a ∧ ¬ (0 < k (pe k c) ∧ pe k a = nx (pe k c))) (Y : OppositeRadicalPosition₂ σ → ℝ) :
    oppositeRadicalElement σ Y * RadicalConjugatingElement h = RadicalConjugatingElement h * uG (jn 0 fun p => Y (eR h H p)) := Units.ext (by
  ext a c
  rw [Units.val_mul, Units.val_mul, mul_Pq_apply, Pq_mul_apply, nQ_val_eq_one_add_nMQ ha, unitriangularOf_val]
  obtain ⟨c, rfl⟩ : ∃ c', c = (pe k c').rev := ⟨pe k c.rev, by rw [pe_involutive h, Fin.rev_rev]⟩
  rw [Fin.rev_rev, pe_involutive h, Matrix.add_apply, Matrix.add_apply]
  congr 1
  · simp only [Matrix.one_apply, Fin.rev_inj, (pe_involutive h).injective.eq_iff]
  · unfold nMQ sU
    by_cases l : σ a < σ c
    · have l' := (H a c).1 l
      have r : (pe k a).rev < (pe k c).rev := Fin.rev_lt_rev.2 l'.1
      have nb : ¬ isB k ⟨((pe k a).rev, (pe k c).rev), r⟩ := fun b => by
        have := (isB_iff _).1 b
        simp only [Fin.rev_rev] at this
        exact l'.2 this
      rw [dif_pos l, dif_pos r]
      refine Eq.trans ?_ (jn_apply_Rb 0 _ ⟨_, nb⟩).symm
      congr 1
      exact Subtype.ext (by simp [eR, pe_involutive h _])
    · rw [dif_neg l]
      split_ifs with r
      · by_cases b : isB k ⟨((pe k a).rev, (pe k c).rev), r⟩
        · exact (jn_blockPosition (0 : BlockPosition k → ℝ) _ ⟨_, b⟩).symm
        · exfalso
          refine l ((H a c).2 ⟨Fin.rev_lt_rev.1 r, fun y => b ((isB_iff _).2 ?_)⟩)
          simpa using y
      · rfl)
theorem int_z (h : HasDisjointPairBlocks k) {σ : Fin n → ℝ} (ha : Antitone (nu σ))
    (H : ∀ a c, σ a < σ c ↔ pe k c < pe k a ∧ ¬ (0 < k (pe k c) ∧ pe k a = nx (pe k c))) :
    Integrable (fun z : Rb k → ℝ => ph σ (RadicalConjugatingElement h * uG (jn 0 z))) (pv volume) := by
  have T : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : OppositeRadicalPosition₂ σ => ℝ) (eR h H)) (pv volume) (pv volume) :=
    measurePreserving_piCongrLeft (fun _ : OppositeRadicalPosition₂ σ => volume) (eR h H)
  have I0 := integrable_ph_nQ (𝕜 := ℝ) volume n σ ha
  have I := (T.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 I0
  refine I.congr (.of_forall fun z => ?_)
  have e : (fun p => (MeasurableEquiv.piCongrLeft (fun _ : OppositeRadicalPosition₂ σ => ℝ) (eR h H)) z (eR h H p)) = z := funext fun p => by
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp only [Function.comp, AJac0.nu]
  conv_rhs => rw [← e, ← nQ_mul_Pq h ha H]
  rw [ph_mul_maximalCompact ext _ _ (Pq_mem_KK h)]
theorem Pq_mul_dg (h : HasDisjointPairBlocks k) (t : Fin n → ℝ) (ht : ∀ a, t a ≠ 0) :
    RadicalConjugatingElement h * dg t ht = dg (fun a => t (pe k a).rev) (fun _ => ht _) * RadicalConjugatingElement h := Units.ext (by
  ext r c
  rw [Units.val_mul, Units.val_mul, mul_Pq_apply, Pq_mul_apply, AJac0.dg_val_eq_diagonal₂, AJac0.dg_val_eq_diagonal₂]
  by_cases q : (pe k r).rev = c
  · subst q
    simp [pe_involutive h _]
  · rw [diagonal_apply_ne _ q, diagonal_apply_ne _ (fun e => q (by rw [e, pe_involutive h, Fin.rev_rev]))])
theorem exp_b (h : HasDisjointPairBlocks k) (x : Fin n → ℝ) (hx : ∀ a, 0 < x a) (σ : Fin n → ℝ) (hσ : ∀ i, 0 < k i → σ (nx i) = σ i) :
    (∏ a, x (pe k a).rev ^ (σ a + (rhoB n a).re)) * (∏ p : Rb k, (x p.1.1.1)⁻¹ * x p.1.1.2)⁻¹ =
      ∏ a, x a ^ (σ a.rev + (rhoB n a).re) := by
  have c := comb 1 σ x hx
  simp only [Nat.cast_one, one_mul, pow_one] at c
  have e := exp_eq h x hx σ hσ
  have d := Fintype.prod_subtype_mul_prod_subtype (isB k) fun p : AboveDiagonalIndex₃ n => (x p.1.1)⁻¹ * x p.1.2
  have s : (∏ a, if 0 < k a then (x (nx a).rev)⁻¹ * x a.rev else 1) = ∏ p : BlockPosition k, (x p.1.1.1)⁻¹ * x p.1.1.2 := by
    rw [UnitaryWhittaker.JacquetOuterIntegral.prod_S h (fun a => (x (nx a).rev)⁻¹ * x a.rev)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Fin.rev_rev, ← p.2.2]
  rw [s] at e
  rw [← d, ← e] at c
  have ps : (∏ p : BlockPosition k, (x p.1.1.1)⁻¹ * x p.1.1.2) ≠ 0 :=
    (Finset.prod_pos fun p _ => mul_pos (inv_pos.2 (hx _)) (hx _)).ne'
  rw [← c, mul_inv, mul_assoc, ← mul_assoc (∏ p : BlockPosition k, (x p.1.1.1)⁻¹ * x p.1.1.2), mul_inv_cancel₀ ps, one_mul]
end UnitaryWhittaker.JacquetOuterIntegral
end
end
section
open Matrix MeasureTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.JacquetOuterIntegral
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0 UnitaryWhittaker.AJacB
variable {n : ℕ} {k : Fin n → ℕ}
theorem tor_b (h : HasDisjointPairBlocks k) {σ : Fin n → ℝ} (h1 : ∀ i, 0 < k i → σ (nx i) = σ i) (ha : Antitone (AJac0.nu σ))
    (H : ∀ a c, σ a < σ c ↔ pe k c < pe k a ∧ ¬ (0 < k (pe k c) ∧ pe k a = nx (pe k c))) (t : Fin n → ℝ) (ht : ∀ a, t a ≠ 0) :
    Integrable (fun z : Rb k → ℝ => ph σ (RadicalConjugatingElement h * uG (jn 0 z) * AJac0.dg t ht)) ∧
      ∫ z : Rb k → ℝ, ph σ (RadicalConjugatingElement h * uG (jn 0 z) * AJac0.dg t ht) =
        ph (fun a => σ a.rev) (AJac0.dg t ht) * ∫ z : Rb k → ℝ, ph σ (RadicalConjugatingElement h * uG (jn 0 z)) := by
  let c : Rb k → ℝ := fun p => (t p.1.1.1)⁻¹ * t p.1.1.2
  have hc : ∀ p, c p ≠ 0 := fun p => mul_ne_zero (inv_ne_zero (ht _)) (ht _)
  have ht' : ∀ a : Fin n, t (pe k a).rev ≠ 0 := fun a => ht _
  let A : ℝ := ∏ a, ‖t (pe k a).rev‖ ^ (dk ℝ * (σ a + (rhoB n a).re))
  have e0 : ∀ z : Rb k → ℝ, (fun p : AboveDiagonalIndex₃ n => (t p.1.1)⁻¹ * t p.1.2 * jn 0 z p) = jn 0 (c * z) := fun z => funext fun p => by
    by_cases q : isB k p
    · rw [jn_blockPosition 0 _ ⟨p, q⟩, jn_blockPosition 0 _ ⟨p, q⟩]; simp
    · rw [jn_apply_Rb 0 _ ⟨p, q⟩, jn_apply_Rb 0 _ ⟨p, q⟩]; rfl
  have e : ∀ z : Rb k → ℝ, ph σ (RadicalConjugatingElement h * uG (jn 0 z) * AJac0.dg t ht) = A * ph σ (RadicalConjugatingElement h * uG (jn 0 (c * z))) := fun z => by
    have : RadicalConjugatingElement h * uG (jn 0 z) * AJac0.dg t ht = AJac0.dg (fun a => t (pe k a).rev) ht' * (RadicalConjugatingElement h * uG (jn 0 (c * z))) := by
      rw [mul_assoc, uG_mul_dg, e0, ← mul_assoc, Pq_mul_dg h t ht, mul_assoc]
    rw [this, ph_blockTriangular_mul ext σ (blockTriangular_dg _ ht')]
    simp [AJac0.dg_val_eq_diagonal₂, A]
  obtain ⟨i1, i2⟩ := scale volume hNR hc (int_z h ha H)
  refine ⟨(i1.const_mul A).congr (.of_forall fun y => (e y).symm), ?_⟩
  simp only [e]
  rw [integral_const_mul]
  refine (congrArg (A * ·) i2).trans ?_
  rw [← mul_assoc]
  congr 1
  rw [ph_dg_eq_prod_norm_rpow]
  have d1 : dk ℝ = 1 := Module.finrank_self ℝ
  have X := exp_b h (fun a => ‖t a‖) (fun a => norm_pos_iff.2 (ht a)) σ h1
  simp only [A, c, d1, Nat.cast_one, one_mul, pow_one, norm_mul, norm_inv]
  exact X
end UnitaryWhittaker.JacquetOuterIntegral
namespace UnitaryWhittaker
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0 UnitaryWhittaker.AJacB UnitaryWhittaker.JacquetOuterIntegral
theorem jacquet_outer_integral : JacquetOuterIntegralFubini := by
  intro n k h σ h1 h2
  have ha : Antitone (AJac0.nu σ) := fun a b l => by
    rcases l.lt_or_eq with l | l
    · by_cases b' : 0 < k a ∧ b = nx a
      · exact (by rw [b'.2, h1 a b'.1] : σ b = σ a).le
      · exact (h2 a b l b').le
    · rw [l]
  have H := sig_lt h h1 h2
  refine ⟨∫ z : Rb k → ℝ, ph σ (RadicalConjugatingElement h * uG (jn 0 z)), integral_nonneg fun z => (sphericalFunction_pos _ _).le, fun t ht q => ?_⟩
  obtain ⟨a, b⟩ := tor_b h h1 ha H t ht
  have hc : Continuous fun y : AboveDiagonalIndex₃ n → ℝ => ph σ (sM h * Jn n ℝ * uG y * dg t ht) :=
    (continuous_ph ext σ).comp ((continuous_const.mul continuous_unitriangularOf).mul continuous_const)
  obtain ⟨c, d⟩ := fubini_along_blocks h (fun y => ph σ (sM h * Jn n ℝ * uG y * dg t ht)) hc (fun y => (sphericalFunction_pos _ _).le)
    (fun x z => ph_jn_Mv_eq_ph_jn_zero h (sup_vj x) (Yv_vj_eq_jn x) σ _ z) a q
  exact ⟨c, d.trans b⟩
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.JacquetIntegralAssembly
open SymplecticTransfer AutomorphicRepresentationsGL AJacB LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.Lr.L (sphericalFunction_pos)
theorem fubini_unipotent_integral {ι N : Type} [Fintype ι] [Group N] [MeasurableSpace N] [MeasurableMul₂ N] (l : Measure N) [SFinite l]
    [l.IsMulLeftInvariant] (a : (ι → ℝ) → N) (ha : Measurable a) (xs : N → ι → ℝ) (hxs : Measurable xs)
    (hadd : ∀ x u, xs (a x * u) = x + xs u) (β : (ι → ℝ) → ℝ) (hβ : Measurable β) (b0 : ∀ x, 0 ≤ β x)
    (b1 : ∀ t, Integrable fun x => β (t - x)) (b2 : ∀ t, ∫ x, β (t - x) = 1) {h : N → ℂ} (hh : Integrable h l) :
    ∫ u, (β (xs u) : ℂ) * (∫ x, h (a x * u)) ∂l = ∫ u, h u ∂l := by
  let Φ : (ι → ℝ) × N → ℂ := fun p => (β (xs p.2 - p.1) : ℂ) * h p.2
  let T : (ι → ℝ) × N → (ι → ℝ) × N := fun p => (p.1, a p.1 * p.2)
  have mT : Measurable (Function.uncurry fun (x : ι → ℝ) (u : N) => a x * u) :=
    (ha.comp measurable_fst).mul measurable_snd
  have hT : MeasurePreserving T ((volume : Measure (ι → ℝ)).prod l) ((volume : Measure (ι → ℝ)).prod l) :=
    MeasurePreserving.skew_product (f := id) (MeasurePreserving.id _) (g := fun x u => a x * u) mT
      (ae_of_all _ fun x => map_mul_left_eq_self l (a x))
  have mΦ : AEStronglyMeasurable Φ ((volume : Measure (ι → ℝ)).prod l) := by
    refine AEStronglyMeasurable.mul ?_ hh.1.comp_snd
    exact (Complex.measurable_ofReal.comp (hβ.comp ((hxs.comp measurable_snd).sub measurable_fst))).aestronglyMeasurable
  have nΦ : ∀ u, ∫ x, ‖Φ (x, u)‖ = ‖h u‖ := fun u => by
    have : ∀ x, ‖Φ (x, u)‖ = β (xs u - x) * ‖h u‖ := fun x => by
      simp only [Φ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b0 _)]
    simp only [this]
    rw [integral_mul_const, b2, one_mul]
  have iΦ : Integrable Φ ((volume : Measure (ι → ℝ)).prod l) := by
    refine (integrable_prod_iff' mΦ).2 ⟨ae_of_all _ fun u => ?_, ?_⟩
    · exact (b1 (xs u)).ofReal.mul_const (h u)
    · simp only [nΦ]; exact hh.norm
  have iT : Integrable (Φ ∘ T) ((volume : Measure (ι → ℝ)).prod l) := (hT.integrable_comp mΦ).2 iΦ
  have e1 : ∫ p, (Φ ∘ T) p ∂((volume : Measure (ι → ℝ)).prod l) = ∫ p, Φ p ∂((volume : Measure (ι → ℝ)).prod l) := by
    conv_rhs => rw [← hT.map_eq]
    rw [integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact mΦ)]
    rfl
  rw [integral_prod_symm _ iT, integral_prod_symm _ iΦ] at e1
  have l1 : ∀ u, ∫ x, (Φ ∘ T) (x, u) = (β (xs u) : ℂ) * ∫ x, h (a x * u) := fun u => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Φ, T, Function.comp, hadd, add_sub_cancel_left]
  have l2 : ∀ u, ∫ x, Φ (x, u) = h u := fun u => by
    have e : ∫ x, ((β (xs u - x) : ℝ) : ℂ) = ((∫ x, β (xs u - x) : ℝ) : ℂ) := integral_ofReal
    simp only [Φ]
    rw [integral_mul_const, e, b2]
    simp
  simp only [l1, l2] at e1
  exact e1
theorem bx_eq_indicator_one (q : ℝ) : bx q = (Icc q (q + 1)).indicator 1 := funext fun u => by
  simp only [bx, indicator, mem_Icc, Pi.one_apply]
theorem bx_measurable (q : ℝ) : Measurable (bx q) := by
  rw [bx_eq_indicator_one]; exact measurable_one.indicator measurableSet_Icc
theorem zero_le_bx₂ (q u : ℝ) : 0 ≤ bx q u := by unfold bx; split_ifs <;> norm_num
theorem bx_le_one (q u : ℝ) : bx q u ≤ 1 := by unfold bx; split_ifs <;> norm_num
theorem bx_zero_sub (q u : ℝ) : bx 0 (u - q) = bx q u := by
  unfold bx
  congr 1
  exact propext ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
theorem bx_zero_sub_eq_indicator (t x : ℝ) : bx 0 (t - x) = (Icc (t - 1) t).indicator 1 x := by
  simp only [bx, indicator, mem_Icc, Pi.one_apply]
  congr 1
  exact propext ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
theorem integrable_bx_sub (t : ℝ) : Integrable fun x => bx 0 (t - x) := by
  simp only [bx_zero_sub_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp) (by simp))
theorem integral_bx_sub (t : ℝ) : ∫ x, bx 0 (t - x) = 1 := by
  simp only [bx_zero_sub_eq_indicator]
  rw [integral_indicator measurableSet_Icc]
  simp
def cube {ι : Type} [Fintype ι] (x : ι → ℝ) : ℝ := ∏ p, bx 0 (x p)
theorem cube_meas {ι : Type} [Fintype ι] : Measurable (cube : (ι → ℝ) → ℝ) :=
  Finset.measurable_prod _ fun p _ => (bx_measurable 0).comp (measurable_pi_apply p)
theorem cube_nn {ι : Type} [Fintype ι] (x : ι → ℝ) : 0 ≤ cube x := Finset.prod_nonneg fun p _ => zero_le_bx₂ _ _
theorem cube_le {ι : Type} [Fintype ι] (x : ι → ℝ) : cube x ≤ 1 :=
  Finset.prod_le_one₀ (fun p _ => zero_le_bx₂ _ _) fun p _ => bx_le_one _ _
theorem cube_int {ι : Type} [Fintype ι] (t : ι → ℝ) : Integrable fun x : ι → ℝ => cube (t - x) := by
  rw [volume_pi]
  exact Integrable.fintype_prod_dep fun p => integrable_bx_sub (t p)
theorem cube_one {ι : Type} [Fintype ι] (t : ι → ℝ) : ∫ x, cube (t - x) = 1 := by
  have := integral_fintype_prod_eq_prod (μ := fun _ : ι => (volume : Measure ℝ)) (fun p (x : ℝ) => bx 0 (t p - x))
  simp only [integral_bx_sub, Finset.prod_const_one] at this
  rw [volume_pi]
  exact this
theorem ph_eq_exp_sum {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (ν : Fin n → ℝ) (x : G 𝕜 n) :
    ph ν x = Real.exp (∑ a, Real.log (dI x a) * (dk 𝕜 * (ν a + (rhoB n a).re))) := by
  rw [ph, Real.exp_sum]
  exact Finset.prod_congr rfl fun a _ => Real.rpow_def_of_pos (LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos x a) _
theorem exists_ph_le_ph_box_vertex {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (x : G 𝕜 n) (s : Fin n → Fin n) {ε : ℝ} {σ σ₀ : Fin n → ℝ} {δ : Fin n → ℝ}
    (h1 : ∀ i, σ i = σ₀ i + δ (s i)) (h2 : ∀ a, |δ a| ≤ ε) :
    ∃ b : Fin n → Bool, ph σ x ≤ ph (fun i => σ₀ i + if b (s i) then ε else -ε) x := by
  let L : Fin n → ℝ := fun c => ∑ a with s a = c, Real.log (dI x a)
  refine ⟨fun c => decide (0 ≤ L c), ?_⟩
  rw [ph_eq_exp_sum, ph_eq_exp_sum, Real.exp_le_exp, ← sub_nonpos, ← Finset.sum_sub_distrib]
  have hk : (0 : ℝ) ≤ dk 𝕜 := Nat.cast_nonneg _
  let E : Fin n → ℝ := fun c => δ c - if decide (0 ≤ L c) then ε else -ε
  have e1 : ∀ a, Real.log (dI x a) * (dk 𝕜 * (σ a + (rhoB n a).re)) -
      Real.log (dI x a) * (dk 𝕜 * ((σ₀ a + if decide (0 ≤ L (s a)) then ε else -ε) + (rhoB n a).re)) =
      dk 𝕜 * (E (s a) * Real.log (dI x a)) := fun a => by
    simp only [E, h1 a]; ring
  simp only [e1, ← Finset.mul_sum]
  have e2 : ∑ a, E (s a) * Real.log (dI x a) = ∑ c, E c * L c := by
    simp only [L, Finset.mul_sum]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := s) (f := fun a => E (s a) * Real.log (dI x a))]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  rw [e2]
  refine mul_nonpos_of_nonneg_of_nonpos hk (Finset.sum_nonpos fun c _ => ?_)
  have d := abs_le.1 (h2 c)
  simp only [E]
  by_cases q : 0 ≤ L c
  · simp only [q, decide_true, if_true]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [d.2]) q
  · simp only [q, decide_false, Bool.false_eq_true, if_false]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [d.1]) (not_le.1 q).le
end UnitaryWhittaker.JacquetIntegralAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.JacquetIntegralAssembly
open SymplecticTransfer AutomorphicRepresentationsGL AJacB LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem sup_add {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {u v : G 𝕜 n} (hu : UniT u) (hv : UniT v) {i j : Fin n} (hj : j.val = i.val + 1) :
    (u * v).val i j = u.val i j + v.val i j := by
  have ij : i < j := Fin.lt_def.2 (by omega)
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add i j ij.ne]
  · rw [hu i i le_rfl, hv j j le_rfl, one_apply_eq, one_apply_eq, one_mul, mul_one, add_comm]
  · rintro c - ⟨c1, c2⟩
    rcases lt_or_gt_of_ne c1 with q | q
    · rw [hu i c q.le, one_apply_ne q.ne', zero_mul]
    · have q' := Fin.lt_def.1 q
      have : j < c := Fin.lt_def.2 (by
        have : c.val ≠ j.val := fun e => c2 (Fin.ext e)
        omega)
      rw [hv c j this.le, one_apply_ne this.ne', mul_zero]
  · simp
  · simp
theorem rev_val_eq_rev_nx_succ {n : ℕ} {k : Fin n → ℕ} (h : HasDisjointPairBlocks k) {a : Fin n} (ha : 0 < k a) : a.rev.val = (nx a).rev.val + 1 := by
  have e1 := nx_val_eq_succ h ha
  have e2 : ((nx a).rev).val = n - ((nx a).val + 1) := Fin.val_rev _
  have e3 : a.rev.val = n - (a.val + 1) := Fin.val_rev _
  have a1 := (nx a).2
  omega
theorem nS_val_apply {n : ℕ} {k : Fin n → ℕ} (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) (r c : Fin n) :
    (nS v).val r c = (1 : Matrix (Fin n) (Fin n) ℝ) r c + if r = (nx c.rev).rev then v c.rev else 0 := by
  show (uG (BlockRootCoordinates v)).val r c = _
  rw [unitriangularOf_val, Matrix.add_apply, sU_Yv_apply_eq_ite h hv]
theorem supA_one {𝕜 : Type} [RCLike 𝕜] {n : ℕ} : supA (1 : Matrix (Fin n) (Fin n) 𝕜) = 0 := by
  unfold supA
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · exact one_apply_ne h.lt.ne
  · rfl
theorem supA_nS_eq_sum {n : ℕ} {k : Fin n → ℕ} (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) : supA (nS v).val = ∑ a, v a := by
  unfold supA
  rw [Finset.sum_comm, ← Equiv.sum_comp Fin.revPerm v]
  refine Finset.sum_congr rfl fun j _ => ?_
  have r1 : Fin.revPerm j = j.rev := rfl
  rw [r1]
  have zero : ∀ i : Fin n, i ⋖ j → (1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 := fun i c => one_apply_ne c.lt.ne
  by_cases z : v j.rev = 0
  · rw [z]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with c
    · rw [nS_val_apply h hv, zero i c, z]; simp
    · rfl
  · have t := sup_top hv z
    have e1 := rev_val_eq_rev_nx_succ h t
    have cv : (nx j.rev).rev ⋖ j := by
      rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
      simp only [Fin.rev_rev] at e1
      exact e1.symm
    rw [Finset.sum_eq_single (nx j.rev).rev]
    · rw [if_pos cv, nS_val_apply h hv, zero _ cv, if_pos rfl, zero_add]
    · intro i _ q
      split_ifs with c
      · rw [nS_val_apply h hv, zero i c, if_neg q, add_zero]
      · rfl
    · simp
theorem prod_Bk_eq_prod_prod (k : RP K → Fin m → ℕ) (f : Bk k → ℝ) :
    ∏ p, f p = ∏ w, ∏ a, if h : 0 < k w a then f ⟨(w, a), h⟩ else 1 := by
  let g : RP K × Fin m → ℝ := fun p => if h : 0 < k p.1 p.2 then f ⟨p, h⟩ else 1
  have e : ∏ w, ∏ a, (if h : 0 < k w a then f ⟨(w, a), h⟩ else 1) = ∏ p, g p := (Fintype.prod_prod_type' (fun w a => g (w, a))).symm
  rw [e, ← Finset.prod_filter_of_ne (p := fun p : RP K × Fin m => 0 < k p.1 p.2) (s := Finset.univ) (f := g)]
  · rw [Finset.prod_subtype (Finset.univ.filter fun p : RP K × Fin m => 0 < k p.1 p.2) (p := fun p : RP K × Fin m => 0 < k p.1 p.2) (by simp) g]
    exact Finset.prod_congr rfl fun p _ => by simp only [g]; rw [dif_pos p.2]
  · intro p _ q
    by_contra c
    exact q (dif_neg c)
theorem sum_Bk_eq_sum_sum (k : RP K → Fin m → ℕ) (f : Bk k → ℝ) :
    ∑ p, f p = ∑ w, ∑ a, if h : 0 < k w a then f ⟨(w, a), h⟩ else 0 := by
  let g : RP K × Fin m → ℝ := fun p => if h : 0 < k p.1 p.2 then f ⟨p, h⟩ else 0
  have e : ∑ w, ∑ a, (if h : 0 < k w a then f ⟨(w, a), h⟩ else 0) = ∑ p, g p := (Fintype.sum_prod_type' (fun w a => g (w, a))).symm
  rw [e, ← Finset.sum_filter_of_ne (p := fun p : RP K × Fin m => 0 < k p.1 p.2) (s := Finset.univ) (f := g)]
  · rw [Finset.sum_subtype (Finset.univ.filter fun p : RP K × Fin m => 0 < k p.1 p.2) (p := fun p : RP K × Fin m => 0 < k p.1 p.2) (by simp) g]
    exact Finset.sum_congr rfl fun p _ => by simp only [g]; rw [dif_pos p.2]
  · intro p _ q
    by_contra c
    exact q (dif_neg c)
section
variable {k : RP K → Fin m → ℕ}
theorem sup_vx_Bk (x : Bk k → ℝ) (w : RP K) : Sup (k w) (vx k x w) := fun a ha => by simp [vx, ha]
theorem inN_nI (x : Bk k → ℝ) : IsArchimedeanUnitriangular (nI k x) := ⟨fun w => unitriangularOf_unipotent _, fun w => UniT.one⟩
theorem chiG_nI (hk : IsDiscreteSeriesBlockData k) (x : Bk k → ℝ) : genericUnipotentCharacter (nI k x) = chB x := by
  have e1 : ∀ w, supA ((nI k x).1 w).val = ∑ a, vx k x w a := fun w => supA_nS_eq_sum (bd_lb hk w) (sup_vx_Bk x w)
  have e2 : ∀ w, supA ((nI k x).2 w).val = 0 := fun w => supA_one
  have e3 : ∑ w, ∑ a, vx k x w a = ∑ p, x p := (sum_Bk_eq_sum_sum k x).symm
  unfold genericUnipotentCharacter chB
  simp only [e1, e2, e3]
  rw [Circle.coe_exp]
  simp
def xs (k : RP K → Fin m → ℕ) (u : ArchimedeanGL₃ K m) (p : Bk k) : ℝ := (u.1 p.1.1).val (nx p.1.2).rev p.1.2.rev
theorem xs_mul_eq_add (hk : IsDiscreteSeriesBlockData k) {u v : ArchimedeanGL₃ K m} (hu : IsArchimedeanUnitriangular u) (hv : IsArchimedeanUnitriangular v) : xs k (u * v) = xs k u + xs k v := funext fun p =>
  sup_add (hu.1 _) (hv.1 _) (rev_val_eq_rev_nx_succ (bd_lb hk p.1.1) p.2)
theorem xs_nI_eq_self (hk : IsDiscreteSeriesBlockData k) (x : Bk k → ℝ) : xs k (nI k x) = x := funext fun p => by
  obtain ⟨⟨w, a⟩, h⟩ := p
  have t : 0 < k w a := h
  have q := rev_val_eq_rev_nx_succ (bd_lb hk w) t
  show (nS (vx k x w)).val (nx a).rev a.rev = _
  rw [nS_val_apply (bd_lb hk w) (sup_vx_Bk x w), one_apply_ne (fun e => by rw [e] at q; omega)]
  simp [vx, t]
theorem continuous_xs : Continuous (xs k : ArchimedeanGL₃ K m → Bk k → ℝ) := continuous_pi fun p =>
  (Units.continuous_val.comp ((continuous_apply p.1.1).comp continuous_fst)).matrix_elem _ _
theorem continuous_vx (w : RP K) : Continuous fun x : Bk k → ℝ => vx k x w := continuous_pi fun a => by
  by_cases h : 0 < k w a
  · simp only [vx, h, dif_pos]; exact continuous_apply _
  · simp only [vx, h, dif_neg, not_false_eq_true]; exact continuous_const
theorem continuous_Yv {n : ℕ} : Continuous (BlockRootCoordinates : (Fin n → ℝ) → AboveDiagonalIndex₃ n → ℝ) := continuous_pi fun p => by
  unfold BlockRootCoordinates
  split_ifs
  · exact continuous_apply _
  · exact continuous_const
theorem continuous_nI : Continuous (nI k : (Bk k → ℝ) → ArchimedeanGL₃ K m) :=
  Continuous.prodMk (continuous_pi fun w => continuous_unitriangularOf.comp (continuous_Yv.comp (continuous_vx w))) continuous_const
theorem continuous_LI : Continuous (BlockLowerUnipotent k : (Bk k → ℝ) → ArchimedeanGL₃ K m) := (continuous_const.mul continuous_nI).mul continuous_const
theorem continuous_chB : Continuous (chB : (Bk k → ℝ) → ℂ) := by unfold chB; fun_prop
theorem J_sq : ArchimedeanAntidiagonal K m * ArchimedeanAntidiagonal K m = 1 := Prod.ext
  (funext fun w => by
    show (ArchimedeanAntidiagonal K m).1 w * (ArchimedeanAntidiagonal K m).1 w = 1
    rw [AJac0.J1]; exact SymplecticTransfer.Jn_mul_self_eq_one)
  (funext fun w => by
    show (ArchimedeanAntidiagonal K m).2 w * (ArchimedeanAntidiagonal K m).2 w = 1
    rw [AJac0.J2]; exact SymplecticTransfer.Jn_mul_self_eq_one)
theorem conj_cb_eq_chiG (u : ArchimedeanGL₃ K m) : conj (cb false u) = genericUnipotentCharacter u := by simp [cb]
def nN (k : RP K → Fin m → ℕ) (x : Bk k → ℝ) : ArchUnipotent K m := ⟨nI k x, L1.mem_archimedeanUnipotent_iff.2 (inN_nI x)⟩
theorem ident (lN : Measure (ArchUnipotent K m)) [lN.IsHaarMeasure] (hk : IsDiscreteSeriesBlockData k) {f : ArchimedeanGL₃ K m → ℂ} (g : ArchimedeanGL₃ K m)
    (hi : Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN) :
    ∫ u : ArchUnipotent K m, (cube (xs k u.1) : ℂ) * BlockIntegral₂ k f (ArchimedeanAntidiagonal K m * u.1 * g) * conj (cb false u.1) ∂lN = Jac lN f g := by
  have cc : Continuous fun u : ArchUnipotent K m => conj (cb false u.1) :=
    Complex.continuous_conj.comp ((RankinSelbergTheory.A1.continuous_cb false).comp continuous_subtype_val)
  have hh : Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g) * conj (cb false u.1)) lN :=
    hi.mul_bdd cc.aestronglyMeasurable (c := 1) (.of_forall fun u => by rw [RCLike.norm_conj, norm_unipotentCharacter])
  have mN : Measurable (nN k : (Bk k → ℝ) → ArchUnipotent K m) :=
    (Continuous.subtype_mk continuous_nI _).measurable
  have mx : Measurable fun u : ArchUnipotent K m => xs k u.1 := (continuous_xs.comp continuous_subtype_val).measurable
  have := fubini_unipotent_integral lN (nN k) mN (fun u : ArchUnipotent K m => xs k u.1) mx
    (fun x u => by
      show xs k (nI k x * u.1) = _
      rw [xs_mul_eq_add hk (inN_nI x) (L1.mem_archimedeanUnipotent_iff.1 u.2), xs_nI_eq_self hk])
    cube cube_meas cube_nn cube_int cube_one hh
  rw [Jac, ← this]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have e : ∀ x : Bk k → ℝ, f (ArchimedeanAntidiagonal K m * (nN k x * u).1 * g) * conj (cb false (nN k x * u).1) =
      f (BlockLowerUnipotent k x * (ArchimedeanAntidiagonal K m * u.1 * g)) * chB x * conj (cb false u.1) := fun x => by
    have e1 : ArchimedeanAntidiagonal K m * (nN k x * u).1 * g = BlockLowerUnipotent k x * (ArchimedeanAntidiagonal K m * u.1 * g) := by
      show ArchimedeanAntidiagonal K m * (nI k x * u.1) * g = ArchimedeanAntidiagonal K m * nI k x * ArchimedeanAntidiagonal K m * (ArchimedeanAntidiagonal K m * u.1 * g)
      calc _ = ArchimedeanAntidiagonal K m * nI k x * 1 * u.1 * g := by simp only [mul_one, mul_assoc]
        _ = _ := by rw [← J_sq]; simp only [mul_assoc]
    have e2 : conj (cb false (nN k x * u).1) = chB x * conj (cb false u.1) := by
      show conj (cb false (nI k x * u.1)) = _
      rw [conj_cb_eq_chiG, conj_cb_eq_chiG, LocalHarmonicAnalysis.StrongMultiplicityOne₂.chi_mul (inN_nI x) (L1.mem_archimedeanUnipotent_iff.1 u.2), chiG_nI hk]
    rw [e1, e2, ← mul_assoc]
  simp only [e]
  rw [integral_mul_const, BlockIntegral₂, mul_assoc]
end
end UnitaryWhittaker.JacquetIntegralAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.JacquetIntegralAssembly
open SymplecticTransfer AutomorphicRepresentationsGL AJacB LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open AJac0 (dG dG1 dG2 uY1 uY2 J1 J2 Sg rv ldec tor hNC LocalUnipotentIntegral Ik_nonneg prodInt)
open AutomorphicRepresentationsGL.BadulescuRenardClassification (iwasawa_decomposition₂)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {k : RP K → Fin m → ℕ}
structure IsBlockAdaptedExponent (k : RP K → Fin m → ℕ) (σ : Sg K m) : Prop where
  eq : ∀ w i, 0 < k w i → σ.1 w (nx i) = σ.1 w i
  lt : ∀ w (a b : Fin m), a < b → ¬ (0 < k w a ∧ b = nx a) → σ.1 w b < σ.1 w a
  an : ∀ w, StrictAnti (σ.2 w)
theorem integral_block_dg_scaling (hO : JacquetOuterIntegralFubini) (hk : IsDiscreteSeriesBlockData k) {σ : Sg K m} (hσ : IsBlockAdaptedExponent k σ) :
    ∃ T : RP K → ℝ, (∀ w, 0 ≤ T w) ∧ ∀ (q : RP K → Fin m → ℝ) t₁ t₂ h₁ h₂,
      Integrable (fun Y : ArchimedeanUnipotentCoordinates K m => (∏ w, ((∏ a, if 0 < k w a then bx (q w a) (ent (Y.1 w) a) else 1) *
        ph (σ.1 w) (sM (bd_lb hk w) * Jn m ℝ * uG (Y.1 w) * AJac0.dg (t₁ w) (h₁ w)))) * ∏ w, ph (σ.2 w) (Jn m ℂ * uG (Y.2 w) * AJac0.dg (t₂ w) (h₂ w))) ∧
      ∫ Y : ArchimedeanUnipotentCoordinates K m, (∏ w, ((∏ a, if 0 < k w a then bx (q w a) (ent (Y.1 w) a) else 1) *
        ph (σ.1 w) (sM (bd_lb hk w) * Jn m ℝ * uG (Y.1 w) * AJac0.dg (t₁ w) (h₁ w)))) * ∏ w, ph (σ.2 w) (Jn m ℂ * uG (Y.2 w) * AJac0.dg (t₂ w) (h₂ w)) =
        AJac0.ArchimedeanLocalProduct (rv σ) (dG t₁ t₂ h₁ h₂) * ((∏ w, T w) * ∏ w, LocalUnipotentIntegral (volume : Measure ℂ) (σ.2 w)) := by
  choose T T0 hT using fun w => hO m (k w) (bd_lb hk w) (σ.1 w) (hσ.eq w) (hσ.lt w)
  refine ⟨T, T0, fun q t₁ t₂ h₁ h₂ => ?_⟩
  have T1 := fun w => hT w (t₁ w) (h₁ w) (q w)
  have T2 := fun w => tor volume hNC (hσ.an w) (t₂ w) (h₂ w)
  obtain ⟨i, e⟩ := prodInt (K := K) (fun w => (T1 w).1) (fun w => (T2 w).1)
  refine ⟨i, e.trans ?_⟩
  have e1 : ∀ w, ∫ y, ((∏ a, if 0 < k w a then bx (q w a) (ent y a) else 1) * ph (σ.1 w) (sM (bd_lb hk w) * Jn m ℝ * uG y * AJac0.dg (t₁ w) (h₁ w))) ∂(AJac0.pv volume) =
      ph (fun a => σ.1 w a.rev) (AJac0.dg (t₁ w) (h₁ w)) * T w := fun w => (T1 w).2
  simp only [e1, fun w => (T2 w).2, Finset.prod_mul_distrib]
  unfold AJac0.ArchimedeanLocalProduct AJac0.rv AJac0.dG
  ring
theorem xs_uY_eq_ent (hk : IsDiscreteSeriesBlockData k) (Y : ArchimedeanUnipotentCoordinates K m) (w : RP K) (a : Fin m) (h : 0 < k w a) :
    xs k (unipotentOfCoordinates₃ Y) ⟨(w, a), h⟩ = ent (Y.1 w) a := by
  have q := rev_val_eq_rev_nx_succ (bd_lb hk w) h
  show (uG (Y.1 w)).val (nx a).rev a.rev = _
  rw [unitriangularOf_val, Matrix.add_apply, one_apply_ne (fun e => by rw [e] at q; omega), zero_add]
  rfl
def wq (k : RP K → Fin m → ℕ) (t : Bk k → ℝ) (w : RP K) (a : Fin m) : ℝ := if h : 0 < k w a then t ⟨(w, a), h⟩ else 0
theorem cube_Y (hk : IsDiscreteSeriesBlockData k) (t : Bk k → ℝ) (Y : ArchimedeanUnipotentCoordinates K m) : cube (xs k (unipotentOfCoordinates₃ Y) - t) =
    ∏ w, ∏ a, if 0 < k w a then bx (wq k t w a) (ent (Y.1 w) a) else 1 := by
  rw [cube, prod_Bk_eq_prod_prod]
  refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun a _ => ?_
  by_cases h : 0 < k w a
  · simp only [h, dif_pos, if_true, wq, Pi.sub_apply, xs_uY_eq_ent hk, bx_zero_sub]
  · simp only [h, dif_neg, if_false, not_false_eq_true]
theorem Ps_Y (hk : IsDiscreteSeriesBlockData k) (σ : Sg K m) (Y : ArchimedeanUnipotentCoordinates K m) (t₁ t₂ h₁ h₂) :
    AJac0.ArchimedeanLocalProduct σ (sI hk * (ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * dG t₁ t₂ h₁ h₂)) =
      (∏ w, ph (σ.1 w) (sM (bd_lb hk w) * Jn m ℝ * uG (Y.1 w) * AJac0.dg (t₁ w) (h₁ w))) *
        ∏ w, ph (σ.2 w) (Jn m ℂ * uG (Y.2 w) * AJac0.dg (t₂ w) (h₂ w)) := by
  have A1 : ∀ w, (sI hk * (ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * dG t₁ t₂ h₁ h₂)).1 w = sM (bd_lb hk w) * Jn m ℝ * uG (Y.1 w) * AJac0.dg (t₁ w) (h₁ w) := fun w => by
    show sM (bd_lb hk w) * ((ArchimedeanAntidiagonal K m).1 w * uG (Y.1 w) * AJac0.dg (t₁ w) (h₁ w)) = _
    rw [J1]; simp only [mul_assoc]
  have A2 : ∀ w, (sI hk * (ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * dG t₁ t₂ h₁ h₂)).2 w = Jn m ℂ * uG (Y.2 w) * AJac0.dg (t₂ w) (h₂ w) := fun w => by
    show 1 * ((ArchimedeanAntidiagonal K m).2 w * uG (Y.2 w) * AJac0.dg (t₂ w) (h₂ w)) = _
    rw [J2, one_mul]
  rw [AJac0.ArchimedeanLocalProduct]
  simp only [A1, A2]
theorem integral_cube_mul_Ps (hO : JacquetOuterIntegralFubini) (hk : IsDiscreteSeriesBlockData k) {σ : Sg K m} (hσ : IsBlockAdaptedExponent k σ) : ∃ T : ℝ, 0 ≤ T ∧ ∀ g : ArchimedeanGL₃ K m,
    Integrable (fun u : ArchUnipotent K m => cube (xs k u.1) * AJac0.ArchimedeanLocalProduct σ (sI hk * (ArchimedeanAntidiagonal K m * u.1 * g))) (lY K m) ∧
      ∫ u : ArchUnipotent K m, cube (xs k u.1) * AJac0.ArchimedeanLocalProduct σ (sI hk * (ArchimedeanAntidiagonal K m * u.1 * g)) ∂lY K m = AJac0.ArchimedeanLocalProduct (rv σ) g * T := by
  obtain ⟨T, T0, hT⟩ := integral_block_dg_scaling hO hk hσ
  refine ⟨(∏ w, T w) * ∏ w, LocalUnipotentIntegral (volume : Measure ℂ) (σ.2 w),
    mul_nonneg (Finset.prod_nonneg fun w _ => T0 w) (Finset.prod_nonneg fun w _ => Ik_nonneg _ _), fun g => ?_⟩
  choose u1 t1 h1 k1 hu1 hk1 e1 using fun w => ldec (g.1 w)
  choose u2 t2 h2 k2 hu2 hk2 e2 using fun w => ldec (g.2 w)
  let u₀ : ArchimedeanGL₃ K m := (u1, u2)
  let κ : ArchimedeanGL₃ K m := (k1, k2)
  let d : ArchimedeanGL₃ K m := dG t1 t2 h1 h2
  have hu : IsArchimedeanUnitriangular u₀ := ⟨hu1, hu2⟩
  have eg : g = u₀ * d * κ := Prod.ext (funext e1) (funext e2)
  let v : ArchUnipotent K m := ⟨u₀, L1.mem_archimedeanUnipotent_iff.2 hu⟩
  have := L1.archimedeanUnipotent_haar_isMulRightInvariant (lY K m)
  have : MeasurableMul (ArchUnipotent K m) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
  let F : ArchUnipotent K m → ℝ := fun u => cube (xs k u.1 - xs k u₀) * AJac0.ArchimedeanLocalProduct σ (sI hk * (ArchimedeanAntidiagonal K m * u.1 * d))
  obtain ⟨i, q⟩ := hT (wq k (xs k u₀)) t1 t2 h1 h2
  have eF : ∀ Y : ArchimedeanUnipotentCoordinates K m, F (eY Y) = (∏ w, ((∏ a, if 0 < k w a then bx (wq k (xs k u₀) w a) (ent (Y.1 w) a) else 1) *
      ph (σ.1 w) (sM (bd_lb hk w) * Jn m ℝ * uG (Y.1 w) * AJac0.dg (t1 w) (h1 w)))) * ∏ w, ph (σ.2 w) (Jn m ℂ * uG (Y.2 w) * AJac0.dg (t2 w) (h2 w)) := fun Y => by
    show cube (xs k (unipotentOfCoordinates₃ Y) - xs k u₀) * AJac0.ArchimedeanLocalProduct σ (sI hk * (ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * dG t1 t2 h1 h2)) = _
    rw [cube_Y hk, Ps_Y hk, Finset.prod_mul_distrib, mul_assoc]
  have iF : Integrable F (lY K m) := (integrable_unipotentCoordinateMeasure_iff F).2 (by simp only [eF]; exact i)
  have qF : ∫ u, F u ∂lY K m = AJac0.ArchimedeanLocalProduct (rv σ) d * ((∏ w, T w) * ∏ w, LocalUnipotentIntegral (volume : Measure ℂ) (σ.2 w)) := by
    rw [integral_unipotentCoordinateMeasure]; simp only [eF]; exact q
  have e : ∀ u : ArchUnipotent K m, cube (xs k u.1) * AJac0.ArchimedeanLocalProduct σ (sI hk * (ArchimedeanAntidiagonal K m * u.1 * g)) = F (u * v) := fun u => by
    show _ = cube (xs k (u.1 * u₀) - xs k u₀) * AJac0.ArchimedeanLocalProduct σ (sI hk * (ArchimedeanAntidiagonal K m * (u.1 * u₀) * d))
    rw [xs_mul_eq_add hk (L1.mem_archimedeanUnipotent_iff.1 u.2) hu, add_sub_cancel_right]
    congr 1
    rw [eg, ← mul_assoc, ← mul_assoc, AJac0.Ps_K σ _ κ hk1 hk2]
    simp only [mul_assoc]
  simp only [e]
  refine ⟨iF.comp_mul_right v, ?_⟩
  rw [integral_mul_right_eq_self F v, qF, eg, AJac0.Ps_K _ _ κ hk1 hk2, AJac0.Ps_N _ hu]
end UnitaryWhittaker.JacquetIntegralAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.JacquetIntegralAssembly
open SymplecticTransfer AutomorphicRepresentationsGL AJacB LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open AJac0 (Sg)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {k : RP K → Fin m → ℕ}
theorem st_le {n : ℕ} {k : Fin n → ℕ} (h : HasDisjointPairBlocks k) (x : Fin n) : ArchimedeanWhittakerTheory.R.st k x ≤ x := by
  by_cases b : bot k x
  · exact (st_lt h b).le
  · rw [st_not b]
theorem st_ne {n : ℕ} {k : Fin n → ℕ} (h : HasDisjointPairBlocks k) {a b : Fin n} (hab : a < b) (hn : ¬ (0 < k a ∧ b = nx a)) : ArchimedeanWhittakerTheory.R.st k a ≠ ArchimedeanWhittakerTheory.R.st k b := fun e => by
  by_cases hb : bot k b
  · obtain ⟨p, q⟩ := bot_eq h hb
    by_cases ha : bot k a
    · obtain ⟨p', q'⟩ := bot_eq h ha
      rw [e] at q'
      exact hab.ne (q'.symm.trans q)
    · rw [st_not ha] at e
      exact hn ⟨e ▸ p, by rw [e, q]⟩
  · rw [st_not hb] at e
    exact absurd (e ▸ st_le h a) (not_le.2 hab)
theorem st_top {n : ℕ} {k : Fin n → ℕ} (h : HasDisjointPairBlocks k) {i : Fin n} (hi : 0 < k i) : ArchimedeanWhittakerTheory.R.st k (nx i) = ArchimedeanWhittakerTheory.R.st k i := by
  rw [blockStart_nextIndex₂ h hi, st_not (top_not_bot h hi)]
theorem cone_blk (hk : IsDiscreteSeriesBlockData k) {c : ArchimedeanWhittakerTheory.Par K m} (hc : c ∈ BlockParameterCone₂ k) : IsBlockAdaptedExponent k (rc k c) where
  eq w i hi := by
    show (c.1 w (ArchimedeanWhittakerTheory.R.st (k w) (nx i))).re = (c.1 w (ArchimedeanWhittakerTheory.R.st (k w) i)).re
    rw [st_top (bd_lb hk w) hi]
  lt w a b hab hn := (hc a b hab).1 w (st_ne (bd_lb hk w) hab hn)
  an w i j hij := (hc i j hij).2 w
theorem cone_open : IsOpen (BlockParameterCone₂ k : Set (ArchimedeanWhittakerTheory.Par K m)) := by
  simp only [BlockParameterCone₂, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
  rw [Set.ofPred_and]
  have r1 : ∀ w a, Continuous fun c : ArchimedeanWhittakerTheory.Par K m => (c.1 w a).re := fun w a =>
    Complex.continuous_re.comp ((continuous_apply _).comp ((continuous_apply w).comp continuous_fst))
  refine IsOpen.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt (r1 w _) (r1 w _)
  · simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun w => ?_
    exact isOpen_lt (Complex.continuous_re.comp ((continuous_apply _).comp ((continuous_apply w).comp continuous_snd)))
      (Complex.continuous_re.comp ((continuous_apply _).comp ((continuous_apply w).comp continuous_snd)))
theorem gap_ex {ι : Type} [Finite ι] (P : ι → Prop) (d : ι → ℝ) (h : ∀ i, P i → 0 < d i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, P i → 2 * ε < d i := by
  have t : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 (2 * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have e : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), P i → 2 * ε < d i := fun i => by
    by_cases p : P i
    · exact (t.eventually (Iio_mem_nhds (h i p))).mono fun _ q _ => q
    · exact .of_forall fun _ q => absurd q p
  obtain ⟨ε, a, b⟩ := ((eventually_all.2 e).and self_mem_nhdsWithin).exists
  exact ⟨ε, b, a⟩
abbrev BoxVertexIndex (K : Type) [Field K] [NumberField K] (m : ℕ) := (RP K → Fin m → Bool) × (CP K → Fin m → Bool)
def boxVertex (k : RP K → Fin m → ℕ) (σ₀ : Sg K m) (ε : ℝ) (s : BoxVertexIndex K m) : Sg K m :=
  (fun w i => σ₀.1 w i + if s.1 w (ArchimedeanWhittakerTheory.R.st (k w) i) then ε else -ε, fun w i => σ₀.2 w i + if s.2 w i then ε else -ε)
theorem box_ex (hk : IsDiscreteSeriesBlockData k) {c₀ : ArchimedeanWhittakerTheory.Par K m} (hc : c₀ ∈ BlockParameterCone₂ k) : ∃ ε : ℝ, 0 < ε ∧ ∀ s, IsBlockAdaptedExponent k (boxVertex k (rc k c₀) ε s) := by
  have b := cone_blk hk hc
  obtain ⟨ε₁, p₁, q₁⟩ := gap_ex (ι := RP K × Fin m × Fin m) (fun x => x.2.1 < x.2.2 ∧ ArchimedeanWhittakerTheory.R.st (k x.1) x.2.1 ≠ ArchimedeanWhittakerTheory.R.st (k x.1) x.2.2)
    (fun x => (rc k c₀).1 x.1 x.2.1 - (rc k c₀).1 x.1 x.2.2) fun x hx => sub_pos.2 ((hc _ _ hx.1).1 x.1 hx.2)
  obtain ⟨ε₂, p₂, q₂⟩ := gap_ex (ι := CP K × Fin m × Fin m) (fun x => x.2.1 < x.2.2)
    (fun x => (rc k c₀).2 x.1 x.2.1 - (rc k c₀).2 x.1 x.2.2) fun x hx => sub_pos.2 ((hc _ _ hx).2 x.1)
  refine ⟨min ε₁ ε₂, lt_min p₁ p₂, fun s => ⟨fun w i hi => ?_, fun w a b hab hn => ?_, fun w i j hij => ?_⟩⟩
  · show (rc k c₀).1 w (nx i) + _ = (rc k c₀).1 w i + _
    rw [cone_blk hk hc |>.eq w i hi, st_top (bd_lb hk w) hi]
  · have := q₁ (w, a, b) ⟨hab, st_ne (bd_lb hk w) hab hn⟩
    have m1 := min_le_left ε₁ ε₂
    have m0 := lt_min p₁ p₂
    show (rc k c₀).1 w b + _ < (rc k c₀).1 w a + _
    simp only at this
    split_ifs <;> linarith
  · have := q₂ (w, i, j) hij
    have m1 := min_le_right ε₁ ε₂
    have m0 := lt_min p₁ p₂
    show (rc k c₀).2 w j + _ < (rc k c₀).2 w i + _
    simp only at this
    split_ifs <;> linarith
theorem Ps_le_sum_box_vertices {c c₀ : ArchimedeanWhittakerTheory.Par K m} {ε : ℝ} (h1 : ∀ w a, |(c.1 w a).re - (c₀.1 w a).re| ≤ ε)
    (h2 : ∀ w a, |(c.2 w a).re - (c₀.2 w a).re| ≤ ε) (x : ArchimedeanGL₃ K m) :
    AJac0.ArchimedeanLocalProduct (rc k c) x ≤ ∑ s, AJac0.ArchimedeanLocalProduct (boxVertex k (rc k c₀) ε s) x := by
  choose b₁ hb₁ using fun w => UnitaryWhittaker.JacquetIntegralAssembly.exists_ph_le_ph_box_vertex (x.1 w) (ArchimedeanWhittakerTheory.R.st (k w)) (σ := (rc k c).1 w) (σ₀ := (rc k c₀).1 w)
    (δ := fun a => (c.1 w a).re - (c₀.1 w a).re) (fun i => by
      show (c.1 w _).re = (c₀.1 w _).re + _
      ring) (h1 w)
  choose b₂ hb₂ using fun w => UnitaryWhittaker.JacquetIntegralAssembly.exists_ph_le_ph_box_vertex (x.2 w) id (σ := (rc k c).2 w) (σ₀ := (rc k c₀).2 w)
    (δ := fun a => (c.2 w a).re - (c₀.2 w a).re) (fun i => by
      show (c.2 w _).re = (c₀.2 w _).re + _
      simp only [id]
      ring) (h2 w)
  calc _ ≤ AJac0.ArchimedeanLocalProduct (boxVertex k (rc k c₀) ε (b₁, b₂)) x := mul_le_mul (Finset.prod_le_prod₀ (fun w _ => (LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _).le) fun w _ => hb₁ w)
        (Finset.prod_le_prod₀ (fun w _ => (LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _).le) fun w _ => hb₂ w)
        (Finset.prod_nonneg fun w _ => (LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _).le) (Finset.prod_nonneg fun w _ => (LocalHarmonicAnalysis.Lr.L.sphericalFunction_pos _ _).le)
    _ ≤ _ := Finset.single_le_sum (f := fun s => AJac0.ArchimedeanLocalProduct (boxVertex k (rc k c₀) ε s) x) (fun s _ => (AJac0.Ps_pos _ _).le) (Finset.mem_univ _)
theorem continuous_kI : Continuous (kI : ArchimedeanWhittakerTheory.ArchimedeanMaximalCompact K m → ArchimedeanGL₃ K m) := Continuous.prodMk
  (continuous_pi fun w => continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst))
  (continuous_pi fun w => continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd))
theorem kbound {F : ArchimedeanWhittakerTheory.Par K m → ArchimedeanGL₃ K m → ℂ} (hF : Continuous (Function.uncurry F)) {S : Set (ArchimedeanWhittakerTheory.Par K m)} (hS : IsCompact S) (h : ArchimedeanGL₃ K m) :
    ∃ M : ℝ, ∀ c ∈ S, ∀ κ, ‖F c (kI κ * h)‖ ≤ M := by
  have f : Continuous fun p : ArchimedeanWhittakerTheory.Par K m × ArchimedeanWhittakerTheory.ArchimedeanMaximalCompact K m => F p.1 (kI p.2 * h) :=
    hF.comp (continuous_fst.prodMk ((continuous_kI.comp continuous_snd).mul continuous_const))
  obtain ⟨M, hM⟩ := (hS.prod (isCompact_univ (X := ArchimedeanWhittakerTheory.ArchimedeanMaximalCompact K m))).exists_bound_of_continuousOn f.continuousOn
  exact ⟨M, fun c hc κ => hM (c, κ) ⟨hc, mem_univ _⟩⟩
theorem wt_int {κ : ℕ} (h : 0 < κ) : Integrable (wt κ) := by
  refine integrable_Vw.mono' ?_ (.of_forall fun x => ?_)
  · have : Measurable (wt κ) := by unfold wt; fun_prop
    exact this.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (wt_pos _ _).le]
    exact wt_le_decayWeightThreeHalves h x
theorem integrable_prod_wt (k : RP K → Fin m → ℕ) : Integrable fun x : Bk k → ℝ => ∏ p, wt (k p.1.1 p.1.2) (x p) := by
  rw [volume_pi]
  exact Integrable.fintype_prod_dep fun p => wt_int p.2
theorem norm_chB (x : Bk k → ℝ) : ‖chB x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem Inn_hol {F : ArchimedeanWhittakerTheory.Par K m → ArchimedeanGL₃ K m → ℂ} {C : ℝ} (hol : ∀ g, Differentiable ℂ fun c => F c g) (hF : Continuous (Function.uncurry F))
    (hC : ∀ c (x : Bk k → ℝ) g S, (∀ κ, ‖F c (kI κ * g)‖ ≤ S) → ‖F c (BlockLowerUnipotent k x * g)‖ ≤ C * S * ∏ p : Bk k, wt (k p.1.1 p.1.2) (x p))
    (h : ArchimedeanGL₃ K m) : Differentiable ℂ fun c => BlockIntegral₂ k (F c) h := by
  have cf : ∀ c, Continuous (F c) := fun c => hF.comp (continuous_const.prodMk continuous_id)
  rw [← differentiableOn_univ]
  refine ArchimedeanWhittakerTheory.holInt isOpen_univ (fun c (x : Bk k → ℝ) => F c (BlockLowerUnipotent k x * h) * chB x)
    (.of_forall fun x => ((hol _).mul_const _).differentiableOn)
    (fun c _ => (((cf c).comp (continuous_LI.mul continuous_const)).mul continuous_chB).aestronglyMeasurable) fun c₀ _ => ?_
  obtain ⟨M, hM⟩ := kbound hF (isCompact_closedBall c₀ 1) h
  refine ⟨_, Metric.closedBall_mem_nhds c₀ one_pos, fun x => C * M * ∏ p : Bk k, wt (k p.1.1 p.1.2) (x p), (integrable_prod_wt k).const_mul _, .of_forall fun x c hc => ?_⟩
  rw [norm_mul, norm_chB, mul_one]
  exact hC c x h M (hM c hc)
theorem Inn_meas {f : ArchimedeanGL₃ K m → ℂ} (hf : Continuous f) (g : ArchimedeanGL₃ K m) :
    StronglyMeasurable fun u : ArchUnipotent K m => BlockIntegral₂ k f (ArchimedeanAntidiagonal K m * u.1 * g) := by
  have c : Continuous (Function.uncurry fun (u : ArchUnipotent K m) (x : Bk k → ℝ) => f (BlockLowerUnipotent k x * (ArchimedeanAntidiagonal K m * u.1 * g)) * chB x) :=
    (hf.comp ((continuous_LI.comp continuous_snd).mul ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_const))).mul
      (continuous_chB.comp continuous_snd)
  exact c.stronglyMeasurable.integral_prod_right
end UnitaryWhittaker.JacquetIntegralAssembly
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.JacquetIntegralAssembly
open SymplecticTransfer AutomorphicRepresentationsGL AJacB LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open AJac0 (Sg)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {k : RP K → Fin m → ℕ}
def Gd (k : RP K → Fin m → ℕ) (f : ArchimedeanGL₃ K m → ℂ) (g : ArchimedeanGL₃ K m) (u : ArchUnipotent K m) : ℂ :=
  (cube (xs k u.1) : ℂ) * BlockIntegral₂ k f (ArchimedeanAntidiagonal K m * u.1 * g) * conj (cb false u.1)
theorem norm_Gd_le (hk : IsDiscreteSeriesBlockData k) {f : ArchimedeanGL₃ K m → ℂ} {A : ℝ} {σ : Sg K m} (hb : ∀ h, ‖BlockIntegral₂ k f h‖ ≤ A * AJac0.ArchimedeanLocalProduct σ (sI hk * h)) (g : ArchimedeanGL₃ K m) (u : ArchUnipotent K m) :
    ‖Gd k f g u‖ ≤ A * (cube (xs k u.1) * AJac0.ArchimedeanLocalProduct σ (sI hk * (ArchimedeanAntidiagonal K m * u.1 * g))) := by
  rw [Gd, norm_mul, norm_mul, RCLike.norm_conj, norm_unipotentCharacter, mul_one, Complex.norm_real, Real.norm_of_nonneg (cube_nn _)]
  calc _ ≤ cube (xs k u.1) * (A * AJac0.ArchimedeanLocalProduct σ (sI hk * (ArchimedeanAntidiagonal K m * u.1 * g))) := mul_le_mul_of_nonneg_left (hb _) (cube_nn _)
    _ = _ := by ring
theorem aestronglyMeasurable_Gd (lN : Measure (ArchUnipotent K m)) {f : ArchimedeanGL₃ K m → ℂ} (hf : Continuous f) (g : ArchimedeanGL₃ K m) : AEStronglyMeasurable (Gd k f g) lN := by
  have cc : Continuous fun u : ArchUnipotent K m => conj (cb false u.1) :=
    Complex.continuous_conj.comp ((RankinSelbergTheory.A1.continuous_cb false).comp continuous_subtype_val)
  have mx : Measurable fun u : ArchUnipotent K m => (cube (xs k u.1) : ℂ) :=
    Complex.measurable_ofReal.comp (cube_meas.comp (continuous_xs.comp continuous_subtype_val).measurable)
  exact (mx.aestronglyMeasurable.mul (Inn_meas hf g).aestronglyMeasurable).mul cc.aestronglyMeasurable
theorem intN (lN : Measure (ArchUnipotent K m)) [lN.IsHaarMeasure] {f : ArchUnipotent K m → ℝ} (h : Integrable f (lY K m)) : Integrable f lN := by
  obtain ⟨c, _, rfl⟩ := haar_eq lN
  exact h.smul_measure_nnreal
theorem re_close {c c₀ : ArchimedeanWhittakerTheory.Par K m} {ε : ℝ} (h : dist c c₀ ≤ ε) :
    (∀ w a, |(c.1 w a).re - (c₀.1 w a).re| ≤ ε) ∧ ∀ w a, |(c.2 w a).re - (c₀.2 w a).re| ≤ ε := by
  rw [dist_eq_norm] at h
  refine ⟨fun w a => ?_, fun w a => ?_⟩
  · rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (((norm_le_pi_norm ((c - c₀).1 w) a).trans ((norm_le_pi_norm (c - c₀).1 w).trans (norm_fst_le _))).trans h)
  · rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (((norm_le_pi_norm ((c - c₀).2 w) a).trans ((norm_le_pi_norm (c - c₀).2 w).trans (norm_snd_le _))).trans h)
end UnitaryWhittaker.JacquetIntegralAssembly
namespace UnitaryWhittaker
open SymplecticTransfer AutomorphicRepresentationsGL AJacB LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R JacquetIntegralAssembly
theorem jacquet_integral_assembly : BlockJacquetIntegralAssembly := by
  intro hI hO h0 K _ _ m lN e l k F hlN hk hpar hS hol hF
  obtain ⟨C, C0, hC⟩ := hI K m e l k hk hpar
  have cf : ∀ c, Continuous (F c) := fun c => hF.comp (continuous_const.prodMk continuous_id)
  have h1 := fun c => (hC c (F c) (hS c).1 (hS c).2).1
  have h2 := fun c => (hC c (F c) (hS c).1 (hS c).2).2
  have iH : ∀ h, Differentiable ℂ fun c => BlockIntegral₂ k (F c) h := Inn_hol hol hF h1
  have kb : ∀ {c M}, (∀ c' ∈ ({c} : Set (ArchimedeanWhittakerTheory.Par K m)), ∀ κ, ‖F c' (kI κ * 1)‖ ≤ M) → ∀ κ, ‖F c (kI κ)‖ ≤ M :=
    fun {c M} h κ => by simpa using h c rfl κ
  refine ⟨fun c g => ∫ u, Gd k (F c) g u ∂lN, fun g => ?_, fun c hc hb => ?_, fun c hc => ?_⟩
  · refine ArchimedeanWhittakerTheory.holInt cone_open (fun c u => Gd k (F c) g u) (.of_forall fun u => ?_) (fun c _ => aestronglyMeasurable_Gd lN (cf c) g) fun c₀ h₀ => ?_
    · exact (((iH _).const_mul _).mul_const _).differentiableOn
    · obtain ⟨ε, ε0, hε⟩ := box_ex hk h₀
      obtain ⟨M, hM⟩ := kbound hF (isCompact_closedBall c₀ (min 1 ε)) 1
      have B : ∀ s, Integrable (fun u : ArchUnipotent K m => cube (xs k u.1) * AJac0.ArchimedeanLocalProduct (boxVertex k (rc k c₀) ε s) (sI hk * (ArchimedeanAntidiagonal K m * u.1 * g))) (lY K m) :=
        fun s => ((integral_cube_mul_Ps hO hk (hε s)).choose_spec.2 g).1
      refine ⟨_, Metric.closedBall_mem_nhds c₀ (lt_min one_pos ε0),
        fun u => C * M * ∑ s, cube (xs k u.1) * AJac0.ArchimedeanLocalProduct (boxVertex k (rc k c₀) ε s) (sI hk * (ArchimedeanAntidiagonal K m * u.1 * g)),
        (intN lN (integrable_finsetSum _ fun s _ => B s)).const_mul _, .of_forall fun u c hc => ?_⟩
      have hM' : ∀ κ, ‖F c (kI κ)‖ ≤ M := fun κ => by simpa using hM c hc κ
      have M0 : 0 ≤ M := (norm_nonneg _).trans (hM' (fun _ => 1, fun _ => 1))
      have cl := re_close ((Metric.mem_closedBall.1 hc).trans (min_le_right 1 ε))
      refine (norm_Gd_le hk (h2 c M hM') g u).trans ?_
      beta_reduce
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Ps_le_sum_box_vertices cl.1 cl.2 _) (cube_nn _)) (mul_nonneg C0 M0)
  · funext g
    obtain ⟨M, hM⟩ := kbound hF (isCompact_singleton (x := c)) 1
    obtain ⟨_, ev⟩ := h0 K m lN hlN (bp k c) hb
    exact ident lN hk g (ev.self_of_nhds e l (F c) M (hS c).1 (kb hM) g).1
  · obtain ⟨M, hM⟩ := kbound hF (isCompact_singleton (x := c)) 1
    obtain ⟨T, T0, hT⟩ := integral_cube_mul_Ps hO hk (cone_blk hk hc)
    obtain ⟨c', _, rfl⟩ := haar_eq lN
    refine ⟨c' * (C * M * T), fun g => ?_⟩
    have i := (hT g).1
    calc ‖∫ u, Gd k (F c) g u ∂(c' • lY K m)‖
        ≤ ∫ u : ArchUnipotent K m, C * M * (cube (xs k u.1) * AJac0.ArchimedeanLocalProduct (rc k c) (sI hk * (ArchimedeanAntidiagonal K m * u.1 * g))) ∂(c' • lY K m) :=
          norm_integral_le_of_norm_le ((i.const_mul _).smul_measure_nnreal) (.of_forall fun u => norm_Gd_le hk (h2 c M (kb hM)) g u)
      _ = c' * (C * M * (AJac0.ArchimedeanLocalProduct (AJac0.rv (rc k c)) g * T)) := by
          rw [integral_smul_nnreal_measure, integral_const_mul, (hT g).2, NNReal.smul_def, smul_eq_mul]
      _ = _ := by
          have : phI (cn k c) g = AJac0.ArchimedeanLocalProduct (AJac0.rv (rc k c)) g := rfl
          rw [this]; ring
end UnitaryWhittaker
end
end
