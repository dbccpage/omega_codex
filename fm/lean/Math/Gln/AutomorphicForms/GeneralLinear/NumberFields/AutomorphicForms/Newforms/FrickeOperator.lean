import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.FrickeSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.GlobalLeastLevel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.GlobalWhittaker

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF ex0 muM)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong HasScalarZetaCoefficients Rep aJ Au)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl)
namespace Fricke
open DualFactorisationAtPlaces (transposeInv_mul_eq map_transposeInv_eq map_longWeyl)
open HermiteNormalFormExistence
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {v : Pl k}

theorem dual {F : CuspEigenformOfRank k m} {φ : G k (m + 1) → ℂ} (h : InCuspidalClass F.f φ) (x) : IsCuspForm (fun g => φ (transposeInverse₃ g * x)) ∧ (∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M fun g => φ (transposeInverse₃ g * x)) ∧
    ∀ᶠ v in cofinite, ∃ a, Sat v F.φ a ∧ Sat v (fun g => φ (transposeInverse₃ g * x)) (a.map (·⁻¹)) := by
  obtain ⟨c, s, M, hM, l⟩ := s_ClassAdmissibility_St_clX k F.f φ x h
  have cusp := adelicAnalysis_cusp_holds k (m + 1)
  refine ⟨(cusp _).2 (c.cont.comp InverseTranspose₂.continuous_inverseTranspose₄) (s_GodementJacquet_St_iota k _ _ c.cont ((cusp _).1 c)) (fun z => (c.cen z⁻¹).imp fun b hb g => ?_)
    (c.bdd.imp fun _ b _ => b _) fun z => c.ne (funext fun g => ?_), ⟨M, hM, s_ArchimedeanConverse_levelOfDualFunction k _ M _ l⟩,
    s.mono fun v ⟨a, h1, h2⟩ => ⟨a, h1, s_GammaMultiplicativity_dualSatakeParametersInverse k _ v _ a h2 (EigenvectorSatakeParameters.sat_ne c.ne h2)⟩⟩
  · rw [transposeInv_mul_eq, SecondSeriesSummability.transposeInv_scalar]
    exact hb _
  · simpa [HermiteCosetSurjectivity.transposeInv_transposeInv₅] using congrFun z (transposeInverse₃ g)

theorem conj_int {K : Type} [NormedField K] {t : Kˣ} (t1 : ‖t.val‖ ≤ 1) {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (h : HasIntegralEntries₆ A) (l : IsLastRowNearIdentity ‖t.val‖ A) :
    HasIntegralEntries₆ ((blockScalarDiagonal m t).inv * Aᵀ * (blockScalarDiagonal m t).val) ∧ IsLastRowNearIdentity ‖t.val‖ ((blockScalarDiagonal m t).inv * Aᵀ * (blockScalarDiagonal m t).val) := by
  have t0 := norm_pos_iff.2 t.ne_zero
  have la : ∀ a : Fin (m + 1), ¬ a.val < m → a = Fin.last m := fun a ha => Fin.eq_last_of_not_lt ha
  constructor
  · intro a b
    simp only [blockScalarDiagonal, mul_diagonal, diagonal_mul, transpose_apply, Units.val_inv_eq_inv_val]
    split_ifs with ha hb hb
    · rw [mul_right_comm, inv_mul_cancel₀ t.ne_zero, one_mul]; exact h b a
    · have := l a
      rw [Matrix.sub_apply, one_apply_ne (by rintro rfl; simp at ha), sub_zero] at this
      rwa [la b hb, mul_one, norm_mul, norm_inv, inv_mul_le_one₀ t0]
    · rw [one_mul, norm_mul]; exact (mul_le_of_le_one_left t0.le (h b a)).trans t1
    · simpa using h b a
  · intro b
    simp only [blockScalarDiagonal, Matrix.sub_apply, mul_diagonal, diagonal_mul, transpose_apply, Fin.val_last, lt_irrefl, ite_false, one_mul]
    split_ifs with hb
    · rw [one_apply_ne (by rintro rfl; simp at hb), sub_zero, norm_mul]
      exact mul_le_of_le_one_left t0.le (h _ _)
    · rw [la b hb, mul_one]; exact l _

theorem conj_K1 {K : Type} [NormedField K] [IsUltrametricDist K] {t : Kˣ} (t1 : ‖t.val‖ ≤ 1) {κ : GL (Fin (m + 1)) K} (h : CongruenceMatrixGroup ‖t.val‖ κ) : CongruenceMatrixGroup ‖t.val‖ ((blockScalarDiagonal m t)⁻¹ * transposeInverse₃ κ * blockScalarDiagonal m t) := by
  have a := conj_int t1 h.inv.1.1 h.inv.2
  have b := (conj_int t1 h.1.1 h.2).1
  rw [mul_assoc] at b
  exact ⟨⟨a.1, b⟩, a.2⟩

theorem fix {l : ℕ} {φ : G k (m + 1) → ℂ} (h : Fix v l φ) {x} {t : (kv v)ˣ} (hx : gv v x = blockScalarDiagonal m t) (ht : ‖t.val‖ = (q v ^ l)⁻¹) : Fix v l fun g => φ (transposeInverse₃ g * x) := by
  intro ϖ u κ hκ r g
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  rw [← Base.pow u] at ht
  have t1 : ‖t.val‖ ≤ 1 := by simpa [ht] using Base.pow_le u l.zero_le
  have K : CongruenceMatrixGroup ‖t.val‖ κ := ⟨⟨fun a b => ((C.ko v κ).1 hκ a b).1, fun a b => ((C.ko v κ).1 hκ a b).2⟩, ht ▸ Base.row_iff.1 r⟩
  have a := conj_K1 t1 K
  have e : finitePlaceEmbedding v (transposeInverse₃ κ) * x = x * finitePlaceEmbedding v ((blockScalarDiagonal m t)⁻¹ * transposeInverse₃ κ * blockScalarDiagonal m t) := C.ext _ _ (by simp only [map_mul, (C.jF _ _).1, mul_one, one_mul]) fun w => by
    by_cases e : w = v
    · subst e; rw [map_mul, map_mul (gv w), (C.jF _ _).2.1, (C.jF _ _).2.1, hx]; group
    · rw [map_mul, map_mul (gv w), (C.jF _ _).2.2 w e, (C.jF _ _).2.2 w e, mul_one, one_mul]
  beta_reduce
  rw [transposeInv_mul_eq, InverseTranspose₂.inverseTranspose_jFin adelicAnalysis_aux_three_holds, mul_assoc, e, ← mul_assoc]
  rw [ht] at a
  exact h ϖ u _ ((C.ko v _).2 fun i j => ⟨a.1.1 i j, a.1.2 i j⟩) (Base.row_iff.2 a.2) _

theorem le (least : St_least) {F F' : CuspEigenformOfRank k m} (s : ∀ᶠ v in cofinite, ∃ a, Sat v F.φ a ∧ Sat v F'.φ (a.map (·⁻¹))) (L : Loc F v) (L' : Loc F' v) : L'.a ≤ L.a := by
  obtain ⟨-, U, U0, hU, V⟩ := s_space k m F
  obtain ⟨-, U', U0', hU', V'⟩ := s_space k m F'
  have l := least k m F v L
  obtain ⟨φ, h, h0, x⟩ := (l.2 U (hU v) U0 L.a.toNat).2 (Int.self_le_toNat _)
  obtain ⟨c, M, s'⟩ := dual (((V φ).1 h).resolve_left h0) (finitePlaceEmbedding v (blockScalarDiagonal m (L.ϖ ^ L.a.toNat)))
  rw [← Int.toNat_of_nonneg l.1]
  refine ((least k m F' v L').2 U' (hU' v) U0' _).1 ⟨_, (V' _).2 (.inr ⟨c, ?_, M⟩), c.ne, fix x ((adelicAnalysis_aux_three_holds k _).jF _ _).2.1 (Base.pow L.unif _)⟩
  filter_upwards [s, s'] with v ⟨a, h1, h2⟩ ⟨a', h1', h2'⟩
  exact ⟨_, h2, satake_parameters_unique k v _ _ a' a F.cusp.ne h1' h1 ▸ h2'⟩

variable {F : CuspEigenformOfRank k m} (L : Loc F v) {φ : G k (m + 1) → ℂ} {w z : ℂ}

theorem scalar (h : InCuspidalClass F.f φ) (δ : (kv v)ˣ) : ∃ z ≠ (0 : ℂ), R v (blockScalarDiagonal (m + 1) δ) φ = z • φ := by
  obtain ⟨z, hz⟩ := GammaTorusCharacterStage.cuspForm_central_eigen h.1 δ
  exact ⟨z, fun z0 => h.1.ne (funext fun g => by
    have := hz (g * (finitePlaceEmbedding v (blockScalarDiagonal (m + 1) δ))⁻¹)
    rwa [z0, zero_mul, inv_mul_cancel_right] at this), funext hz⟩

theorem one (sum : St_sum) (h : L.New φ) (h0 : φ ≠ 0) (r : L.Root φ w z) (a : L.a = 0) (d : ‖L.δ.val‖ = 1) : w = 1 := by
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  have := sum k m F v L φ w z {1} h r fun κ => ⟨1, ⟨by simp, fun i => ?_⟩, fun b hb => by simpa using hb.1⟩
  · have e : R v (L.g₀ 0) φ = φ := funext <| h.2 _ L.unif _ (MirabolicFactorization.diagonalUnits_mem_maximalCompact C v _ fun i => by simp [d]) fun b => by
      rw [a, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by split_ifs <;> simp))
      simp only [Loc.g₀, dg, diagonal_apply]
      split_ifs <;> simp [d]
    have p := L.dif.2.one (-L.δ.val) (by simp)
    simp only [a, Int.toNat_zero, Finset.sum_singleton, OneMemClass.coe_one, one_mul, e, Units.val_one, one_apply_eq, pow_zero, mul_one, div_one, p, zero_mul, one_smul] at this
    exact smul_left_injective ℂ h0 (this.trans (one_smul _ _).symm)
  · rw [a, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · simpa using ((C.ko v _).1 κ.2 i _).1
    · simpa using ((C.ko v _).1 (one_mem _) i _).1

theorem step (chain : St_chain) (c : InCuspidalClass F.f φ) (h : L.New φ) (r : L.Root φ w z) {δ t : (kv v)ˣ} (hδ : ‖δ.val‖ = ‖L.δ.val‖) (ht : od t.val = L.a) {y} (hy : gv v y = 1) :
    co 1 0 φ (y * finitePlaceEmbedding v (wl (m + 1) * transposeInverse₃ (dg fun i => δ ^ (m - i.val)) * blockScalarDiagonal m t)) = w ^ m * co 1 0 φ (y * finitePlaceEmbedding v (dg fun i => δ ^ (m - i.val))) := by
  have B := s_base k m F v L
  obtain ⟨z, z0, hz⟩ := scalar c δ
  obtain ⟨W, hW⟩ := B.existsWhittakerLinearMap 1
  have := chain k m F v { L with δ := δ, dif := hδ ▸ L.dif } φ w z y h ⟨r.1, hz⟩ hy
  have ce : ∀ (j : ℕ) g, co 1 0 φ (g * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) δ ^ j)) = z ^ j * co 1 0 φ g := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro g
      have := congrFun (B.whittaker_translate 1 (blockScalarDiagonal (m + 1) δ) φ) (g * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) δ ^ j))
      rw [hz, ← hW _ ((Base.sp F).smul_mem z h.1), map_smul, hW _ h.1, R, mul_assoc, ← map_mul, ← pow_succ, Pi.smul_apply, ih] at this
      rw [← this, pow_succ', mul_assoc, smul_eq_mul]
  have dd : ∀ (i : ℕ) (s : (kv v)ˣ), (blockScalarDiagonal i s : GL (Fin (m + 1)) (kv v)) = dg fun a => if a.val < i then s else 1 := fun i s => Units.ext (by simp [blockScalarDiagonal, dg, apply_ite Units.val])
  have dp : ∀ j : ℕ, (blockScalarDiagonal (m + 1) δ ^ j : GL (Fin (m + 1)) (kv v)) = dg fun _ => δ ^ j := fun j => Units.ext (by simp [blockScalarDiagonal, dg, diagonal_pow, Fin.is_le, Pi.pow_def])
  have e : (dg fun i => δ ^ (m - i.val)) * wl (m + 1) * blockScalarDiagonal m (L.ϖ ^ L.a) = wl (m + 1) * transposeInverse₃ (dg fun i => δ ^ (m - i.val)) * blockScalarDiagonal m (L.ϖ ^ L.a) * blockScalarDiagonal (m + 1) δ ^ m := by
    rw [mul_assoc _ (blockScalarDiagonal m _), ← (Commute.pow_left (FiniteTemperedness_ptF.scalar_mul_comm_gl₂ δ _) m).eq, ← mul_assoc, dp, ConverseTheoremData.transposeInv_diagonalGL, mul_assoc (wl _), ← MirabolicFactorization.diagonalUnits_mul₇,
      TranslatesOfBigCell.longestElement_mul_diagonal]
    congr 3
    funext i
    rw [Pi.mul_apply, Pi.inv_apply, eq_inv_mul_iff_mul_eq, ← pow_add, Fin.val_rev]
    congr 1; omega
  refine mul_left_cancel₀ (pow_ne_zero m z0) ?_
  rw [← mul_assoc, ← mul_pow, ← this, e, map_mul _ _ (_ ^ m), ← mul_assoc, ce, map_mul _ _ (blockScalarDiagonal _ _), map_mul _ _ (blockScalarDiagonal _ _), ← mul_assoc, ← mul_assoc, dd, dd]
  refine congrArg _ (NewformWhittakerFunction.unit B h.2 1 _ _ (fun i => ?_) (by simp) _)
  split_ifs
  exacts [ht ▸ NewformWhittakerFunction.norm_eq_norm_uniformizer_zpow_order L t, rfl]

end Fricke
open Fricke DualFactorisationAtPlaces

theorem s_fricke (least : St_least) (new : St_new) (sum : St_sum) (chain : St_chain) : St_fricke := fun k _ _ _ m F L D N w z hD N1 h => by
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  have B := fun v => s_base k m F v (L v)
  have := (numberFieldPlaces_residueCard_holds k).2.1
  have c : InCuspidalClass F.f F.φ := (h (Classical.arbitrary _)).2.1.1.resolve_left F.cusp.ne
  obtain ⟨𝔠, h𝔠⟩ := s_gFin least k m F L
  obtain ⟨cu, M, s⟩ := dual c (blockScalarDiagonal m N)
  have gd : ∀ v, gv v (blockScalarDiagonal m N : G k (m + 1)) = blockScalarDiagonal m (Units.map (pv v).toMonoidHom N) := fun v => ScalarLocalEmbedding.map_partialDiagonal _ _ _ _
  have a0 : ∀ᶠ v in cofinite, (L v).a = 0 := (𝔠.support.eventually_cofinite_notMem).mono fun v hv => by rw [← h𝔠, Finsupp.notMem_support_iff.1 hv]; rfl
  have w1 : ∀ᶠ v in cofinite, w v = 1 := by
    filter_upwards [a0, (adelic_analysis_basis_statement k).ae D.val] with v a d
    refine one (L v) sum (h v).2.1 F.cusp.ne (h v).2.2 a (le_antisymm ((B v).dif D hD ▸ d) ?_)
    exact (L v).dif.1 ▸ one_le_pow₀ (B v).q1.le
  refine ⟨⟨_, cu, s.mono fun v ⟨a, _, x⟩ => ⟨_, x⟩⟩, fun _ => rfl, fun v L' => ?_, ?_, fun g => ?_⟩
  · have e := (le least s (L v) L').antisymm (le least (s.mono fun v ⟨a, x, y⟩ => ⟨_, y, by simpa using x⟩) L' (L v))
    refine ⟨e, .inr ⟨cu, s.mono fun v ⟨a, _, x⟩ => ⟨_, x, x⟩, M⟩, ?_⟩
    rw [e]
    refine fix (h v).2.1.2 (gd v) ((NewformWhittakerFunction.norm_eq_norm_uniformizer_zpow_order (L v) _).trans ?_)
    rw [show od (Units.map (pv v).toMonoidHom N).val = _ from (h v).1, ← h𝔠, zpow_natCast, Units.val_pow_eq_pow_val, (B v).pow, Int.toNat_natCast]
  · filter_upwards [w1, a0, s] with v x y ⟨a, h1, h2⟩
    exact ⟨x, satake_parameters_unique k v _ _ _ _ F.cusp.ne h1 (((new k m F v (L v)).2 _ (h v).2.1 F.cusp.ne).2.1 y) ▸ h2⟩
  have hΔ : glInfiniteComponent (dg fun i => D ^ (m - i.val) : G k (m + 1)) = 1 := QuotientMeasureTorusModulus.infComponent_diagonalGL_of_infPart_eq_one _ fun i => by simp [hD.1]
  have hN : glInfiniteComponent (blockScalarDiagonal m N : G k (m + 1)) = 1 := (RationalCentre₂.map_blockScalar _ _ _ _ 1 N1).trans (Units.ext (by simp [blockScalarDiagonal]))
  have gi : ∀ y : G k (m + 1), glInfiniteComponent (transposeInverse₃ y) = transposeInverse₃ (glInfiniteComponent y) := map_transposeInv_eq _
  have gt : ∀ v (y : G k (m + 1)), gv v (transposeInverse₃ y) = transposeInverse₃ (gv v y) := fun v => map_transposeInv_eq _
  have wi : glInfiniteComponent (wl (m + 1) : G k (m + 1)) = wl (m + 1) := map_longWeyl _
  have wv : ∀ v, gv v (wl (m + 1) : G k (m + 1)) = wl (m + 1) := fun v => map_longWeyl _
  have t1 := @ParameterListDuality.transpose_inv_one_of_commRing
  have f := eventually_cofinite.1 w1
  obtain ⟨S, hS, e⟩ := NewformWhittakerFunction.glob L B c (𝔫 := 𝔠) (fun v => by simpa [← h𝔠] using (h v).2.1.2)
    (x := (jE (wl (m + 1)))⁻¹ * wl (m + 1) * transposeInverse₃ (dg fun i => D ^ (m - i.val)) * blockScalarDiagonal m N) (by simp [hΔ, hN, gi, wi, t1, (C.jE _).1]) hΔ (fun v => w v ^ m) (fun v y hy => by
      have := step (L v) chain c (h v).2.1 (h v).2.2 (δ := Units.map (pv v).toMonoidHom D) (t := Units.map (pv v).toMonoidHom N) ((B v).dif D hD) (h v).1 hy
      simpa only [map_mul (gv v), map_inv, (C.jE _).2, inv_one, one_mul, wv, gt, gd, MirabolicFactorization.localComponent_diagonalUnits, map_pow] using this) f.toFinset
  have cx := s_ClassAdmissibility_St_clX k F.f F.φ (blockScalarDiagonal m N) c
  refine (s_GammaMultiplicativity_whittakerOfDualFunction k _ (-1) _ cx.1.cont (fun γ g _ => cx.1.inv γ g) _).1.trans ?_
  rw [neg_neg, (s_Rw_St_co1 k _ 1).rt, finprod_eq_prod_of_mulSupport_subset _ fun v hv => hS (f.mem_toFinset.2 hv), ← Finset.prod_pow, ← e]
  exact congrArg _ (C.ext _ _ (by simp [hΔ, hN, gi, wi, t1, (C.jE _).1]) fun v => by simp [gt, wv, (C.jE _).2])

end GeneralLinearForms.Newforms
