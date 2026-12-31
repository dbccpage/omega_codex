import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.VectorLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.Gauge
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.SameField.CharactersOfDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalIntegralGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g2 GeneralLinearForms.Proofs₂.TestFunctionGauge GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ} {d : GivenVectorRankinSelbergData k m n} {c : RankinSelbergChoices k m n}

theorem vector_norm_le_and_level (hfmT : TranslateMeanProperties) (hC : St_cmp) (hR : AllRightTranslationProperties) (hd : d.Ok) (hcc : c.Ok d) (x : Fin m → EE k) :
    IsInvariantRationalUnipotentFromRow n (c.T (c.vv x)) ∧ IsSmoothVector₃ (c.T (c.vv x)) ∧ (∀ N, pN N (c.T (c.vv x)) ≤ pN N (c.vv x)) ∧ ‖c.T (c.vv x)‖ ≤ ‖c.vv x‖ ∧
      IsIntegralAdele₂ (d.X.ιu (c.M ^ c.e * d.Mv)).val ∧ Lev Set.univ (d.X.ιu (c.M ^ c.e * d.Mv)) (c.T (c.vv x)) := by
  have FT := hfmT k k n d.X.toExt d.S (c.M ^ c.e) c.T hcc.kf.1
  have hxV := (hcc.ki.mem x).1
  have hMe : IsModulus₂ (d.S : Set (Pl k)) (c.M ^ c.e) := L_c69.isModulus_pow₂ hcc.compatibleChoice.md c.e
  have hcard : ∀ u ∉ placesOver₉ k (d.S : Set (Pl k)), True := fun _ _ => trivial
  have hK := hcc.kf.2 _ (hV hd hcc _ hxV).1 (hV hd hcc _ hxV).2
  have hinv : IsInvariantRationalUnipotentFromRow n (c.T (c.vv x)) := by
    obtain ⟨J, i, y, a, h1, -, -⟩ := hcc.kf.1
    intro γ g hγ
    rw [h1]
    simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply,
      BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul, (hR k n).app, mul_assoc]
    exact Finset.sum_congr rfl fun j _ => by rw [(hV hd hcc _ hxV).1 γ _ hγ]
  refine ⟨hinv, (FT.2.2.2.1 _ (hcc.ki.mem x).2).1, (FT.2.2.2.1 _ (hcc.ki.mem x).2).2, ?_, ?_, ?_⟩
  · exact (c.T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) FT.1)
  · rw [UnequalRankTestFamily.ideleEmbedding_apply_of_id d.X.toExt hd.id, Units.val_mul]
    exact fun u => by rw [map_mul, norm_mul]; exact mul_le_one₀ (hMe.2.1 u) (norm_nonneg _) (hd.mdv.2.1 u)
  · rw [UnequalRankTestFamily.ideleEmbedding_apply_of_id d.X.toExt hd.id]
    refine (hC k n).lev Set.univ _ _ (c.T (c.vv x)).continuous fun u _ => ?_
    intro y g hy
    by_cases hu : u ∈ (d.S : Set (Pl k))
    · have h1 := hK.1
      rw [UnequalRankTestFamily.placesOver_self_unequalRankLemmas, UnequalRankTestFamily.ideleEmbedding_apply_of_id d.X.toExt hd.id] at h1
      exact h1 y g (ForcedZeros_Lib_g2.near_mono hy (Set.singleton_subset_iff.2 hu) (nmul_le_left _ _ hd.mdv.2.1))
    · have hOff : Off (d.S : Set (Pl k)) y := fun w hw => hy.2.1 w (by
        rw [UnequalRankTestFamily.placesOver_self_unequalRankLemmas] at hw
        intro he; rw [Set.mem_singleton_iff] at he; exact hu (he ▸ hw))
      have hn : Near Set.univ 0 (d.M₁ * d.Mv) y := L_c69.near_univ hy fun w hw => by
        rw [Set.mem_singleton_iff] at hw; subst hw
        rw [Units.val_mul, Units.val_mul, map_mul, map_mul, norm_mul, norm_mul, hMe.2.2 w hu, hd.md.2.2 w hu]
      have hw : RightTranslationOperator₂ y (c.vv x) = c.vv x := by
        ext z'
        rw [(hR k n).app]
        exact lev_univ hC hd _ hxV _ _ hn
      have c0 := congrArg (fun L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => L (c.vv x)) (FT.2.2.1 _ hOff)
      have c' : c.T (RightTranslationOperator₂ y (c.vv x)) = RightTranslationOperator₂ y (c.T (c.vv x)) := c0
      rw [← (hR k n).app, ← c', hw]

theorem bound1' (hmat : St_mat) (hfmT : TranslateMeanProperties) (hC' : St_cmp) (hR : AllRightTranslationProperties) (hext : ExtensionEmbeddingProperties d.X.toExt d.h) (hd : d.Ok) (hcc : c.Ok d)
    (C : ℝ) (hC : 1 ≤ C) (M₀' : (Ad k)ˣ) (N N' : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (HB : ∀ (w : AdelicBoundedContinuous k n) (M₂ : (Ad k)ˣ) (p : ℕ) (y o : G k n) (t : Fin n → (Ad k)ˣ), IsInvariantRationalUnipotentFromRow n w → IsSmoothVector₃ w → IsIntegralAdele₂ M₂.val →
      Lev Set.univ M₂ w → Uni y → o ∈ BoundedEntriesSet₂ C → ‖co d.X.c p w (y * dg t * o)‖ ≤
        B * (‖w‖ + pN N' w) * ∏ i : Fin n with p ≤ i.val ∧ i.val + 1 < n, gz N (M₀' * M₂) (rt t i).val)
    (Kv Cp : ℝ) (hKv : ∀ x, ‖c.vv x‖ ≤ Kv) (hCp : ∀ x, pN N' (c.vv x) ≤ Cp) (N₀ : ℕ) (hN₀ : N₀ ≠ 0)
    (hc1 : IsIntegralAdele₂ ((N₀ : Ad k) * (M₀'⁻¹).val))
    (hc2 : IsIntegralAdele₂ ((N₀ : Ad k) * (M₀'⁻¹ * (if hm : m < n then d.t' ⟨m, hm⟩ else 1)).val))
    (p : ℕ) (x : Fin m → EE k) (y o : G k m) (s : Fin m → (Ad k)ˣ) (hy : Uni y) (ho : o ∈ BoundedEntriesSet₂ C) :
    ‖co d.X.c p (c.T (c.vv x)) (d.X.j d.h (y * dg s * o) * tau m d.t')‖ ≤
      B * (Kv + Cp) * ∏ i : Fin m with p ≤ i.val ∧ i.val + 1 < n, gz N (natCastIdele k N₀ hN₀ * (c.M ^ c.e * d.Mv)) (rt s i).val := by
  have hw := vector_norm_le_and_level hfmT hC' hR hd hcc x
  have e1 : d.X.j d.h (y * dg s * o) * tau m d.t' = d.X.j d.h y * dg (sp d.X.ι s d.t') * d.X.j d.h o := by
    rw [map_mul, map_mul, mul_assoc]
    have a1 : d.X.j d.h o * tau m d.t' = tau m d.t' * d.X.j d.h o := up_comm hmat d.h _ d.t'
    have a2 : d.X.j d.h (dg s) * tau m d.t' = dg (sp d.X.ι s d.t') := blockEmbedding_map_diagonal_mul_diagonal hmat d.h d.X.ι s d.t'
    rw [a1, ← mul_assoc, mul_assoc (d.X.j d.h y), a2]
  rw [e1]
  have b := HB (c.T (c.vv x)) (d.X.ιu (c.M ^ c.e * d.Mv)) p (d.X.j d.h y) (d.X.j d.h o) (sp d.X.ι s d.t') hw.1 hw.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2
    (uni_up hmat d.h d.X.ι y hy) (hext.om C hC o ho)
  have htm : pinf (if hm : m < n then d.t' ⟨m, hm⟩ else 1 : (Ad k)ˣ).val = 1 := by
    split_ifs with hm
    · exact (base_placesOver hd ⟨m, hm⟩).1
    · rw [Units.val_one, map_one]
  refine b.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hw.2.2.2.1.trans (hKv x)) ((hw.2.2.1 N').trans (hCp x))) hB) ?_
    (Finset.prod_nonneg fun _ _ => decayWeight_nonneg₃ _ _ _)
    (mul_nonneg hB (add_nonneg ((norm_nonneg _).trans (hKv x)) ((smoothSeminorm_nonneg _ _).trans (hCp x)))))
  refine (prod_pad d.h (fun i => gz N (M₀' * d.X.ιu (c.M ^ c.e * d.Mv)) (rt (sp d.X.ι s d.t') i).val) (fun j => p ≤ j ∧ j + 1 < n)
    (fun _ => decayWeight_nonneg₃ _ _ _) (fun _ => gauge_gz_le_one _ _ _)).trans ?_
  refine Finset.prod_le_prod₀ (fun _ _ => decayWeight_nonneg₃ _ _ _) fun i hi => ?_
  obtain ⟨c₀, hc, hr⟩ := exists_rt_sp_castLE_eq_map_rt_mul d.h d.X.ι s d.t' i (Finset.mem_filter.1 hi).2.2
  rw [hr]
  refine gauge_extension_le_gauge d.X.toExt hext.itg N N₀ hN₀ M₀' (c.M ^ c.e * d.Mv) (rt s i) c₀ ?_ ?_
  · rcases hc with rfl | rfl
    · rw [Units.val_one, map_one]
    · have := congrArg pinf (Units.inv_mul (if hm : m < n then d.t' ⟨m, hm⟩ else 1 : (Ad k)ˣ))
      rwa [map_mul, htm, mul_one, map_one] at this
  · rcases hc with rfl | rfl
    · rwa [inv_one, mul_one]
    · rwa [inv_inv]

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.TranslateMeanProperties → AdelicAnalysis.St_box → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_red →
    RankinSelbergIntegrals.DatumConstantsNeZero → RankinSelbergIntegrals.FourierCoefficientGaugeBound → ForcedZeros.St_gGa := by
  intro _ hbas hcmp hmat hco1 hrt hextA hfmT _ _ hred hcne hfmG k _ _ _ m n d c hd hcc
  have hC : 1 ≤ cR k m := (hred k m).1
  obtain ⟨M₀', HG⟩ := norm_coefficient_le_prod_gauge hfmG n d.X.c d.D (cR k m) (hcne k k d.X).1 hd.dif
  choose N' B hB HB using HG
  obtain ⟨Kv, hKv⟩ := hcc.ki.diff.continuous.bounded_above_of_compact_support hcc.ki.cpt
  choose Cp hCp using hcc.ki.pn
  obtain ⟨R₀, hR₀⟩ := hcc.ki.cpt.isCompact.isBounded.subset_closedBall 0
  have hR : ∀ x, c.vv x ≠ 0 → ‖x‖ ≤ max R₀ 0 := fun x hx =>
    (mem_closedBall_zero_iff.1 (hR₀ (subset_tsupport c.vv hx))).trans (le_max_left _ _)
  obtain ⟨N₁, hN₁, c1⟩ := (hbas k).den (M₀'⁻¹).val
  obtain ⟨N₂, hN₂, c2⟩ := (hbas k).den (M₀'⁻¹ * (if hm : m < n then d.t' ⟨m, hm⟩ else 1)).val
  have hN₀ : N₁ * N₂ ≠ 0 := mul_ne_zero hN₁ hN₂
  have hc1 : IsIntegralAdele₂ (((N₁ * N₂ : ℕ) : Ad k) * (M₀'⁻¹).val) := by
    push_cast; rw [mul_comm (N₁ : Ad k), mul_assoc]; exact isIntegralAdele_mul (integralAdele_natCast₂ (hbas k) N₂) c1
  have hc2 : IsIntegralAdele₂ (((N₁ * N₂ : ℕ) : Ad k) * (M₀'⁻¹ * (if hm : m < n then d.t' ⟨m, hm⟩ else 1)).val) := by
    push_cast; rw [mul_assoc]; exact isIntegralAdele_mul (integralAdele_natCast₂ (hbas k) N₁) c2
  have hMe : IsIntegralAdele₂ (c.M ^ c.e * d.Mv).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val]; exact isIntegralAdele_mul (integral_adele_pow hcc.compatibleChoice.md.2.1 c.e) hd.mdv.2.1
  have hMk : IsIntegralAdele₂ (natCastIdele k (N₁ * N₂) hN₀ * (c.M ^ c.e * d.Mv)).val := by
    rw [Units.val_mul, natCastIdele_val]; exact isIntegralAdele_mul (integralAdele_natCast₂ (hbas k) _) hMe
  have hB' : ∀ N, 0 ≤ B N * (Kv + Cp (N' N)) := fun N =>
    mul_nonneg (hB N) (add_nonneg ((norm_nonneg _).trans (hKv 0)) ((smoothSeminorm_nonneg _ _).trans (hCp _ 0)))
  have G1 : ∀ p < m, ∀ N, Ga p N (natCastIdele k (N₁ * N₂) hN₀ * (c.M ^ c.e * d.Mv)) (B N * (Kv + Cp (N' N)) * (1 + m * (max R₀ 0 * cR k m)) ^ N)
      (cutoffFirstFactor d.X d.h c.T c.vv (tau m d.t') c.P p) := by
    intro p hp N y s o hy ho
    exact bound2 (hbas k) d.X (hco1 k n d.X.c) d.h c.T c.vv d.t d.t' c.P hd.pos c.l (c.M ^ c.e * d.Mv) hMe hcc.cs (cR k m) (max R₀ 0) (zero_le_one.trans hC)
      (le_max_right _ _) hR N _ hMk _ (hB' N)
      (fun p x y o s hy ho => bound1' hmat hfmT hcmp hrt (hextA k k d.X.toExt m n d.h) hd hcc (cR k m) hC M₀' N (N' N)
        (B N) (hB N) (HB N) Kv (Cp (N' N)) hKv (hCp (N' N)) (N₁ * N₂) hN₀ hc1 hc2 p x y o s hy ho) p hp y o s hy ho
  refine ⟨fun p hp N => ⟨_, _, G1 p hp N⟩, _, _, fun N => ⟨?_, G1 0 hd.pos N⟩⟩
  have : 0 ≤ (m : ℝ) * (max R₀ 0 * cR k m) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_max_right _ _) (zero_le_one.trans hC))
  exact mul_nonneg (hB' N) (pow_nonneg (by linarith) N)

end GeneralLinearForms.Proofs₂.GlobalIntegralGauge
