import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspFormClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator Pointwise ContDiff

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Spec
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Main.Top
open GeneralLinearForms.ArchimedeanModels (cvC)
open GeneralLinearForms.Proofs₂.GodementComplexKernels (cpt core continuous_complexConvolution cuspidal_complexConvolution complexConvolution_apply_mul)
open GeneralLinearForms.Proofs₂.GodementConvolutionBound (geo exG gap' avg_dif avg_le real_bd)
open GeneralLinearForms.Proofs₂.ConvolutionKernelExistence (FiniteLevelSubgroup mem_HM_iff isClopen_HM jE_mem_HM near_mem dif_pure)
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (infinite_component_eq_one_of_near_zero)
open GeneralLinearForms.Arcs (Bump zInf)
open Grand.Jacquet (RealMat realMat)
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

structure Kern (M : (Ad k)ˣ) (Kc : Set (G k m)) (α : G k m → ℂ) : Prop where
  cont : Continuous α
  sup : ∀ y, α y ≠ 0 → y ∈ Kc
  lev : ∀ x y, Near Set.univ 0 M x → α (x * y) = α y
  dif : ∀ N : ℕ, ∃ C δ : ℝ, 0 < δ ∧ ∀ (x : GL (Fin m) (EE k)) y, ‖x.val - 1‖ ≤ δ →
    ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * (N.choose j : ℂ) * α ((jE x ^ j)⁻¹ * y)‖ ≤ C * ‖x.val - 1‖ ^ N

variable [AdeleTopologyProperties k] {M : (Ad k)ˣ} {Kc : Set (G k m)} {α : G k m → ℂ}

theorem Kern.level (ker : Kern M Kc α) (F : G k m → ℂ) : Lev Set.univ M (cvC α F) := fun z g hz => by
  unfold cvC
  rw [← integral_mul_left_eq_self (fun y => α y * F (g * y)) z]
  simp only [ker.lev z _ hz, mul_assoc]

theorem godement (m0 : 0 < m) (cKc : IsCompact Kc) (ker : Kern M Kc α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : G k m → ℂ, Continuous F → IsCuspidalFunction₂ F → IsPositiveScalarInvariant F →
    ∀ g, ‖cvC α F g‖ₑ ≤ ENNReal.ofReal C * ∫⁻ g, ‖F g‖ₑ ∂mu0 k m := by
  have hb := s_converseTheoremPreliminaries_St_base
  have hsie := s_Rk_siegelSetReduction
  have hcrd := integral_over_translated_compact_bound
  have A := hb.bas k
  have L := hb.ln k
  have Cm := hb.cmp k m
  obtain ⟨K, c, cK, hK⟩ := hsie k m
  obtain ⟨-, mD, ⟨R, hR⟩, -⟩ := hb.sa k
  obtain ⟨W, cW, hW⟩ := exists_compact_mem_nhds (1 : G k m)
  obtain ⟨C1, r, h1⟩ := hcrd k m (K * (W * Kc)) m0 (cK.mul (cW.mul cKc))
  obtain ⟨N₀, E, N0, E0, hgeo⟩ := geo A L Cm cK M hR
  have d0 : 0 < Module.finrank ℚ k := Module.finrank_pos
  generalize hP : ⌈|r|⌉₊ * m * Module.finrank ℚ k = P
  have sa := cpt cKc ker.sup
  obtain ⟨Cd, δ, δ0, hd⟩ := ker.dif P
  obtain ⟨C0, hC0⟩ := sa.exists_bound_of_continuous ker.cont
  have hd0 : ∀ (u : GL (Fin m) (EE k)) y, ‖u.val - 1‖ ≤ 1 →
      ‖∑ j ∈ Finset.range (0 + 1), (-1 : ℂ) ^ j * ((0 : ℕ).choose j : ℂ) * α ((jE u ^ j)⁻¹ * y)‖ ≤ C0 * ‖u.val - 1‖ ^ 0 := fun u y _ => by
    simpa using hC0 y
  have hU : {z : G k m | ∀ j ≤ P, z ^ j ∈ W} ∈ 𝓝 1 := by
    have : {z : G k m | ∀ j ≤ P, z ^ j ∈ W} = ⋂ j ∈ Finset.range (P + 1), (fun z => z ^ j) ⁻¹' W := by
      ext; simp
    rw [this, Filter.biInter_finset_mem]
    exact fun j _ => (continuous_pow j).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨ε, M', ε0, -, hε⟩ := Cm.nhd' _ hU
  obtain ⟨G0, G00, hG0⟩ := exG E c (Module.finrank ℚ k) (min δ ε) (Nat.cast_pos.2 d0) E0 (lt_min δ0 ε0)
  have step : ∀ (P : ℕ) (Cd δ : ℝ), (∀ (u : GL (Fin m) (EE k)) y, ‖u.val - 1‖ ≤ δ →
      ‖∑ j ∈ Finset.range (P + 1), (-1 : ℂ) ^ j * (P.choose j : ℂ) * α ((jE u ^ j)⁻¹ * y)‖ ≤ Cd * ‖u.val - 1‖ ^ P) →
      ∀ F : G k m → ℂ, Continuous F → IsCuspidalFunction₂ F → (∀ x g, ‖F (blockScalarDiagonal m (zr k x) * g)‖ₑ = ‖F g‖ₑ) →
      ∀ (x : Fin m → ℝ) (B : ℝ), 0 ≤ B → (∀ i j, x i - x j ≤ B) → ∀ κ ∈ K,
      ∀ u : GL (Fin m) (EE k), ‖u.val - 1‖ ≤ δ → (∀ j ≤ P, (jE u : G k m) ^ j ∈ W) →
      ‖∑ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℂ) * cvC α F ((dg fun i => zr k (x i)) * κ * jE u ^ j)‖ₑ ≤
        ENNReal.ofReal (|Cd| * ‖u.val - 1‖ ^ P * (|C1| * Real.exp (|r| * B))) * ∫⁻ g, ‖F g‖ₑ ∂mu0 k m := by
    intro P Cd δ hd F cF cu zi x B B0 hx κ κ1 u hu hz
    refine (core ker.cont cKc ker.sup cF cK cW _ κ (jE u) κ1 P hz (c := |Cd| * ‖u.val - 1‖ ^ P) fun y =>
      (hd u y hu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))).trans ?_
    rw [ENNReal.ofReal_mul (p := |Cd| * ‖u.val - 1‖ ^ P) (by positivity), mul_assoc]
    gcongr
    refine (h1 x B B0 hx (fun g => ‖F g‖ₑ) (continuous_enorm.comp cF).measurable (fun γ g q => congrArg _ (cu.1 γ g q))
      zi).trans ?_
    gcongr
    · exact le_abs_self _
    · exact le_abs_self _
  refine ⟨|C0| * (|C1| * Real.exp (|r| * (m * G0 + c))) + |Cd| * (E * Real.exp (2 * c / Module.finrank ℚ k)) ^ P *
    (|C1| * Real.exp (|r| * c)), by positivity, fun F cF cu hz g => ?_⟩
  have zi : ∀ x g, ‖F (blockScalarDiagonal m (zr k x) * g)‖ₑ = ‖F g‖ₑ := fun x g => by rw [hz]
  have cφ := continuous_complexConvolution ker.cont sa cF
  have lev := ker.level F
  have cuφ := cuspidal_complexConvolution hb ker.cont sa cF cu
  have iv := fun γ g => cuφ.1 γ g fun a _ ha => absurd a.2 (not_lt.2 ha)
  obtain ⟨γ, x, x1, κ1⟩ := hK g
  generalize hκ : (dg fun i => zr k (x i))⁻¹ * (rat γ * g) = κ at κ1
  rw [← iv γ g, inv_mul_eq_iff_eq_mul.1 hκ]
  have c0 : 0 ≤ c := by linarith [x1 ⟨0, m0⟩ ⟨0, m0⟩ le_rfl]
  by_cases hB : ∀ i j, x i - x j ≤ m * G0 + c
  · have := step 0 C0 1 hd0 F cF cu zi x _ (by positivity) hB κ κ1 1 (by simp)
      (fun j _ => by simpa using mem_of_mem_nhds hW)
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul] at this
    refine this.trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by
    by_contra e
    obtain rfl : m = 1 := by omega
    exact hB fun i j => by rw [Subsingleton.elim i j, sub_self]; positivity⟩
  obtain ⟨i, hi⟩ := gap' x x1
  generalize hG : x i.castSucc - x i.succ = Gp at hi
  have G1 : G0 < Gp := by
    by_contra e
    refine hB fun a b => (hi a b).trans ?_
    gcongr
    exact max_le (not_lt.1 e) G00
  rw [max_eq_left (G00.trans G1.le)] at hi
  have V := hb.avg k (Blk (m + 2) (i + 1))
  rw [← avg_dif V cφ iv (cuφ.2 (i + 1) i.val.succ_pos (by omega) _) N0 P]
  refine avg_le V mD fun y hy => ?_
  obtain ⟨u, hu, hw⟩ := hgeo κ κ1 x (i + 1) (2 * c - Gp) (fun p => by
    linarith [x1 p.1.1 i.castSucc (Nat.lt_succ_iff.1 p.2.1), x1 i.succ p.1.2 p.2.2]) y hy
  simp only [hw _ lev]
  have hu' := hu.trans (hG0 Gp G1.le)
  refine (step P Cd δ hd F cF cu zi x _ (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (G00.trans G1.le)) c0) hi κ κ1 u (hu'.trans (min_le_left _ _)) (hε (jE u)
    ⟨by rw [(Cm.jE u).1]; exact hu'.trans (min_le_right _ _), fun v e => (e trivial).elim, fun v => by
      rw [(Cm.jE u).2 v]; exact ⟨one_mem _, fun a b => by simp⟩⟩)).trans ?_
  gcongr
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have rb := real_bd (c := c) (m := m + 2) d0 E0 (G00.trans G1.le) (Nat.le_ceil |r|)
  rw [hP] at rb
  calc |Cd| * ‖u.val - 1‖ ^ P * (|C1| * Real.exp (|r| * (((m + 2 : ℕ) : ℝ) * Gp + c)))
      ≤ |Cd| * (E * Real.exp ((2 * c - Gp) / Module.finrank ℚ k)) ^ P * (|C1| * Real.exp (|r| * (((m + 2 : ℕ) : ℝ) * Gp + c))) := by
        gcongr
    _ = |Cd| * |C1| * ((E * Real.exp ((2 * c - Gp) / Module.finrank ℚ k)) ^ P * Real.exp (|r| * (((m + 2 : ℕ) : ℝ) * Gp + c))) := by ring
    _ ≤ |Cd| * |C1| * ((E * Real.exp (2 * c / Module.finrank ℚ k)) ^ P * Real.exp (|r| * c)) := by gcongr
    _ = _ := by ring

omit [AdeleTopologyProperties k] in
theorem mem_one {y : G k m} : y ∈ FiniteLevelSubgroup (adelicAnalysis_aux_three_holds k m) 1 ↔ y ∈ Grand.Cusp.unitsOff m ∅ := by
  rw [Grand.Cusp.mem_unitsOff]
  refine ⟨fun h v _ => ((mem_HM_iff _).1 h v).1, fun h => (mem_HM_iff _).2 (Steinberg.Base.near_one.2 ⟨le_rfl, fun v => h v (by simp)⟩).2.2⟩

omit [AdeleTopologyProperties k] in
theorem arch_eq (y : GL (Fin m) (EE k)) : RamanujanBound.Cusp.Spectrum.archGL y = jE y :=
  have C := adelicAnalysis_aux_three_holds k m
  C.ext _ _ ((RamanujanBound.Cusp.Spectrum.compArch_archGL y).trans (C.jE y).1.symm) fun v => (RamanujanBound.Cusp.Spectrum.comp_archGL y).trans ((C.jE y).2 v).symm

def ent (k : Type) [Field k] [NumberField k] (m : ℕ) : Matrix (Fin m) (Fin m) (EE k) ≃L[ℝ] RealMat m m k :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun X p := X p.1 p.2, invFun x := of x.curry, map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }

omit [AdeleTopologyProperties k] in
theorem dif_bump {β : RealMat m m k → ℂ} (hβ : Bump β) (N : ℕ) : ∃ C δ : ℝ, 0 < δ ∧ ∀ x z : GL (Fin m) (EE k), ‖x.val - 1‖ ≤ δ →
    ‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * (N.choose j : ℂ) * β (ent k m ((x ^ j)⁻¹ * z).val)‖ ≤ C * ‖x.val - 1‖ ^ N := by
  have := FiniteDimensional.complete ℝ (Matrix (Fin m) (Fin m) (EE k))
  have := FiniteDimensional.proper ℝ (Matrix (Fin m) (Fin m) (EE k))
  have s : ContDiff ℝ ∞ (β ∘ ent k m) := hβ.1.comp (ent k m).contDiff
  have c : HasCompactSupport (β ∘ ent k m) := hβ.2.1.comp_homeomorph (ent k m).toHomeomorph
  obtain ⟨C, δ, d0, h⟩ := dif_pure (reCLM.contDiff.comp s) (c.comp_left (map_zero reCLM)) N
  obtain ⟨C', δ', d0', h'⟩ := dif_pure (imCLM.contDiff.comp s) (c.comp_left (map_zero imCLM)) N
  refine ⟨C + C', min δ δ', lt_min d0 d0', fun x z hx => (norm_le_abs_re_add_abs_im _).trans ?_⟩
  have e (j : ℕ) (w : ℂ) : (-1 : ℂ) ^ j * (N.choose j : ℂ) * w = (((-1 : ℝ) ^ j * (N.choose j : ℝ) : ℝ) : ℂ) * w := by push_cast; rfl
  simp only [e, re_sum, im_sum, re_ofReal_mul, im_ofReal_mul, add_mul]
  exact add_le_add (h x z.val (hx.trans (min_le_left _ _))) (h' x z.val (hx.trans (min_le_right _ _)))

theorem exists_kern (M : (Ad k)ˣ) {β : RealMat m m k → ℂ} (hβ : Bump β) : ∃ (Kc : Set (G k m)) (α : G k m → ℂ), IsCompact Kc ∧ Kern M Kc α ∧
    ∀ F : G k m → ℂ, Continuous F → Lev Set.univ M F → zInf β ((1 - m) / 2) F = cvC α F := by
  have Cm := adelicAnalysis_aux_three_holds k m
  obtain ⟨Kc, cKc, hK⟩ := Arcs.CuspClassStability.exists_compact hβ
  obtain ⟨lam, hl, hmap⟩ := s_ArchimedeanModels_St_brA k m M
  obtain ⟨lam₁, hl₁, hmap₁⟩ := s_ArchimedeanModels_St_brA k m 1
  obtain ⟨lc, sc, -⟩ := s_PoincareParseval_St_cof (EE k) m
  obtain ⟨c, hc⟩ : ∃ c : NNReal, lam₁ = c • lam := ⟨_, Measure.isMulLeftInvariant_eq_smul lam₁ lam⟩
  set P : GL (Fin m) (EE k) → ℂ := fun x => β (ent k m x.val) with hP
  have cP : Continuous P := hβ.1.continuous.comp (continuous_pi fun p => Units.continuous_val.matrix_elem p.1 p.2)
  set α : G k m → ℂ := fun y => if y ∈ FiniteLevelSubgroup Cm M then (c : ℝ) * P (glInfiniteComponent y) else 0 with hα
  have a1 : ∀ {y}, y ∈ FiniteLevelSubgroup Cm M → α y = (c : ℝ) * P (glInfiniteComponent y) := fun h => by simp [hα, h]
  have a0 : ∀ {y}, y ∉ FiniteLevelSubgroup Cm M → α y = 0 := fun h => by simp [hα, h]
  have am : ∀ {y}, α y ≠ 0 → y ∈ FiniteLevelSubgroup Cm M := fun {y} h => by
    by_contra h'; exact h (a0 h')
  refine ⟨Kc, α, cKc, ⟨?_, fun y hy => ?_, fun x y hx => ?_, fun N => ?_⟩, fun φ cφ hφ => funext fun g => ?_⟩
  · refine Continuous.if (fun a ha => ?_) (continuous_const.mul (cP.comp Cm.cont.1)) continuous_const
    have : frontier {y | y ∈ FiniteLevelSubgroup Cm M} = ∅ := (isClopen_HM Cm M).frontier_eq
    rw [this] at ha
    exact ha.elim
  · refine hK y (Grand.Cusp.mem_unitsOff.2 fun v _ => ((mem_HM_iff Cm).1 (am hy) v).1) ?_
    rw [a1 (am hy)] at hy
    exact right_ne_zero_of_mul hy
  · have hxm := near_mem Cm hx
    by_cases hy : y ∈ FiniteLevelSubgroup Cm M
    · rw [a1 hy, a1 ((FiniteLevelSubgroup Cm M).mul_mem hxm hy), map_mul, infinite_component_eq_one_of_near_zero hx, one_mul]
    · rw [a0 hy, a0 fun h => hy (((FiniteLevelSubgroup Cm M).mul_mem_cancel_left hxm).1 h)]
  · obtain ⟨C, δ, hδ, hdif⟩ := dif_bump hβ N
    refine ⟨c * C, δ, hδ, fun x y hx => ?_⟩
    have hj : ∀ j : ℕ, ((jE x ^ j)⁻¹ : G k m) ∈ FiniteLevelSubgroup Cm M := fun j => (FiniteLevelSubgroup Cm M).inv_mem ((FiniteLevelSubgroup Cm M).pow_mem (jE_mem_HM Cm M x) j)
    rw [mul_assoc]
    by_cases hy : y ∈ FiniteLevelSubgroup Cm M
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hdif x (glInfiniteComponent y) hx) c.2)
      rw [show (c : ℝ) = ‖((c : ℝ) : ℂ)‖ by simp, ← norm_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [a1 ((FiniteLevelSubgroup Cm M).mul_mem (hj j) hy), map_mul, map_inv, map_pow, (Cm.jE x).1, mul_left_comm]
    · have h0 : ∀ j : ℕ, α ((jE x ^ j)⁻¹ * y) = 0 := fun j => a0 fun h => hy (((FiniteLevelSubgroup Cm M).mul_mem_cancel_left (hj j)).1 h)
      simp only [h0, mul_zero, Finset.sum_const_zero, norm_zero]
      exact mul_nonneg c.2 ((norm_nonneg _).trans (hdif x 1 hx))
  · set f : GL (Fin m) (EE k) → ℂ := fun x => P x * φ (g * jE x) with hf
    have cf : Continuous f := cP.mul (cφ.comp (continuous_const.mul Cm.cont.2.1))
    have e1 : (fun y => α y * φ (g * y)) = (FiniteLevelSubgroup Cm M : Set (G k m)).indicator fun y => (c : ℝ) * f (glInfiniteComponent y) := by
      funext y
      by_cases hy : y ∈ FiniteLevelSubgroup Cm M
      · rw [Set.indicator_of_mem (show y ∈ (FiniteLevelSubgroup Cm M : Set (G k m)) from hy), a1 hy, hf]
        have : φ (g * y) = φ (g * jE (glInfiniteComponent y)) := by
          have := hφ ((jE (glInfiniteComponent y))⁻¹ * y) (g * jE (glInfiniteComponent y)) hy
          rw [← this]; congr 1; group
        simp only [this, mul_assoc]
      · rw [Set.indicator_of_notMem (show y ∉ (FiniteLevelSubgroup Cm M : Set (G k m)) from hy), a0 hy, zero_mul]
    have e2 : zInf β ((1 - m) / 2) φ g = ∫ y in FiniteLevelSubgroup Cm 1, f (glInfiniteComponent y) ∂Measure.haar := by
      rw [show (FiniteLevelSubgroup Cm 1 : Set (G k m)) = ((Grand.Cusp.unitsOff m ∅ : Subgroup (G k m)) : Set (G k m)) from Set.ext fun _ => mem_one]
      have z : ((1 : ℂ) - m) / 2 + (m - 1) / 2 = 0 := by ring
      simp only [zInf, z, Grand.Edge.power, neg_zero, zero_mul, exp_zero, mul_one, arch_eq]
      rfl
    have e3 (M) : ∫ y in FiniteLevelSubgroup Cm M, f (glInfiniteComponent y) ∂Measure.haar = ∫ x, f x ∂((Measure.haar : Measure (G k m)).restrict {y | Near Set.univ 0 M ((jE (glInfiniteComponent y))⁻¹ * y)}).map glInfiniteComponent :=
      (integral_map Cm.cont.1.measurable.aemeasurable cf.aestronglyMeasurable).symm
    unfold cvC
    rw [e1, integral_indicator (isClopen_HM Cm M).isOpen.measurableSet, integral_const_mul, e2, e3, e3, hmap, hmap₁, hc, integral_smul_nnreal_measure]
    rfl

theorem Kern.inClass (ker : Kern M Kc α) (cKc : IsCompact Kc) {a : Pl k → Fin m → ℂ} {f : G k m → ℂ} (h : Arcs.InClass a f) : Arcs.InClass a (cvC α f) := by
  have Cm := adelicAnalysis_aux_three_holds k m
  obtain ⟨N, N0, hN⟩ := RamanujanBound.Cusp.Spectrum.exists_principal_subset ((isClopen_HM Cm M).isOpen.mem_nhds (one_mem _))
  refine Arcs.CuspClassStability.act_class ker.cont (cpt cKc ker.sup) ⟨N, N0, fun κ hκ x => ker.lev κ x ?_⟩ h
  have e : glInfiniteComponent κ = 1 := (RamanujanBound.Cusp.Spectrum.mem_principal.1 hκ).1
  exact ⟨by simp [e], fun v hv => (hv trivial).elim, (mem_HM_iff Cm).1 (hN hκ)⟩

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Spec
