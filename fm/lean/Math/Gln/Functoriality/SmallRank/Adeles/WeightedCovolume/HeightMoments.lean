import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PointwiseOperators
import Gln.Functoriality.SmallRank.Adeles.WeightedCovolume.GeneralGroup
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.EmptyLevel
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.OneParameterFlows
import Gln.Functoriality.SmallRank.Adeles.WeightedCovolume.NormOneProjection
section
open NumberField MeasureTheory Filter Matrix
open scoped ENNReal
open SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ArchimedeanDiagonalIntegration
open TwistedTraceFormula.C TwistedTraceFormula.C.FundamentalDomainFolding TwistedTraceFormula.C.EmptyLevelBound LocalHarmonicAnalysis.FlathNumberField
open AutomorphicRepresentationsGL (GA scA aI rationalToAdelicGL₄ pj adelicScalar_mul_normOneProj)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem scalar_archEmbedding_eq {N : ℕ} (s : ℝ) : scA (aI s) = dz (E := E) (N := N) fun _ => s := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext (Matrix.ext fun a b => ?_)) (funext fun w => Units.ext (Matrix.ext fun a b => ?_))) ?_
  · rw [realDiagonalElement_real]
    by_cases h : a = b
    · subst h; simp [scA, aI]
    · simp [scA, aI, h]
  · rw [realDiagonalElement_complex]
    by_cases h : a = b
    · subst h; simp [scA, aI]
    · simp [scA, aI, h]
  · rw [realDiagonalElement_snd]; simp [scA, aI]
theorem qv_mul_left_of_mem_gamma {γ : GA E (Fin (n + 1))} (hγ : γ ∈ SimpleTraceFormula.Gam E (n + 1) (Real.log 2)) (m : GA E (Fin (n + 1))) :
    halfPolygonVector deg2 (γ * m) = halfPolygonVector deg2 m := by
  have : SimpleTraceFormula.Gam E (n + 1) (Real.log 2) ≤ RationalLeviTwoPowerGroup E (N := n + 1) ∅ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨g, rfl⟩
      exact Subgroup.subset_closure (.inl ⟨g, mem_rationalLevi_empty g, rfl⟩)
    · refine (Subgroup.zpowers_le).2 ?_
      have := twoPowScalar_zpow (E := E) (N := n + 1) 1
      rw [zpow_one] at this
      rw [← this]
      exact Subgroup.subset_closure (.inr ⟨1, rfl⟩)
  exact qv_of_mem_GamM deg1 deg2 (this hγ) m
theorem sc_zpow {N : ℕ} (L : ℝ) (z : ℤ) : (scA (aI L) : GA E (Fin N)) ^ z = scA (aI (z * L)) := by
  induction z using Int.induction_on with
  | zero => simp [AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]
  | succ i ih => rw [_root_.zpow_add_one, ih]; push_cast; rw [add_mul, one_mul, AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.adelicScalar_mul]
  | pred i ih => rw [_root_.zpow_sub_one, ih]; push_cast; rw [sub_mul, one_mul, sub_eq_add_neg, AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.adelicScalar_inv]
                 congr 3
                 exact inv_eq_of_mul_eq_one_right (by rw [← AutomorphicRepresentationsGL.archimedeanScalarIdele_add, add_neg_cancel, AutomorphicRepresentationsGL.archimedeanScalarIdele_zero])
theorem exists_siegel_set_decomposition (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ) (P : KD (adK χ) (Fin (n + 1))) : ∃ (ω : Set (GL (Fin (n + 1)) (AdeleRingProduct E)))
    (Es : Set (Fin (n + 1) → (AdeleRingProduct E)ˣ)) (c r : ℝ), IsCompact ω ∧ IsCompact Es ∧ (∀ u ∈ ω, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) ∧
    ∀ g : GA E (Fin (n + 1)), ∃ γ ∈ SimpleTraceFormula.Gam E (n + 1) (Real.log 2), ∃ u ∈ ω, ∃ t, ∃ dd ∈ Es, ∃ k ∈ P.K,
      (∀ i j, i ≤ j → -c ≤ t i - t j) ∧ |∑ i, t i| ≤ r ∧ jG (γ * g) = u * aT t * (LocalHarmonicAnalysis.Red.dU dd * k) := by
  obtain ⟨ω, Es, c, r, h1, h2, h3, h4⟩ := siegel1 P
  have L0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨ω, Es, c, r + (n + 1) * Real.log 2, h1, h2, h3, fun g => ?_⟩
  set T := AutomorphicRepresentationsGL.tG g with hT
  set L := Real.log 2 with hL
  set z := ⌊T / L⌋ with hz
  set a : ℝ := ((-z : ℤ) : ℝ) * L with ha
  set s := a + T with hs
  have s0 : 0 ≤ s := by
    have := Int.floor_le (T / L)
    rw [le_div_iff₀ L0] at this
    rw [hs, ha]; push_cast; nlinarith
  have s1 : s ≤ L := by
    have := (Int.lt_floor_add_one (T / L)).le
    rw [div_le_iff₀ L0] at this
    rw [hs, ha]; push_cast; nlinarith
  have ld : (adK χ).LogDet₂ (jG (pj g).1) = 0 := by
    rw [AD.LogDet₂, det_jG_eq_vI_detA]
    show LogIdeleNorm _ = 0
    rw [LK_vI_eq_log_abI, AutomorphicRepresentationsGL.mem_normOneSubgroup.1 (pj g).2, Real.log_one]
  obtain ⟨γ0, u, hu, t, dd, hd, k, hk, ch, hr, e⟩ := h4 _ ld
  have eg : scA (aI a) * rationalToAdelicGL₄ E _ γ0 * g = scA (aI s) * (rationalToAdelicGL₄ E _ γ0 * (pj g).1) := by
    have c1 : rationalToAdelicGL₄ E _ γ0 * scA (aI T) = scA (aI T) * rationalToAdelicGL₄ E _ γ0 := (AutomorphicRepresentationsGL.adelicScalar_comm _ _).symm
    conv_lhs => rw [← adelicScalar_mul_normOneProj g]
    rw [mul_assoc, ← mul_assoc (rationalToAdelicGL₄ E _ γ0), c1, mul_assoc, ← mul_assoc (scA (aI a)), ← AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add]
  have cm : ∀ x, jG (scA (aI s) : GA E (Fin (n + 1))) * x = x * jG (scA (aI s) : GA E (Fin (n + 1))) := fun x => by
    obtain ⟨y, rfl⟩ : ∃ y, jG y = x := ⟨LocalHarmonicAnalysis.FlathNumberField.tG x, jG_tG_eq_self x⟩
    rw [← map_mul, ← map_mul, AutomorphicRepresentationsGL.adelicScalar_comm]
  have sd : jG (scA (aI s) : GA E (Fin (n + 1))) = aT fun _ => s := by rw [scalar_archEmbedding_eq, dz, jG_tG_eq_self]
  refine ⟨scA (aI a) * rationalToAdelicGL₄ E _ γ0, ?_, u, hu, t + fun _ => s, dd, hd, k, hk, fun i j h => ?_, ?_, ?_⟩
  · refine Subgroup.mul_mem _ ?_ (rat_mem _ _)
    rw [ha, ← sc_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) _
  · simp only [Pi.add_apply]; linarith [ch i j h]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : |((n + 1 : ℕ) : ℝ) * s| ≤ (n + 1) * L := by
      rw [abs_of_nonneg (by positivity)]; push_cast
      exact mul_le_mul_of_nonneg_left s1 (by positivity)
    exact (abs_add_le _ _).trans (by linarith)
  · rw [eg, map_mul, map_mul, adelicEmbedding_rational_eq_map]
    show _ * ((adK χ).rat γ0 * jG (pj g).1) = _
    rw [e]
    calc _ = (jG (scA (aI s) : GA E (Fin (n + 1))) * u) * aT t * (LocalHarmonicAnalysis.Red.dU dd * k) := by simp only [mul_assoc]
      _ = u * (jG (scA (aI s) : GA E (Fin (n + 1))) * aT t) * (LocalHarmonicAnalysis.Red.dU dd * k) := by rw [cm u]; simp only [mul_assoc]
      _ = _ := by rw [sd, ← aT_add, add_comm (fun _ => s) t]
end UnitaryTraceFormula.ArchimedeanDiagonalIntegration
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace ArchimedeanDiagonalIntegration
open TwistedTraceFormula.C TwistedTraceFormula.C.FundamentalDomainFolding TwistedTraceFormula.C.EmptyLevelBound TwistedTraceFormula.C.LevelDataPolygons LocalHarmonicAnalysis.FlathNumberField UnitaryTraceFormula.ArchimedeanDiagonalIntegration
open AutomorphicRepresentationsGL (GA scA aI rationalToAdelicGL₄ pj adelicScalar_mul_normOneProj)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem ht_nonneg (d : LatticeDatumChoices E n) (a : d.g.H) : 1 ≤ S.htG d a := by
  have : 0 ≤ ∑ i, TwistedTraceFormula.C.halfPolygonVector TwistedTraceFormula.C.deg2 (N := n + 1) a i := Finset.sum_nonneg fun i _ => qv_apply_nonneg _ _ _
  unfold S.htG; linarith
theorem ht_meas (d : LatticeDatumChoices E n) : Measurable fun a : GA E (Fin (n + 1)) => S.htG d a := by
  have : BorelSpace (GA E (Fin (n + 1))) := ⟨rfl⟩
  have q := measurable_polygonVector (E := E) (N := n + 1) deg1 deg2
  unfold S.htG
  exact measurable_const.add (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp q)
theorem lint (d : LatticeDatumChoices E (n + 1)) (m : ℕ) :
    ∫⁻ a in d.D, ENNReal.ofReal (S.htG d a ^ m) ∂d.μ < ⊤ := by
  have : BorelSpace (GA E (Fin (n + 1 + 1))) := ⟨rfl⟩
  have := d.haar
  have := d.cnt
  obtain ⟨χ, hχ⟩ := exists_chi (K := E) (ι := Fin (n + 1 + 1))
  let P : KD (adK χ) (Fin (n + 1 + 1)) := ⟨AdelicMaximalCompact₂ E _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
  have X : IsClosedEmbeddingOntoKernel (adK χ) (jG (K := E) (ι := Fin (n + 1 + 1))) := ⟨isClosedEmbedding_jG, fun g _ => ⟨LocalHarmonicAnalysis.FlathNumberField.tG g, jG_tG_eq_self g⟩⟩
  obtain ⟨ω, Es, c, r, h1, h2, h3, h4⟩ := exists_siegel_set_decomposition χ P
  refine weighted_covolume_lt_top X P d.μ (d.hD d.μ) h1 h2 h3 h4 _ fun Z hZ => ?_
  obtain ⟨B₀, B₁, hB, hb⟩ := qv_dz_mul_le hZ (N := n + 1 + 1) (by omega)
  set nq : ℝ := ((Fintype.card (Fin ((n + 1 + 1) / 2)) : ℕ) : ℝ)
  have nq0 : 0 ≤ nq := by positivity
  have c0 : (0 : ℝ) < Fintype.card (Fin (n + 1 + 1)) := by simp; positivity
  obtain ⟨M, hM⟩ := pow_exp (1 + nq * B₀) (2 * nq * B₁) (κ := (Fintype.card (Fin (n + 1 + 1)) : ℝ)⁻¹ / 2) (by positivity)
    (by positivity) m
  refine ⟨M, fun t a z g γ ja hz hγ e => ENNReal.ofReal_le_ofReal ?_⟩
  have ea : a = dz (t - fun _ => (∑ i, t i) / Fintype.card (Fin (n + 1 + 1))) := by
    rw [dz, ← ja, tG_jG_eq_self]
  set s := t - fun _ => (∑ i, t i) / Fintype.card (Fin (n + 1 + 1)) with hs
  set x := ∑ i, |t i| with hx
  have x0 : 0 ≤ x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have sx : ∑ i, |s i| ≤ 2 * x := by
    have m1 : |(∑ i, t i) / Fintype.card (Fin (n + 1 + 1))| ≤ x / Fintype.card (Fin (n + 1 + 1)) := by
      rw [abs_div, abs_of_pos c0]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) c0.le
    calc ∑ i, |s i| ≤ ∑ i, (|t i| + x / Fintype.card (Fin (n + 1 + 1))) := Finset.sum_le_sum fun i _ => by
          simp only [hs, Pi.sub_apply]
          exact (abs_sub _ _).trans (by linarith)
      _ = 2 * x := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ c0.ne']; ring
  have hg : S.htG d g = S.htG d (a * z) := by
    unfold S.htG
    rw [← e, qv_mul_left_of_mem_gamma hγ]
  have hy : S.htG d g ≤ (1 + nq * B₀) + 2 * nq * B₁ * x := by
    rw [hg, ea]
    unfold S.htG
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => TwistedTraceFormula.C.halfPolygonVector TwistedTraceFormula.C.deg2 (N := n + 1 + 1) (dz s * z) i) (B₀ + B₁ * ∑ i, |s i|)
      fun i _ => hb s z hz i
    rw [nsmul_eq_mul, Finset.card_univ] at this
    have p := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sx hB) nq0
    simp only [nq] at p ⊢
    nlinarith
  exact hM x _ x0 (by linarith [ht_nonneg d g]) hy
end ArchimedeanDiagonalIntegration
theorem ArchimedeanDiagonalIntegration.regI0 : S.HeightHasAllMoments := by
  intro E _ _ n d m
  rcases n with _ | n
  · have : ∀ a, S.htG d a = 1 := fun a => by
      unfold S.htG
      have : IsEmpty (Fin ((0 + 1) / 2)) := by show IsEmpty (Fin 0); infer_instance
      simp
    simp only [this, one_pow]
    have : IsFiniteMeasure (d.g.μ.restrict d.g.D) := ⟨by simpa using d.g.vol⟩
    exact integrable_const _
  · refine ⟨((ArchimedeanDiagonalIntegration.ht_meas d).pow_const m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => pow_nonneg (zero_le_one.trans (ArchimedeanDiagonalIntegration.ht_nonneg d a)) m)]
    exact ArchimedeanDiagonalIntegration.lint d m
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S
set_option synthInstance.maxHeartbeats 400000 in
theorem ArchimedeanDiagonalIntegration.regP0 : S.EigenfunctionPairing := by
  intro E _ _ n d F N κ cF ⟨a0, ha0⟩ invF cenF orth μ₁ D₁ hμ₁ hD₁ φ cφ invφ cusp ⟨M, hM⟩
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have := hμ₁
  have L0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hD : IsFundamentalDomain (SimpleTraceFormula.Gam E (n + 1) (Real.log 2)) d.D d.μ := d.hD d.μ
  have h1 : IsFundamentalDomain (AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1))) D₁ μ₁ := hD₁
  have csF : SimpleTraceFormula.CuspidalSpectrum.HasSplitCentralExponent₂ κ F := fun t g => by rw [AutomorphicRepresentationsGL.adelicScalar_comm]; exact cenF t g
  have hs : Complex.exp (κ * (Real.log 2 : ℝ)) = 1 := by
    have a := csF (Real.log 2) a0
    rw [invF _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) a0] at a
    exact (mul_right_cancel₀ ha0 ((one_mul _).trans a)).symm
  have re0 := SimpleTraceFormula.CuspidalSpectrum.re0 L0 hs
  have nrm1 : ∀ t : ℝ, ‖Complex.exp (κ * t)‖ = 1 := fun t => by
    rw [Complex.norm_exp]; simp [re0]
  let φ' : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ := SimpleTraceFormula.CuspidalSpectrum.ex κ φ
  have csφ : SimpleTraceFormula.CuspidalSpectrum.HasSplitCentralExponent₂ κ φ' := SimpleTraceFormula.CuspidalSpectrum.ex_cs φ
  have rφ : AutomorphicRepresentationsGL.res1 φ' = φ := SimpleTraceFormula.CuspidalSpectrum.res_ex φ
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField E (n + 1) μ₁ D₁ hμ₁ hD₁).1
  have mem1 : AutomorphicRepresentationsGL.res1 φ' ∈ SymplecticTransfer.C2 (AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1))) (AutomorphicRepresentationsGL.𝒩 E (Fin (n + 1))) μ₁ D₁ := by
    rw [rφ]
    have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using fin⟩
    exact ⟨cφ, invφ, MemLp.of_bound cφ.aestronglyMeasurable M (ae_of_all _ hM), cusp⟩
  have mem := (SimpleTraceFormula.CuspidalSpectrum.c2_iff d.hS L0 hD h1 hs csφ).2 mem1
  have memS : φ' ∈ C2S d.g.Γ d.g.μ d.g.D ∅ := ⟨mem.1, mem.2.1, mem.2.2.1, fun U hU => absurd hU (Set.notMem_empty U)⟩
  have bd : ∀ a, ‖φ' a‖ ≤ M := fun a => by
    show ‖SimpleTraceFormula.CuspidalSpectrum.ex κ φ a‖ ≤ M
    rw [SimpleTraceFormula.CuspidalSpectrum.ex_ap, norm_mul, nrm1, one_mul]
    exact hM _
  have integ : Integrable (fun a => ‖φ' a‖ ^ 2 * S.htG d a ^ N) (d.g.μ.restrict d.g.D) := by
    refine ((ArchimedeanDiagonalIntegration.regI0 E n d N).const_mul (M ^ 2)).mono'
      (((mem.1.norm.pow 2).measurable.mul ((ArchimedeanDiagonalIntegration.ht_meas d).pow_const N)).aestronglyMeasurable) (ae_of_all _ fun a => ?_)
    have p := pow_nonneg (zero_le_one.trans (ArchimedeanDiagonalIntegration.ht_nonneg d a)) N
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bd a) 2) p
  have key := orth φ' memS ((SimpleTraceFormula.CuspidalSpectrum.cusp_iff d.hS L0 csφ).2 (by rw [rφ]; exact cusp)) integ
  let Ψ : AutomorphicRepresentationsGL.G1 E (Fin (n + 1)) → ℂ := fun y => AutomorphicRepresentationsGL.res1 F y * conj (φ y)
  have cΨ : Continuous Ψ := (cF.comp continuous_subtype_val).mul (Complex.continuous_conj.comp cφ)
  have invΨ : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 E (Fin (n + 1)), ∀ g, Ψ (γ * g) = Ψ g := fun γ hγ g => by
    obtain ⟨γ', e⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 hγ
    show F (γ.1 * g.1) * conj (φ (γ * g)) = F g.1 * conj (φ g)
    rw [← e, invF _ (Subgroup.mem_sup_left ⟨γ', rfl⟩), invφ γ hγ]
  have eq : ∀ a, F a * conj (φ' a) = Ψ (AutomorphicRepresentationsGL.pj a) := fun a => by
    have e1 : F a = Complex.exp (κ * AutomorphicRepresentationsGL.tG a) * F (AutomorphicRepresentationsGL.pj a).1 := by
      conv_lhs => rw [← congrFun csF.eq a, SimpleTraceFormula.CuspidalSpectrum.ex_ap]
      rfl
    have e2 : φ' a = Complex.exp (κ * AutomorphicRepresentationsGL.tG a) * φ (AutomorphicRepresentationsGL.pj a) := SimpleTraceFormula.CuspidalSpectrum.ex_ap _ _
    have e3 : Complex.exp (κ * AutomorphicRepresentationsGL.tG a) * conj (Complex.exp (κ * AutomorphicRepresentationsGL.tG a)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, nrm1]; simp
    rw [e1, e2, map_mul]
    show _ = F (AutomorphicRepresentationsGL.pj a).1 * conj (φ (AutomorphicRepresentationsGL.pj a))
    linear_combination (F (AutomorphicRepresentationsGL.pj a).1 * conj (φ (AutomorphicRepresentationsGL.pj a))) * e3
  obtain ⟨k, k0, hk⟩ := UnitaryTraceFormula.ArchimedeanDiagonalIntegration.integral_comp_normOne_projection d.hS L0 hD h1
  have h3 := hk Ψ cΨ invΨ
  have h4 : ∫ x in d.D, Ψ (AutomorphicRepresentationsGL.pj x) ∂d.μ = 0 := by
    rw [← key]
    exact integral_congr_ae (ae_of_all _ fun a => (eq a).symm)
  rw [h4] at h3
  have : (k : ℝ) ≠ 0 := by exact_mod_cast k0
  exact (smul_eq_zero.1 h3.symm).resolve_left this
end S
end TwistedTraceFormula
end
end
section
namespace TwistedTraceFormula
theorem S.regI : S.HeightHasAllMoments := S.ArchimedeanDiagonalIntegration.regI0
theorem S.regP : S.EigenfunctionPairing := S.ArchimedeanDiagonalIntegration.regP0
end TwistedTraceFormula
end
