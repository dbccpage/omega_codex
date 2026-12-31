import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SimpleRootSubgroups
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.ArchimedeanIntegral
open NumberField Matrix MeasureTheory Filter Topology Set Complex
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace CyclicBaseChange.E.S.SimpleRootWhittakerAction
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open SymplecticTransfer (qv tμ UniT IntegralGLSubgroup)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open RankinSelbergTheory (G ArchimedeanGL₃ GF PartialWhittakerCoefficient χb em Fix Au IsSmoothBoundedCuspidal RightDerivativesBounded₂ lr Rap adI ad pW IsRationalFundamentalDomain)
open RankinSelbergTheory.ArchimedeanIwasawa (IsDiagonalElement₃ ArchimedeanMaximalCompact₂)
open RankinSelbergTheory.Eu (IwasawaCellIndex tA)
open UnitaryConverseTheorem.UnfoldingMajorants (RealOrComplexPlace dv rtd fA LocalMajorant Fr gD mu bv dec mu_eq dd_iwasawa_eq_dv cc cc_fin LocalMajorantConstant Fr_nonneg whittakerProduct_form norm_eval_finiteSimpleRoot_blockEmbedding place cL_le af_rtF_eq_prod finiteIdeleNorm_det_eq_prod expo ad_form)
open UnitaryConverseTheorem.Cp (rtF)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem isDiag_jG_tA {a : ArchimedeanGL₃ K n} (ha : IsDiagonalElement₃ a) (m : IwasawaCellIndex K n) : (jG ((a, tA m) : G K n)).val.IsDiag := by
  intro p q e
  show (jG ((a, tA m) : G K n)).val p q = 0
  refine Prod.ext (ha p q e) ?_
  show (tA m).val p q = 0
  refine ext_ev fun v => ?_
  have k : cp v (tA m) = tμ n v (m v) := RankinSelbergTheory.Eu.cp_tA_eq_torus_element m v
  have h : (tμ n v (m v)).val p q = 0 := by rw [tμ, SymplecticTransfer.diagonalGL_val, diagonal_apply_ne _ e]
  rw [← k] at h
  simpa using h
theorem mul_ad_rpow_le_norm_pW {X : G K n → ℝ} (X0 : ∀ h, 0 ≤ X h) (hN : ∀ U' : G K n, IsArchimedeanUnitriangular U'.1 → UniT U'.2 → ∀ g, X (U' * g) = X g)
    (hn : 1 ≤ n) {M L : ℕ} (hL : 0 < L) {s : ℝ} (hs : ((0 : ℕ) : ℝ) + n + 2 ≤ s) {D : ℝ} (D0 : 0 ≤ D)
    (H : ∀ (a : ArchimedeanGL₃ K n) (m : IwasawaCellIndex K n) (Q : G K n), IsDiagonalElement₃ a → Q.1 ∈ ArchimedeanMaximalCompact₂ K n → Q.2 ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n) →
      (X (((a, tA m) : G K n) * Q) ≠ 0 → ∀ i, (L : FiniteAdeles₄ K) * rtF (em n.le_succ ((a, tA m) : G K n)).2 i ∈ IntegralFiniteAdeles₃ K) ∧
      X (((a, tA m) : G K n) * Q) * ∏ w, ∏ i, (1 + rtd (dv a) w i) ^ M ≤ D) (h : G K n) :
    X h * ad h ^ s ≤ D * ‖pW (fun g => (fA 0 M s g : ℂ)) (LocalMajorant n L s) h‖ := by
  obtain ⟨U, a, m, Q, hU1, hU2, ha, hQ1, hQ2, e⟩ := dec h
  have eW : X h = X (((a, tA m) : G K n) * Q) := by rw [e, mul_assoc, hN U hU1 hU2]
  have hmu : ∀ v, mu (cp v h.2) = m v := fun v => by
    have : cp v h.2 = cp v U.2 * tμ n v (m v) * cp v Q.2 := by
      have e2 : h.2 = U.2 * tA m * Q.2 := congrArg Prod.snd e
      rw [e2, map_mul, map_mul, RankinSelbergTheory.Eu.cp_tA_eq_torus_element]
    rw [this]; exact mu_eq (hU2.map _) (mem_Kf.1 hQ2 v)
  have ed : UnitaryConverseTheorem.UnfoldingMajorants.dd h.1 = dv a := by
    have e1 : h.1 = U.1 * a * Q.1 := congrArg Prod.fst e
    rw [e1]; exact dd_iwasawa_eq_dv hU1 ha hQ1
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl K), ∀ v ∉ S, cc K n L v = 0 ∧ LocalMajorantConstant (K := K) n L s v = 1 ∧ m v = 0 := by
    have hf := (cc_fin (K := K) (n := n) hL s)
    refine ⟨(Filter.eventually_cofinite.1 hf).toFinset ∪ m.support, fun v hv => ?_⟩
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.mem_support_iff, not_or, not_not] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩
  rw [whittakerProduct_form (m := fun v => m v) hmu hS]
  by_cases hX : X (((a, tA m) : G K n) * Q) = 0
  · rw [eW, hX, zero_mul]
    exact mul_nonneg D0 (mul_nonneg (UnitaryConverseTheorem.UnfoldingMajorants.zero_le_fA _ _ _ _) (Finset.prod_nonneg fun v _ => Fr_nonneg L s _ v))
  obtain ⟨hint, hb⟩ := H a m Q ha hQ1 hQ2
  replace hint := hint hX
  have hrt := fun v i => norm_eval_finiteSimpleRoot_blockEmbedding n.le_succ (T := ((a, tA m) : G K n)) rfl v i
  have hpl : ∀ v, qv v ^ (((0 : ℕ) : ℝ) * ∑ i, (bv (m v) i : ℝ) - s * ∑ i, (m v i : ℝ)) ≤ Fr n L s (fun v => m v) v := fun v =>
    place hn hs (cL_le hL v) fun i => by
      have k := mem_integralFiniteAdeles.1 (hint i) v
      rwa [map_mul, norm_mul, map_natCast, hrt v i] at k
  have hS' : ∀ v ∉ S, (fun v => m v) v = 0 := fun v hv => (hS v hv).2.2
  have eab := finiteIdeleNorm_det_eq_prod (m := fun v => m v) hmu hS'
  have ex := expo (A := 0) (s := s) (m := fun v => m v) S
  rw [← eab, pow_zero, mul_one] at ex
  have eg : gD 0 M h.1 = ∏ w, ∏ i, (1 + rtd (dv a) w i) ^ M := by
    rw [gD, UnitaryConverseTheorem.UnfoldingMajorants.iwasawaRoot_eq_diagonalRoot, ed]
    simp
  generalize hP : ∏ v ∈ S, qv v ^ (((0 : ℕ) : ℝ) * ∑ i, (bv (m v) i : ℝ) - s * ∑ i, (m v i : ℝ)) = P at ex
  have P0 : 0 ≤ P := hP ▸ Finset.prod_nonneg fun v _ => (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _).le
  have PF : P ≤ ∏ v ∈ S, Fr n L s (fun v => m v) v := hP ▸ Finset.prod_le_prod₀
    (fun v _ => (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _).le) fun v _ => hpl v
  have hG := UnitaryConverseTheorem.UnfoldingMajorants.zero_lt_gD 0 M h.1
  have hA0 := RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h.1
  have hD0 : 0 ≤ abF (adelicDet h).2 := (finiteIdeleNorm_pos₂ _).le
  rw [ad_form, Real.mul_rpow hA0.le hD0, ← ex, eW]
  rw [← eg] at hb
  generalize hX' : X (((a, tA m) : G K n) * Q) = Y at hb ⊢
  have fe : fA 0 M s h.1 = adI h.1 ^ s * (gD 0 M h.1)⁻¹ := rfl
  have f0 := UnitaryConverseTheorem.UnfoldingMajorants.zero_le_fA 0 M s h.1
  calc Y * (adI h.1 ^ s * P) = (Y * gD 0 M h.1) * (fA 0 M s h.1 * P) := by
        rw [fe]; field_simp
    _ ≤ D * (fA 0 M s h.1 * P) := mul_le_mul_of_nonneg_right hb (mul_nonneg f0 P0)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left PF f0) D0
theorem inv_X {b : Bool} {φ : G K n → ℂ} (hφ : IsSmoothBoundedCuspidal φ) (hn : 0 < n) {Φ : RankinSelbergTheory.AdelicRowVector K (Fin n) → ℂ} (U' : G K n) (h1 : IsArchimedeanUnitriangular U'.1)
    (h2 : UniT U'.2) (g : G K n) :
    ‖PartialWhittakerCoefficient (χb K b) 1 φ (U' * g)‖ * ‖Φ (lr (U' * g))‖ = ‖PartialWhittakerCoefficient (χb K b) 1 φ g‖ * ‖Φ (lr g)‖ := by
  have hUA : U' ∈ RankinSelbergTheory.Eu.AdelicUnipotent₂ K n := RankinSelbergTheory.Eu.mem_UA_iff.2 ⟨h1, h2⟩
  have hUj : UniT (jG U') := RankinSelbergTheory.Eu.uniT_jG_iff_mem_UA.2 hUA
  let v : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K n := ⟨U', RankinSelbergTheory.Eu.mem_G1_of_mem_UA hUA⟩
  have hv : v ∈ LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1 := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.2 (RankinSelbergTheory.Eu.col_one.2 hUj)
  have hχ := RankinSelbergTheory.C2.ps_b (F := K) b
  have e1 : PartialWhittakerCoefficient (χb K b) 1 φ (U' * g) = χb K b (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA v) * PartialWhittakerCoefficient (χb K b) 1 φ g :=
    RankinSelbergTheory.C2.W_V hχ (RankinSelbergTheory.C2.pa_of_au hφ.toAu) hv g
  rw [e1, norm_mul, hχ.nrm, one_mul, RankinSelbergTheory.C2.lr_N hn U' hUj g]
end CyclicBaseChange.E.S.SimpleRootWhittakerAction
namespace CyclicBaseChange.E.S
open CyclicBaseChange.E.S.SimpleRootWhittakerAction
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk SC
open UnitaryConverseTheorem.UnfoldingMajorants (fA LocalMajorant cc_fin)
open RankinSelbergTheory (G ArchimedeanGL₃ GF PartialWhittakerCoefficient χb Fix IsSmoothBoundedCuspidal RightDerivativesBounded₂ lr Rap ad pW IsRationalFundamentalDomain)
theorem wl1 : WhittakerL1Bound := by
  intro K _ _ n hn
  obtain ⟨ν, B₀, hν, hf⟩ := UnitaryConverseTheorem.UnfoldingMajorants.archimedeanMajorantIntegrable K n hn
  refine ⟨max B₀ (n + 2), fun μ D U Φ hμ hD hU hΦ σ' hσ' => ?_⟩
  have hs1 : ((0 : ℕ) : ℝ) + B₀ ≤ σ' := by simpa using (le_max_left _ _).trans hσ'
  have hs2 : ((0 : ℕ) : ℝ) + n + 2 ≤ σ' := by
    have := (le_max_right B₀ ((n : ℝ) + 2)).trans hσ'
    simp only [Nat.cast_zero, zero_add]; linarith
  obtain ⟨M, fc, fN, fi⟩ := hf 0 σ' hs1
  obtain ⟨m, L, C, L0, C0, P⟩ := pt hn hU hΦ M
  obtain ⟨c, c0, E⟩ := RankinSelbergTheory.Eu.euler K n μ D ν hμ hD hν
  have I := (E (fun g => (fA 0 M σ' g : ℂ)) (LocalMajorant n L σ') (Complex.continuous_ofReal.comp fc)
    (fun u hu g => by simp only [fN u hu g]) (fun v => UnitaryConverseTheorem.UnfoldingMajorants.continuous_iwasawaExponentMajorant) (fun v u hu g => UnitaryConverseTheorem.UnfoldingMajorants.Fl_unipotent_mul hu g) ?ae).2 fi
    (fun v => UnitaryConverseTheorem.UnfoldingMajorants.integrable_iwasawaExponentMajorant (UnitaryConverseTheorem.UnfoldingMajorants.q2 v).1 (UnitaryConverseTheorem.UnfoldingMajorants.q2 v).2 (UnitaryConverseTheorem.UnfoldingMajorants.Em_pos L σ' v).le)
    (UnitaryConverseTheorem.UnfoldingMajorants.summable_integral_norm_Fl (fun v => (UnitaryConverseTheorem.UnfoldingMajorants.Em_pos L σ' v).le) (cc_fin L0 σ'))
  case ae =>
    filter_upwards [cc_fin (K := K) (n := n) L0 σ'] with v hv
    exact ⟨by rw [LocalMajorant, UnitaryConverseTheorem.UnfoldingMajorants.iwasawaExponentMajorant_one, hv.2]; simp, fun k hk g => UnitaryConverseTheorem.UnfoldingMajorants.iwasawaExponentMajorant_mul_integral g hk⟩
  have In := I.norm
  refine ⟨m, C * ∫ z in D, ‖pW (fun g => (fA 0 M σ' g : ℂ)) (LocalMajorant n L σ') z‖ ∂μ, fun b φ B hφ hfix hs => ?_⟩
  have B0 : 0 ≤ B := RankinSelbergTheory.A1.RightDerivativesBounded.nn hs
  have hχ := RankinSelbergTheory.C2.ps_b (F := K) b
  have bd : ∀ z, (‖PartialWhittakerCoefficient (χb K b) 1 φ z‖ * ‖Φ (lr z)‖) * ad z ^ σ' ≤
      (C * B) * ‖pW (fun g => (fA 0 M σ' g : ℂ)) (LocalMajorant n L σ') z‖ :=
    mul_ad_rpow_le_norm_pW (X := fun z => ‖PartialWhittakerCoefficient (χb K b) 1 φ z‖ * ‖Φ (lr z)‖) (fun z => by positivity)
      (fun U' h1 h2 g => inv_X hφ hn U' h1 h2 g) hn L0 hs2 (by positivity)
      (fun a mm Q ha h1 h2 => P b φ B hφ hfix hs _ Q (isDiag_jG_tA ha mm) h1 h2)
  have nn : ∀ z, 0 ≤ ‖PartialWhittakerCoefficient (χb K b) 1 φ z‖ * ‖Φ (lr z)‖ * ad z ^ σ' := fun z =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (RankinSelbergTheory.ad_pos z).le _)
  have meas : Continuous fun z => ‖PartialWhittakerCoefficient (χb K b) 1 φ z‖ * ‖Φ (lr z)‖ * ad z ^ σ' :=
    ((RankinSelbergTheory.A1.continuous_partialWhittakerCoefficient hχ hφ.cont 1).norm.mul (hΦ.1.comp RankinSelbergTheory.C2.lr_cont).norm).mul
      (RankinSelbergTheory.ad_cont.rpow_const fun h => Or.inl (RankinSelbergTheory.ad_pos h).ne')
  have J := In.const_mul (C * B)
  have Int : IntegrableOn (fun z => ‖PartialWhittakerCoefficient (χb K b) 1 φ z‖ * ‖Φ (lr z)‖ * ad z ^ σ') D μ :=
    J.mono' meas.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (nn z)]; exact bd z)
  refine ⟨Int, ?_⟩
  calc ∫ z in D, ‖PartialWhittakerCoefficient (χb K b) 1 φ z‖ * ‖Φ (lr z)‖ * ad z ^ σ' ∂μ
      ≤ ∫ z in D, (C * B) * ‖pW (fun g => (fA 0 M σ' g : ℂ)) (LocalMajorant n L σ') z‖ ∂μ :=
        integral_mono Int J bd
    _ = C * (∫ z in D, ‖pW (fun g => (fA 0 M σ' g : ℂ)) (LocalMajorant n L σ') z‖ ∂μ) * B := by
        rw [integral_const_mul]; ring
end CyclicBaseChange.E.S
