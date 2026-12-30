import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.GlobalIntegralBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.ArchimedeanMellinBound
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.a12_as
open CyclicBaseChange.A.AsaiPoleTheorem
open CMBaseChange
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
open CMBaseChange.AsaiHolomorphy
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} (E : CMBaseChange.Emb K L)
include E in
set_option maxHeartbeats 1600000 in
theorem exists_quotient_growth_bounds {π : Cusp L (Fin (n + 1))} (zc : Cen π.1 0) : ∃ (S : Finset (Pl K)) (α : Pl L → Fin (n + 1) → ℂ),
      (∀ v ∉ S, ∀ w ∈ placesOver₃ L v, HeckeM (π.loc w) (α w)) ∧ ∀ S' ⊇ S, ∃ (I M : ℂ → ℂ) (x₀ : ℝ),
        Differentiable ℂ I ∧ Differentiable ℂ M ∧ (∃ s₁, M s₁ ≠ 0) ∧
        (∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v : {v // v ∉ S'} =>
          ((asaiEulerPolynomial (placesOver₃ L v.1) fun w => ms (α w)).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) a ∧ I s = M s * ((s - 1) * a)) ∧
        ∃ C' : ℝ, (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 5 → ‖I s‖ ≤ C' * (1 + ‖s‖) ^ C') ∧
          ∀ s : ℂ, ‖M s‖ ≤ C' * Real.exp (C' * ‖s‖) := by
  have hG := globPg
  have hC : Cmp := CMBaseChange.cmp
  have hJ : Conj := CMBaseChange.conj
  have hL : AsaiUnramifiedLocalIntegral := CMBaseChange.locU CMBaseChange.lit
  have hB : AsaiLocalIntegralAnyPlace := CMBaseChange.asaiLocalIntegralAnyPlace_holds CMBaseChange.cmp
  have hA := archimedeanMellinExpBound_of_cmp CMBaseChange.cmp
  set z : ℂ := 0 with hz0
  have zr : z.re = 0 := by simp [hz0]
  have u : π.Unitary := ⟨z, zr, zc⟩
  have nd0 : (nd K (Fin (n + 1)) : ℂ) ≠ 0 := by exact_mod_cast (archimedeanDimension_pos (K := K) (ι := Fin (n + 1))).ne'
  have hn := n.succ_pos
  obtain ⟨D⟩ := C4.exDat facEx RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ hn hn u u
  obtain ⟨C, hc⟩ := RankinSelbergTheory.HeckeEigenvalueBound.crude_holds₂ L _ π u
  have δ1 : ∀ᶠ w : Pl L in cofinite, ‖algebraMap L (Fv L w) E.δ‖ = 1 := by
    filter_upwards [ev_int (algebraMap L (FiniteAdeles₄ L) E.δ), ev_int (algebraMap L (FiniteAdeles₄ L) (E.δ⁻¹ : Lˣ))] with w a b
    rw [ev_alg] at a b
    rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv] at b
    exact le_antisymm a ((inv_le_one₀ (by simp)).1 b)
  have ae := E.ae.and (eventually_forall_placesOver (K := K) (δ1.and D.S.eventually_cofinite_notMem))
  let S := (Filter.eventually_cofinite.1 ae).toFinset
  have hS : ∀ v ∉ S, (Spl L v ∨ Ine L v) ∧ ∀ w ∈ placesOver₃ L v, ‖algebraMap L (Fv L w) E.δ‖ = 1 ∧ w ∉ D.S := fun v hv =>
    by_contra fun z => hv ((Set.Finite.mem_toFinset _).2 z)
  refine ⟨S, D.α, fun v hv w hw => D.h w ((hS v hv).2 w hw).2, fun S' sub => ?_⟩
  choose Wb Φb c c0 wb φb ib using fun v => hB K L E (n + 1) v (fun w => π.loc w) hn D.g
  let W : ∀ w : Pl L, GLv (Fin (n + 1)) w → ℂ := fun w => if w.under (𝓞 K) ∈ S' then Wb (w.under (𝓞 K)) w else D.W w
  let Φ : ∀ v : Pl K, (Fin (n + 1) → Fv K v) → ℂ := fun v => if v ∈ S' then Φb v else SymplecticTransfer.integralVectorIndicator _ v
  have nS : ∀ w : Pl L, w.under (𝓞 K) ∉ S' → w ∉ D.S := fun w h => ((hS _ fun z => h (sub z)).2 w (mem_placesOver_iff_under_eq.2 rfl)).2
  have hW : Adm true π W := by
    refine ⟨fun w => C4.ψt w ▸ ?_, C4.ae_spherical_of_isCasselmanShalika (S := S'.biUnion (placesOver₃ L)) (α := D.α) (ψ := psi) fun w hw => ?_⟩
    · simp only [W]; split_ifs with e
      exacts [wb _ w, (D.w w (nS w e)).1]
    · have e : w.under (𝓞 K) ∉ S' := fun z => hw (Finset.mem_biUnion.2 ⟨_, z, mem_placesOver_iff_under_eq.2 rfl⟩)
      simp only [W, if_neg e]; exact (D.w w (nS w e)).2
  have hΦ : AdmΦ Φ := C4.admΦ (S := S') (fun v => by simp only [Φ]; split_ifs; exacts [φb v, integralIndicator_mem_schwartzBruhat₂]) fun v hv => if_neg hv
  have bad : ∀ v ∈ S', E.Fl W (Φ v) = E.Fl (Wb v) (Φb v) := fun v hv => by
    simp only [Φ, if_pos hv]
    exact Fl_congr_of_eq_on_plOv E (fun w hw => by simp only [W, mem_placesOver_iff_under_eq.1 hw, if_pos hv]) _
  have good : ∀ v ∉ S', ∀ s : ℂ, 4 * |C| + 2 < s.re → Integrable (E.Fl W (Φ v) s) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN _ v) ∧
      intN (E.Fl W (Φ v) s) = ((asaiEulerPolynomial (placesOver₃ L v) fun w => ms (D.α w)).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ ∧
      1 ≤ ∫ g, ‖E.Fl W (Φ v) s g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN _ v ∧ ∫ g, ‖E.Fl W (Φ v) s g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN _ v - 1 ≤
        2 * ((n + 1) * (n + 1) : ℕ) * 2 ^ ((n + 1) * (n + 1)) * SymplecticTransfer.qv v ^ (-2 : ℝ) := fun v hv s hs => by
    have h := hS v fun z => hv (sub z)
    have q := SymplecticTransfer.one_lt_residueCard₇ v
    have q2 := SymplecticTransfer.two_le_residueCard₃ v
    have l : (SymplecticTransfer.qv v ^ (2 * |C|)) ^ 2 * SymplecticTransfer.qv v ^ (-s.re) ≤ SymplecticTransfer.qv v ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le q.le (by push_cast; linarith)
    have l2 : SymplecticTransfer.qv v ^ (-2 : ℝ) ≤ 1 / 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le q.le (show (-2 : ℝ) ≤ -1 by norm_num)).trans ?_
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos q2
    have l0 : 0 ≤ (SymplecticTransfer.qv v ^ (2 * |C|)) ^ 2 * SymplecticTransfer.qv v ^ (-s.re) := by positivity
    simp only [Φ, if_neg hv]
    refine (fun hy => ?_) (?_ : ∀ w ∈ placesOver₃ L v, SymplecticTransfer.Unram w (psi w) ∧ ‖algebraMap L (Fv L w) E.δ‖ = 1 ∧
      SymplecticTransfer.IsCasselmanShalika (psi w) (D.α w) (W w) ∧ ∀ i, D.α w i ≠ 0 ∧ ‖D.α w i‖ ≤ SymplecticTransfer.qv v ^ (2 * |C|))
    · obtain ⟨a, b, c, d⟩ := (hL K L E (n + 1) v W D.α (SymplecticTransfer.qv v ^ (2 * |C|)) s hn h.1 hy
        (Real.one_le_rpow q.le (by positivity))).2 (by linarith)
      exact ⟨a, b, c, (sub_le_sub_right d 1).trans ((pow_bd _ l0 (l.trans l2)).trans (by gcongr))⟩
    intro w hw
    have x := (h.2 w hw).2
    refine ⟨D.u w x, (h.2 w hw).1, ?_, fun i => ⟨hecke_ne (D.h w x) i, (hc w _ (D.h w x) i).1.trans ?_⟩⟩
    · simp only [W, mem_placesOver_iff_under_eq.1 hw, if_neg hv]; exact (D.w w x).2
    · refine (Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ w).le (le_abs_self C)).trans ?_
      rw [Real.rpow_mul (by linarith), Real.rpow_two]
      refine Real.rpow_le_rpow (SymplecticTransfer.residueCard_pos₃ w).le ?_ (abs_nonneg C)
      rcases h.1 with y | y
      · rw [(y.2 ⟨w, hw⟩).1]; nlinarith
      · exact (y.2 ⟨w, hw⟩).1.le
  let μ : Measure (G K (n + 1)) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨DN, dN⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds K (n + 1) μ hμ).1 0
  obtain ⟨ν, hν⟩ := (RankinSelbergTheory.L1.sec K (n + 1)).1
  obtain ⟨e, e0, Eu⟩ := LocalIntegrandEulerProduct.euler_ex RankinSelbergTheory.Eu.euler hμ dN hν
  have LE := le_of E hC hn u hW hΦ
  set s₀ : ℂ := 2
  obtain ⟨Ω, hΩ, A⟩ := hA K L E (n + 1) ν s₀ hν
  obtain ⟨f, kf, g⟩ := hG K L E n π z zr zc μ DN hμ dN Ω hΩ
  obtain ⟨I, dI, eI, pI, gI⟩ := g W Φ hW hΦ
  obtain ⟨a1, a2, a3, a4⟩ := A f kf
  have pc : ∏ v ∈ S', c v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => c0 v
  set Mf : ℂ → ℂ := fun s => (nd K (Fin (n + 1)) : ℂ) * (e * (∫ h, f (E.κI h) * (adI h : ℂ) ^ s ∂ν) * ∏ v ∈ S', c v)
    with hMf
  refine ⟨I, Mf, 4 * |C| + 2, dI, ((a2.const_mul _).mul_const _).const_mul _,
    ⟨s₀, mul_ne_zero nd0 (mul_ne_zero (mul_ne_zero (by exact_mod_cast e0.ne') a3) pc)⟩, fun s hs => ?_, ?_⟩
  obtain ⟨c1, -, -, -, -, -, -, -, c9, -⟩ := hC K L E (n + 1)
  have cf : Continuous fun h => f (E.κI h) * (adI h : ℂ) ^ s :=
    (kf.1.comp ((continuous_const.mul (c1.comp (by fun_prop))).mul continuous_const).fst).mul
      ((ad_cpow_cont s).comp (by fun_prop))
  have nf : ∀ a, IsArchimedeanUnitriangular a → ∀ h, f (E.κI (a * h)) * (adI (a * h) : ℂ) ^ s = f (E.κI h) * (adI h : ℂ) ^ s := fun a ha h => by
    have k1 : E.κI (a * h) = E.κI a * E.κI h := by
      rw [Emb.κI, show ((a * h, 1) : G K (n + 1)) = (a, 1) * (h, 1) by simp]
      show _ = (E.κ (a, 1) * E.κ (h, 1)).1
      simp only [Emb.κ, map_mul]; congr 1; group
    have k2 : adI (a * h) = adI h := by
      rw [adI, show ((a * h, 1) : G K (n + 1)) = (a, 1) * (h, 1) by simp]
      exact ad_N _ (unitriangular_of_archimedean_unipotent ha) _
    rw [k1, kf.2.2.1 _ (c9 a ha).1, (c9 a ha).2, one_mul, k2]
  have hi : IntegrableOn (pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) fun v => E.Fl W (Φ v) s) DN μ := by
    rw [← localRankinSelbergIntegrand_eq_asaiLocalIntegrand]
    refine (Eu _ _ cf nf (LE.continuous_localRankinSelbergIntegrand s) (fun v a ha g => LE.localRankinSelbergIntegrand_unipotent_mul s v ha g) (LE.FF_almostEverywhereSpherical s)).2 (a1 s) ?_ ?_ <;> rw [localRankinSelbergIntegrand_eq_asaiLocalIntegrand]
    · intro v
      by_cases hv : v ∈ S'
      · simp only [bad v hv]; exact (ib v s).1
      · exact (good v hv s hs).1
    · refine ((SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := K) one_lt_two).mul_left
        (2 * ((n + 1) * (n + 1) : ℕ) * 2 ^ ((n + 1) * (n + 1)) : ℝ)).of_norm_bounded_eventually ?_
      filter_upwards [S'.eventually_cofinite_notMem] with v hv
      rw [Real.norm_of_nonneg (sub_nonneg.2 (good v hv s hs).2.2.1)]
      exact (good v hv s hs).2.2.2
  have f0 : (fun h => f (E.κI h) * (adI h : ℂ) ^ s) ≠ 0 := fun z => by
    simpa [Emb.κI, Emb.κ, kf.2.1, adI, show ((1, 1) : G K (n + 1)) = 1 from rfl, ad, (ideleNorm_pos₂ _).ne'] using congrFun z 1
  obtain ⟨a, p, q⟩ := LE.euler Eu s (fun _ => ⟨cf, nf⟩) (localRankinSelbergIntegrand_eq_asaiLocalIntegrand E W Φ s ▸ hi) f0
  have p' : HasProd (fun v => intN (E.Fl W (Φ v) s)) a := by
    have : HasProd (fun v => intN (LocalRankinSelbergIntegrand (W1 E W) (fun _ _ => 1) Φ s v)) a := p
    rwa [localRankinSelbergIntegrand_eq_asaiLocalIntegrand] at this
  have ec : ∀ v ∈ S', intN (E.Fl W (Φ v) s) = c v := fun v hv => by rw [bad v hv]; exact (ib v s).2
  have r := hp_compl S' p' fun v hv => ec v hv ▸ c0 v
  rw [Finset.prod_congr rfl fun v hv => congrArg (·⁻¹) (ec v hv), Finset.prod_inv_distrib,
    funext fun v : {v // v ∉ S'} => (good v.1 v.2 s hs).2.1] at r
  refine ⟨_, r, ?_⟩
  rw [eI s (by linarith [abs_nonneg C]) hi, ← localRankinSelbergIntegrand_eq_asaiLocalIntegrand, q]
  simp only [hMf, hz0, add_zero]
  field_simp
  ring_nf
  · obtain ⟨CI, hCI⟩ := gI (-1) 5
    obtain ⟨CA', hCA⟩ := a4
    set K₀ : ℝ := ‖(nd K (Fin (n + 1)) : ℂ)‖ * (‖(e : ℂ)‖ * ‖∏ v ∈ S', c v‖) with hK₀
    set C1 := max (max CI 1) (K₀ * max CA' 0 + 1) with hC1d
    have hC1 : 1 ≤ C1 := le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨C1, fun s h1 h2 => ?_, fun s => ?_⟩
    · have hb := hCI s h1 h2
      have h1s : 1 ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
      calc ‖I s‖ ≤ CI * (1 + ‖s‖) := hb
        _ ≤ C1 * (1 + ‖s‖) := mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by linarith)
        _ ≤ C1 * (1 + ‖s‖) ^ C1 := mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le h1s hC1) (by linarith)
    · have hI := hCA s
      have hK0 : 0 ≤ K₀ := by positivity
      have hEs : Real.exp ‖s‖ ≤ Real.exp (C1 * ‖s‖) :=
        Real.exp_le_exp.2 (le_mul_of_one_le_left (norm_nonneg _) hC1)
      have hK1 : K₀ * max CA' 0 ≤ C1 := le_trans (by linarith) (le_max_right _ _)
      show ‖(nd K (Fin (n + 1)) : ℂ) * ((e : ℂ) * (∫ h, f (E.κI h) * (adI h : ℂ) ^ s ∂ν) * ∏ v ∈ S', c v)‖ ≤ _
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖(nd K (Fin (n + 1)) : ℂ)‖ * (‖(e : ℂ)‖ * ‖∫ h, f (E.κI h) * (adI h : ℂ) ^ s ∂ν‖ * ‖∏ v ∈ S', c v‖)
          ≤ ‖(nd K (Fin (n + 1)) : ℂ)‖ * (‖(e : ℂ)‖ * (max CA' 0 * Real.exp ‖s‖) * ‖∏ v ∈ S', c v‖) := by
            gcongr
            exact hI.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        _ = K₀ * max CA' 0 * Real.exp ‖s‖ := by rw [hK₀]; ring
        _ ≤ C1 * Real.exp (C1 * ‖s‖) :=
            mul_le_mul hK1 hEs (Real.exp_pos _).le (by linarith)

end ArtinGaloisProofs.a12_as
