import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.LowerBound.DeterminantSplitting
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanBounds.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_low0
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open GeneralLinearForms.Proofs₂.PoincareParseval_cut GeneralLinearForms.ArchimedeanWhittaker

theorem gap {a' a : ℝ} {w z : ℂ} (hw : HasHalfIntegerRealPart w) (hz : HasHalfIntegerRealPart z) : (w - z).re ≤ a' - min (a' + 1 / 2) (-a) ∨ a + min (a' + 1 / 2) (-a) ≤ (w - z).re := by
  obtain ⟨p, hp⟩ := hw
  obtain ⟨q, hq⟩ := hz
  have h1 := min_le_left (a' + 1 / 2) (-a)
  have h2 := min_le_right (a' + 1 / 2) (-a)
  rw [sub_re]
  rcases le_or_gt q p with h | h
  · have : (q : ℝ) ≤ p := by exact_mod_cast h
    right; linarith
  · have : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
    left; linarith

theorem main : ConverseTheoremPreliminaries.St_base → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.St_cof → PoincareParseval.UnipotentQuotientFiniteMeasure → PoincareParseval.ExistsDataOffFiniteSet → PoincareParseval.St_b1 → PoincareParseval.TensorProductAdapted → PoincareParseval.St_cut → PoincareParseval.AdaptedMeasureIsQuotientMeasure → PoincareParseval.AdaptedWeightedL2Inequality → ArchimedeanBounds.LaplaceTransformODEBound → PoincareParseval.St_low0 := by
  intro B hpc hcof hn hda hb1 hten hcut hq hPP hode k _ _ _ 𝕜 _ P m hm ν W hP hν hfl hHI cW nW W1
  have A := hpc k 𝕜 P m
  obtain ⟨i1, i2, -⟩ := hcof 𝕜 m
  have := hν.1
  obtain ⟨D, hD, -, -, -, hT⟩ := hda k m ∅ hfl
  obtain ⟨b, hb, b1⟩ := hb1 k m D W hD cW nW W1
  refine ⟨P.lam b, hq k 𝕜 P m D b hP hb b1, fun a' a u h1 h2 h3 hu => ?_⟩
  have T := fun f => hten k 𝕜 P m D b f (hP.fin _) (hP.fin _) (hP.fin _) hb
  obtain ⟨L, hL⟩ := (T 0).2.2
  set ε := min (a' + 1 / 2) (-a) with hε
  have ε0 : 0 < ε := lt_min (by linarith) (by linarith)
  set X := ENNReal.ofReal (Real.exp L) ^ 2
  set Y := ENNReal.ofReal (ε⁻¹ ^ (2 * (u.length * m)))
  have X0 : X ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have Y0 : Y ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨X * (Y * X), ENNReal.mul_lt_top X0.lt_top (ENNReal.mul_lt_top Y0.lt_top X0.lt_top), fun ω α α' f hω hα cf tf nf => ?_⟩
  have ad : ∀ f : GL (Fin m) 𝕜 → ℂ, Continuous f → TyN ek f → HasCompactSupportModUnipotent f → IsAdapted₂ D (P.placeTensor f b) := fun f c t n => (T f).1 c (by simpa only [hP.psi] using t) n
  have cc : ∀ β, IsContinuousCompactSupport₅ β → Continuous (AdaptedFunctions.cj ν (MonoidHom.id _) β f) := fun β hβ => continuous_convolution_along_hom ν continuous_id hβ cf
  have ac : ∀ β, IsContinuousCompactSupport₅ β → IsAdapted₂ D (P.placeTensor (AdaptedFunctions.cj ν (MonoidHom.id _) β f) b) := fun β hβ => ad _ (cc β hβ)
    (fun y g hy => by simp only [AdaptedFunctions.cj, mul_assoc, tf y _ hy, ← integral_const_mul, mul_left_comm (β _)]) (by
      obtain ⟨Ω, hΩ, hs⟩ := nf
      obtain ⟨Ω', hΩ', hs'⟩ := exists_isCompact_unipotentSaturation_of_mul_mem (j := MonoidHom.id (GL (Fin m) 𝕜)) continuous_id hβ.2.isCompact hΩ
      refine ⟨Ω', hΩ', fun g hg => by_contra fun h0 => hg ?_⟩
      refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_zero _ _)
      by_contra h4
      exact h0 (hs' g x (subset_tsupport _ (left_ne_zero_of_mul h4)) (hs _ (right_ne_zero_of_mul h4))))
  have mω : Measurable fun x => ENNReal.ofReal (ω x) ^ 2 := hω.1.measurable.ennreal_ofReal.pow_const 2
  have key := hPP k m hm D Unit _ (fun _ => P.placeTensor (AdaptedFunctions.cj ν (MonoidHom.id _) α' f) b) (fun x => ENNReal.ofReal (ω x) ^ 2) (fun _ x => Y * ENNReal.ofReal (ω x) ^ 2) hD (ac α hα.1)
    (fun _ => ac α' hα.2.1) mω (fun _ => mω.const_mul Y) fun t φ d₀ d ht ⟨hφ, cl, _⟩ iw e0 e1 => by
      obtain ⟨l, hl, wk⟩ := hHI φ hφ (hT ⟨m, hm, φ, hφ⟩ rfl cl iw)
      have wk : WkI ν P.j l φ := wk φ cl
      obtain ⟨c1, c2, c3, -⟩ := hcut k m D _ t hD ht (ad f cf tf nf)
      have e : ∀ β, unipotentSaturationCutoff D.u₂ t (P.placeTensor (AdaptedFunctions.cj ν (MonoidHom.id _) β f) b) = AdaptedFunctions.cj ν P.j β (unipotentSaturationCutoff D.u₂ t (P.placeTensor f b)) := fun β => by
        rw [(T _).2.1, (T _).2.1, ten_cj_eq_cj_ten A]
      have := hode a' a ε ω ((u : Multiset ℂ).bind fun w => l.map (w - ·)) d₀ (d ()) ε0 h2 hω (fun z hz => by
        obtain ⟨w, hw, hz⟩ := Multiset.mem_bind.1 hz
        obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
        exact gap (hu w (Multiset.mem_coe.1 hw)) (hl z' hz')) e0.1 (e1 ()).1 fun s => by
          have cs : Continuous fun x : ℝ => exp (s * x) := by fun_prop
          rw [e0.2 _ cs, (e1 ()).2 _ cs, e, e, fac B hn A hP hν hα c1 c2 c3 hφ.cont hφ.bdd (fun γ g _ => hφ.inv γ g) wk s]
          congr 1
          rw [Multiset.map_bind, Multiset.prod_bind]
          simp only [Multiset.map_map, Multiset.map_coe, Multiset.prod_coe, Function.comp_def]
      have cd : ((u : Multiset ℂ).bind fun w => l.map (w - ·)).card = u.length * m := by
        rw [Multiset.card_bind]
        simp [wk.1, Function.comp_def]
      rw [cd] at this
      simp only [Finset.univ_unique, Finset.sum_singleton, mul_left_comm _ Y]
      rw [lintegral_const_mul' _ _ Y0]
      exact this
  simp only [Finset.univ_unique, Finset.sum_singleton, mul_left_comm _ Y] at key
  rw [lintegral_const_mul' _ _ Y0] at key
  rw [weightedNorm_eq_lintegral_tensor B A hP hb.cont hω.1 (cc α hα.1), weightedNorm_eq_lintegral_tensor B A hP hb.cont hω.1 (cc α' hα.2.1), mul_assoc, mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (key.trans (mul_le_mul_right ?_ _)) _)
  all_goals
    rw [← lintegral_const_mul' _ _ X0]
    refine lintegral_mono fun h => ?_
    by_cases h0 : b (P.off h) = 0
    · simp [AdelicFactorPlace.placeTensor, h0]
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
  · have := ofReal_weight_add_sq_le_exp_sq_mul (L := L) hω h1 h2 h3 (x := lnd h) (y := -lnd (P.off h)) (by rw [abs_neg]; exact hL h h0)
    rwa [show lnd h + -lnd (P.off h) = ld (P.π h) by rw [lnd_eq_ld_add_lnd_off B A hP h]; ring] at this
  · rw [lnd_eq_ld_add_lnd_off B A hP h]
    exact ofReal_weight_add_sq_le_exp_sq_mul hω h1 h2 h3 (hL h h0)

end GeneralLinearForms.Proofs₂.PoincareParseval_low0
