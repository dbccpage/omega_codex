import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankHypotheses

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairIntegralUnequalRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdelicAnalysis.TrivialExtensionDatumExists → ReductionTheory.St_mat → MirabolicExpansion.St_co1 →
    MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientColumnMeanZero → MirabolicExpansion.CoefficientFourierRelation → MirabolicExpansion.CoefficientSatakeParameters → MirabolicExpansion.ProductOfCoefficientTowers → MirabolicExpansion.St_half → MirabolicExpansion.TowerCharacterTwist → MirabolicExpansion.St_base → ExistsPreparedData → RankinSelbergAuxiliaryStatement →
    TestVectorFamilyLowerRank → St_con3 → St_end → PairIntegrandLocalFactors → St_tri → AdelicAnalysis.AllIdeleLogNormProperties → St_I3 := by
  intro hq hadl hbas hcmp hpsi hdif hdat hm h1 h2 h3 h4 _ hP hh hM hbase hprep hfit hfam hcon hend hloc htri _ k _ _
  have := hadl k
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨X, hι, hc, -⟩ := hdat k
  obtain ⟨S₀, hS₀⟩ := dS0 (hbas k) hD
  refine ⟨S₀, fun f g S₁ a b hmn' hf hg => ?_⟩
  have hmn : g.n < f.n := hmn'
  obtain ⟨⟨t', -, ht'⟩, -⟩ := hbase k f.n 1 D (S₁ : Set (Pl k)) one_ne_zero hD
  have hB1 : Base 1 D (S₁ : Set (Pl k)) t' := ht' _ subset_rfl (fun v h h' => absurd h h')
  obtain ⟨η, M₁, φ, hφ, hW, hA⟩ := hprep k k X f S₁ a 1 D t' one_ne_zero hD (parUp hf) (by rw [placesOver_self_unequalRankBounds]; exact hB1)
  obtain ⟨η', M₁', φ', hφ', hW', hB⟩ := hprep k k X g S₁ b (-1) D (t' ∘ Fin.castLE hmn.le) (neg_ne_zero.2 one_ne_zero) hD
    (parUp hg) (by rw [placesOver_self_unequalRankBounds]; exact base_res hmn.le hB1)
  rw [placesOver_self_unequalRankBounds] at hA hB
  have hmem := hφ'.mem
  rw [placesOver_self_unequalRankBounds] at hmem
  have hlev' : Lev Set.univ M₁' φ' := by
    have := hφ'.lev
    rwa [ideleEmbedding_eq_id X.toExt hι] at this
  have hβ : 0 < ‖co (-1) 0 φ' (dg (t' ∘ Fin.castLE hmn.le))‖ := norm_pos_iff.2 hW'
  have hκ : 0 ≤ ((f.n : ℝ) - g.n) / 2 := by
    have : (g.n : ℝ) < f.n := by exact_mod_cast hmn
    linarith
  refine ⟨0, ((f.n : ℝ) - g.n) / 2 + g.n, ?_, fun r R hr hR => ?_⟩
  · have : (1 : ℝ) ≤ g.n := by exact_mod_cast g.pos
    linarith
  obtain ⟨εe, hεe, -, hE⟩ := hend k g.n (((f.n : ℝ) - g.n) / 2) R g.pos hκ hR
  obtain ⟨εt, hεt, hT⟩ := htri k g.n
  obtain ⟨ε₂, hε₂, hcl⟩ := close (hcmp k g.n) (co_cont h1 (-1) 0 φ') (dg (t' ∘ Fin.castLE hmn.le))
    (β := ‖co (-1) 0 φ' (dg (t' ∘ Fin.castLE hmn.le))‖ / 4) (by positivity)
  have hε : 0 < min εe (min εt ε₂) := lt_min hεe (lt_min hεt hε₂)
  obtain ⟨ε', CB, M₀, K, e, hε', hF⟩ := hfam k g.n f.n hmn X η S₁ a (M₁ * M₁') φ t' D _ g.pos hε hι hD
    (prepared_mul_modulus hι hφ hφ'.md)
  obtain ⟨Ce, hCe⟩ := hE (t' ∘ Fin.castLE hmn.le) ε' ‖φ'‖ M₀ K (co 1 0 φ (dg t')) (1 + ((0 : ℝ) : ℂ) * I) _ hε' hW hβ (by simp)
  obtain ⟨C3, hC3⟩ := hcon k g.n g.pos
  obtain ⟨Cf, hCf⟩ := hfit k k X D (M₁ * M₁') r S₁ hr (mul_modulus hφ.md hφ'.md)
  refine ⟨|Ce| * (1 + |C3| * CB * ‖φ'‖) + (CB + |Ce| * e) * |Cf|, fun S hS hS0 χ e' hχ hχr hch => ?_⟩
  obtain ⟨M, hfit', hln⟩ := hCf S hS
  have hBS : Base 1 D (S : Set (Pl k)) t' := by
    refine ht' _ (Finset.coe_subset.2 hS) (fun v hv hv' => ?_)
    rw [hS₀ v (fun h0 => hv' (hS0 (Finset.mem_inter.2 ⟨hv, h0⟩)))]
    simp
  obtain ⟨w, hw, hwb, hfamS, hwhi⟩ := hF S hS r M hfit' (by rw [hc]; exact hBS)
  simp only [hc] at hwb hfamS hwhi
  have hIn : In η' (S : Set (Pl k)) b φ' := ⟨hmem.1, hmem.2.1, fun v hv => hmem.2.2 v (fun h => hv (hS h))⟩
  obtain ⟨hCB, s1, s2, s3, s4, s5⟩ := stepS hpsi hm h1 h2 h3 h4 hP hh hM hloc X hι hc D hD hmn g.pos S t' hBS η η' a b φ' hIn
    w hw χ e' hχ hch (fun v hv => ⟨hA v (fun h => hv (hS h)), hB v (fun h => hv (hS h))⟩) _ ε' M (M ^ e) M₀ K _ hfamS hW hε'
    hwhi hW' CB (ln M) hwb C3 hC3 (1 + ((0 : ℝ) : ℂ) * I)
  have hMd : IsModulus₂ (S : Set (Pl k)) M := hfit'.md
  have hMle : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M₁'.val‖ := fun v => by
    refine (norm_localPart_le_of_integral_mul_inv hfit'.le v).trans ?_
    rw [Units.val_mul, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ.md.2.1 v)
  have good := hCe S _ M (M ^ e) (fun p g => co 1 p w (up hmn.le g))
    (fun g => co (-1) 0 φ' g * χ (GeneralLinearGroup.det g))
    (co (-1) 0 φ' (dg (t' ∘ Fin.castLE hmn.le)) * χ (GeneralLinearGroup.det (dg (t' ∘ Fin.castLE hmn.le))))
    (fun v Y => eulerFactorPolynomial (ten (a v) (b v)) (e' v * Y)) 0 (C3 * (CB * Real.exp (CB * -ln M) * ‖φ'‖)) (min_le_left _ _) (pow_modulus hMd e)
    hfamS (fun x => by rw [norm_mul, hχ.abs, mul_one]; exact co_le h1 _ _ _ _) (by rw [norm_mul, hχ.abs, mul_one])
    (fun σ hσ => by
      have hχσ : χ (GeneralLinearGroup.det σ) = 1 := (hT r χ hr hχr).2 S M σ hfit'.lt
        ⟨hσ.1.trans ((min_le_right _ _).trans (min_le_left _ _)), hσ.2⟩
      simp only [map_mul, hχσ, mul_one]
      rw [near_inf (hcmp k g.n) (co_lev h1 (-1) 0 hlev') hMle _ σ hσ, ← sub_mul, norm_mul, norm_mul, hχ.abs, mul_one, mul_one]
      exact hcl σ (hσ.1.trans ((min_le_right _ _).trans (min_le_right _ _))))
    (fun y x hy => by
      rw [chi_unr (hbas k) (hcmp k g.n) hχ (S : Set (Pl k)) e' (fun v hv => hch v hv) y x hy]
      congr 1
      refine co_lev h1 (-1) 0 hlev' y x (near_univ hy fun v hv => ?_)
      rw [hφ'.md.2.2 v (fun h => hv (hS h))]
      simp)
    s1 s2 s3 s4 s5
  refine good_mono good ?_ (fun h => absurd rfl h)
  rw [ln_modulus_pow hMd e]
  have := last_bound Ce C3 CB ‖φ'‖ Cf (-ln M) (lg S) e hCB (norm_nonneg _) (by linarith [ideleLogNorm_modulus_nonpos hMd]) hln (one_le_logSize_finset hq S)
  have e2 : -Ce * ((e : ℝ) * ln M) = Ce * ((e : ℝ) * -ln M) := by ring
  rw [e2]; exact this

end GeneralLinearForms.Proofs₂.PairIntegralUnequalRank
