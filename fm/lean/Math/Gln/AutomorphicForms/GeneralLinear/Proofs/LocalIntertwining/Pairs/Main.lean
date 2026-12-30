import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Pairs.DualSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Multiplicativity.Pair

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalIntertwining

namespace GeneralLinearForms.Proofs₂.LocalIntertwiningPairs
open GeneralLinearForms.Proofs₂.GammaMultiplicativityPair (q_gt small_level_mono_of_norm_le act_single pack)

theorem ev {k : Type} [Field k] [NumberField k] {v : Pl k} {S' : Finset (Pl k)} {a' : Sys k} {e : Pl k → ℂ} {ζ : ℂ} {Γ Γ' bR bL E₁ E₂ E₃ op j j' : ℂ → ℂ} {σ : ℝ} {K₀ : ℂ}
    (h : EvaluationsWithTiedConstants v S' a' e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ K₀) : EntireGlobalIntegrals v S' a' e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ := by
  obtain ⟨d1, d2, d3, d4, d5, d6, h0, C₁, C₂, C₃, C₄, C₅, C₆, hC1, hC2, hC3, hC4, hC5, hC6, -, hh⟩ := h
  exact ⟨d1, d2, d3, d4, d5, d6, h0, C₁, C₂, C₃, C₄, C₅, C₆, hC1, hC2, hC3, hC4, hC5, hC6, hh⟩

theorem main : ExistsInfinitelyManyUnitaryTwists → ExistsPreparedData → GodementJacquetEquationIsobaricSum → PreparedPairIntegralEvaluation → St_e1 → LocalSeriesHolomorphicExtension → LocalWhittakerFactorModerateGrowth → InvolutionPreservesLocalWhittaker → TranslatesPreserveLocalWhittaker → SeriesRationalityNearZero → St_gl → St_core → PairLocalSeriesRelation := by
  intro hchi hprep hgjY hev he1 hLz hmgl hthl hactl hrt2 hgl hcore
  intro k _ _ _ _ v m c S a b ϖ Φ Ξ w w' κ κ' t₀ μv V Y o' hm hv hUn hϖ hAA hAA' hFk hFk' ht0 hSw hSw' hCut hY hGs
  obtain ⟨r, Φ₁, κ₁, hPD⟩ := hprep k v m c S a b ϖ Φ Ξ w w' κ κ' t₀ hm hv hUn hϖ hAA hAA' hFk hFk' ht0 hSw hSw'
  obtain ⟨Pg, Qg, A, B, hPg, hQg, hdiv, hG⟩ := hgjY k v S Y (tn a b) o' hv hY hGs
  obtain ⟨Z, hZinf, hZ⟩ := hchi k v S (m + ∑ i, (Y.f i).n) hv
  have hq := q_gt v
  have hc0 : c ≠ 0 := hUn.1
  obtain ⟨hWw, hSw1, hWw', hSw1'⟩ := hPD.wh
  have hκ1 : κ₁ ≠ 0 := by
    intro h; apply hPD.zr.2; simp [RamifiedPartIntegral, h]
  have hκ' : κ' ≠ 0 := by
    intro h; apply hPD.zr.2; simp [RamifiedPartIntegral, h]
  have hMw : Mgl v w := hmgl k v (m + 1) r c Φ₁ w κ₁ hPD.isPreparedVector.mg hPD.fk hκ1
  have hMw' : Mgl v w' := hmgl k v m r (-c) Ξ w' κ' hPD.mgX hPD.fk' hκ'
  obtain ⟨p1, p2, t1, ht1, ht1le, p3⟩ := pack hactl v (m + 1) c t₀ w μv ht0.1 hWw hSw1 hMw
  have T1 := hthl k v (m + 1) c t1 (act μv w)
  have T1' := hthl k v m (-c) t1 w'
  obtain ⟨K, ρ₁, f, hρ₁, hf, hfx, -⟩ := hLz k v m c (ϖ v) t1 (act μv w ∘ th) (w' ∘ th) hc0 hm (hϖ v) ht1 (T1.1 p1) (T1.2.1 p3) (T1.2.2.1 p2)
    (T1'.1 hWw') (T1'.2.1 (small_level_mono_of_norm_le hSw1' ht1le)) (T1'.2.2.1 hMw')
  obtain ⟨r1, r2, t2, ht2, ht2le, r3⟩ := pack hactl v (m + 1) c t₀ w (Finsupp.single (th 1)⁻¹ 1) ht0.1 hWw hSw1 hMw
  obtain ⟨s1, s2, t3, ht3, ht3le, s3⟩ := pack hactl v (m + 1) c t2 _ (μv.mapDomain transposeInverse₃) ht2 r1 r3 r2
  obtain ⟨u1, u2, t4, ht4, ht4le, u3⟩ := pack hactl v m (-c) t₀ w' (Finsupp.single (th 1)⁻¹ 1) ht0.1 hWw' hSw1' hMw'
  rw [← act_single] at s1 s2 s3 u1 u2 u3
  obtain ⟨t5, ht5, h53, h54⟩ : ∃ t5 : v.adicCompletion k, t5 ≠ 0 ∧ ‖t5‖ ≤ ‖t3‖ ∧ ‖t5‖ ≤ ‖t4‖ := by
    rcases le_total ‖t3‖ ‖t4‖ with h | h
    · exact ⟨t3, ht3, le_rfl, h⟩
    · exact ⟨t4, ht4, h, le_rfl⟩
  obtain ⟨K', ρ₂, f', hρ₂, hf', hfx', -⟩ := hLz k v m c (ϖ v) t5 (w3 μv w) (fun h => w' (h * (th 1)⁻¹)) hc0 hm (hϖ v) ht5 s1 (small_level_mono_of_norm_le s3 h53) s2
    u1 (small_level_mono_of_norm_le u3 h54) u2
  have key : ∀ ζ ∈ Z, ∃ (T : Finset (Pl k)) (e : Pl k → ℂ) (E₁ E₂ E₃ op j j' : ℂ → ℂ) (σ : ℝ) (Zf : ℂ → ℂ) (cc bb : ℂ) (σ' : ℝ),
      EvaluationsWithTiedConstants v (S ∪ T) (tn a b) e ζ (LocalPairPowerSeries v (ϖ v) (act μv w ∘ th) (w' ∘ th) fun _ => 1) (LocalPairPowerSeries v (ϖ v) (w3 μv w) (fun h => w' (h * (th 1)⁻¹)) fun _ => 1)
        (RamifiedPartIntegral (S.erase v) κ₁ κ') (RamifiedPartIntegral (S.erase v) (κ₁ ∘ th) (κ' ∘ th)) E₁ E₂ E₃ op j j' σ (V * w 1 * w' 1) ∧
      GJi v (S ∪ T) (tn a b) e ζ Pg Qg A B Zf cc bb σ' ∧ ‖ζ‖ = 1 ∧ E₁ ≠ 0 ∧ E₂ ≠ 0 ∧ E₃ ≠ 0 := by
    intro ζ hζ
    obtain ⟨hn, χ, T, e, hTw⟩ := hZ ζ hζ
    obtain ⟨E₁, E₂, E₃, op, j, j', σ, hE⟩ := hev k v m c S a b r ϖ Φ₁ Ξ w w' κ₁ κ' t₀ μv V _ T χ e ζ hPD hCut (Nat.le_add_right _ _) hTw hn
    obtain ⟨Zf, cc, bb, σ', hJ⟩ := hG T _ χ e ζ hTw (fun i => le_trans (Finset.single_le_sum (f := fun i => (Y.f i).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_left _ _))
    have hζ0 : ζ ≠ 0 := by
      intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
    obtain ⟨n1, n2, n3⟩ := he1 k v _ _ e ζ _ _ _ _ E₁ E₂ E₃ op j j' σ Pg Qg A B Zf cc bb σ' (ev hE) hJ hQg hζ0 hPD.zr.1 hPD.zr.2
    exact ⟨T, e, E₁, E₂, E₃, op, j, j', σ, Zf, cc, bb, σ', hE, hJ, hn, n1, n2, n3⟩
  obtain ⟨ζ₀, hζ₀⟩ := hZinf.nonempty
  obtain ⟨T, e, E₁, E₂, E₃, op, j, j', σ, Zf, cc, bb, σ', hE, hJ, hn, n1, n2, n3⟩ := key ζ₀ hζ₀
  obtain ⟨PΓ, QΓ, ρ', hPΓ, hQΓ, hρ', hrel⟩ := hrt2 k v _ _ e ζ₀ _ _ _ _ E₁ E₂ E₃ op j j' σ Pg Qg A B Zf cc bb σ' K K' (min ρ₁ ρ₂) f f' (ev hE) hJ hn n1 n3 (lt_min hρ₁ hρ₂)
    (hf.mono (Metric.ball_subset_ball (min_le_left _ _))) (hf'.mono (Metric.ball_subset_ball (min_le_right _ _)))
    (fun x hx hxn => ⟨hfx x hx (lt_of_lt_of_le hxn (min_le_left _ _)), hfx' x hx (lt_of_lt_of_le hxn (min_le_right _ _))⟩)
  obtain ⟨ρ3, hρ3, hdual⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ →
      LocalPairPowerSeries v (ϖ v) (w3 μv w) (fun h => w' (h * (th 1)⁻¹)) (fun _ => 1) x * PΓ.eval (x / √(q v)) = (V * w 1 * w' 1) ^ 2 * QΓ.eval (x / √(q v)) := by
    obtain ⟨dE1, _, dE3, _, _, _, _, C₁, C₂, C₃, C₄, C₅, C₆, hC1, hC2, hC3, hC4, hC5, hC6, hC, hev'⟩ := hE
    refine dual hq ζ₀ hn _ _ E₁ E₃ dE1 dE3 n1 (max σ σ') C₁ C₃ C₄ C₆ _ hC3 hC4 hC ?_ ?_ PΓ QΓ ρ' hρ' hrel K' ρ₂ f' hρ₂ hf' hfx'
    · intro s hs
      obtain ⟨L, L', l1, l2, -⟩ := hJ.2.2.2 s (lt_of_le_of_lt (le_max_right _ _) hs)
      obtain ⟨a1, -, a3, -, -, -⟩ := hev' s (lt_of_le_of_lt (le_max_left _ _) hs) L L' l1 l2
      rw [a1, a3]; ring
    · intro s hs
      obtain ⟨L, L', l1, l2, -⟩ := hJ.2.2.2 s (lt_of_le_of_lt (le_max_right _ _) hs)
      obtain ⟨-, -, -, a4, -, a6⟩ := hev' s (lt_of_le_of_lt (le_max_left _ _) hs) L L' l1 l2
      rw [a4, a6]; ring
  refine ⟨PΓ, QΓ, min ρ' ρ3, hPΓ, hQΓ, lt_min hρ' hρ3, fun x hx hxn => hrel x hx (lt_of_lt_of_le hxn (min_le_left _ _)),
    fun x hx hxn => hdual x hx (lt_of_lt_of_le hxn (min_le_right _ _)), ?_⟩
  have hcore' := hcore (q v) Pg Qg PΓ QΓ A (RamifiedPartIntegral (S.erase v) κ₁ κ') (fun s => B (1 - s)) (fun s => RamifiedPartIntegral (S.erase v) (κ₁ ∘ th) (κ' ∘ th) (1 - s)) Z hq hPg hQg hPΓ hQΓ hZinf
    (fun ζ hζ => (hZ ζ hζ).1) (by
      intro ζ hζ
      obtain ⟨T, e, E₁, E₂, E₃, op, j, j', σ, Zf, cc, bb, σ', hE, hJ, hn, n1, n2, n3⟩ := key ζ hζ
      obtain ⟨σ'', hGl⟩ := hgl k v _ _ e ζ _ _ _ _ E₁ E₂ E₃ op j j' σ Pg Qg A B Zf cc bb σ' PΓ QΓ ρ' (ev hE) hJ hn n1 n2 hρ' hrel
      exact ⟨σ'', _, hGl⟩)
  intro z hz
  have h1 := hcore' z⁻¹ (inv_ne_zero hz)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hPΓ hPg), Polynomial.rootMultiplicity_mul (mul_ne_zero hQΓ hQg)] at h1
  have h2 := hdiv z hz
  rw [h2]
  have h3 : ((PΓ.rootMultiplicity z⁻¹ : ℤ) + Pg.rootMultiplicity z⁻¹) = (QΓ.rootMultiplicity z⁻¹ : ℤ) + Qg.rootMultiplicity z⁻¹ := by exact_mod_cast h1
  linarith

end GeneralLinearForms.Proofs₂.LocalIntertwiningPairs
