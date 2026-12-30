import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SeriesRationality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaMultiplicativityPair

theorem q_gt {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

theorem small_level_mono_of_norm_le {k : Type} [Field k] [NumberField k] {u : Pl k} {n : ℕ} {t t' : u.adicCompletion k} {w : GL (Fin n) (u.adicCompletion k) → ℂ}
    (h : IsCongruenceRightInvariant u t w) (hle : ‖t'‖ ≤ ‖t‖) : IsCongruenceRightInvariant u t' w :=
  fun κ hκ hk g => h κ hκ (fun a b => le_trans (hk a b) hle) g

theorem act_single {H : Type} [Group H] (y : H) (w : H → ℂ) : (fun g => w (g * y)) = act (Finsupp.single y 1) w := by
  funext g
  simp [act]

theorem pack (hactl : TranslatesPreserveLocalWhittaker) {k : Type} [Field k] [NumberField k] (u : Pl k) (n : ℕ) (c : k) (t : u.adicCompletion k) (w : GL (Fin n) (u.adicCompletion k) → ℂ)
    (μ : GL (Fin n) (u.adicCompletion k) →₀ ℂ) (ht : t ≠ 0) (h1 : IsLocalWhittakerType u c w) (h2 : IsCongruenceRightInvariant u t w) (h3 : Mgl u w) :
    IsLocalWhittakerType u c (act μ w) ∧ Mgl u (act μ w) ∧ ∃ t', t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ IsCongruenceRightInvariant u t' (act μ w) := by
  obtain ⟨a1, a2, a3⟩ := hactl k u n c t w μ ht
  exact ⟨a1 h1, a2 h3, a3 h2⟩

theorem main : ExistsInfinitelyManyUnitaryTwists → ExistsPreparedData → GodementJacquetEquationIsobaricSum → St_ev → St_e1 → LocalSeriesHolomorphicExtension → LocalWhittakerFactorModerateGrowth → InvolutionPreservesLocalWhittaker → TranslatesPreserveLocalWhittaker → SeriesRationalityNearZero → St_gl → St_core → St_pair := by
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
      EntireGlobalIntegrals v (S ∪ T) (tn a b) e ζ (LocalPairPowerSeries v (ϖ v) (act μv w ∘ th) (w' ∘ th) fun _ => 1) (LocalPairPowerSeries v (ϖ v) (w3 μv w) (fun h => w' (h * (th 1)⁻¹)) fun _ => 1)
        (RamifiedPartIntegral (S.erase v) κ₁ κ') (RamifiedPartIntegral (S.erase v) (κ₁ ∘ th) (κ' ∘ th)) E₁ E₂ E₃ op j j' σ ∧
      GJi v (S ∪ T) (tn a b) e ζ Pg Qg A B Zf cc bb σ' ∧ ‖ζ‖ = 1 ∧ E₁ ≠ 0 ∧ E₂ ≠ 0 ∧ E₃ ≠ 0 := by
    intro ζ hζ
    obtain ⟨hn, χ, T, e, hTw⟩ := hZ ζ hζ
    obtain ⟨E₁, E₂, E₃, op, j, j', σ, hE⟩ := hev k v m c S a b r ϖ Φ₁ Ξ w w' κ₁ κ' t₀ μv V _ T χ e ζ hPD hCut (Nat.le_add_right _ _) hTw hn
    obtain ⟨Zf, cc, bb, σ', hJ⟩ := hG T _ χ e ζ hTw (fun i => le_trans (Finset.single_le_sum (f := fun i => (Y.f i).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_left _ _))
    have hζ0 : ζ ≠ 0 := by
      intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
    obtain ⟨n1, n2, n3⟩ := he1 k v _ _ e ζ _ _ _ _ E₁ E₂ E₃ op j j' σ Pg Qg A B Zf cc bb σ' hE hJ hQg hζ0 hPD.zr.1 hPD.zr.2
    exact ⟨T, e, E₁, E₂, E₃, op, j, j', σ, Zf, cc, bb, σ', hE, hJ, hn, n1, n2, n3⟩
  obtain ⟨ζ₀, hζ₀⟩ := hZinf.nonempty
  obtain ⟨T, e, E₁, E₂, E₃, op, j, j', σ, Zf, cc, bb, σ', hE, hJ, hn, n1, n2, n3⟩ := key ζ₀ hζ₀
  obtain ⟨PΓ, QΓ, ρ', hPΓ, hQΓ, hρ', hrel⟩ := hrt2 k v _ _ e ζ₀ _ _ _ _ E₁ E₂ E₃ op j j' σ Pg Qg A B Zf cc bb σ' K K' (min ρ₁ ρ₂) f f' hE hJ hn n1 n3 (lt_min hρ₁ hρ₂)
    (hf.mono (Metric.ball_subset_ball (min_le_left _ _))) (hf'.mono (Metric.ball_subset_ball (min_le_right _ _)))
    (fun x hx hxn => ⟨hfx x hx (lt_of_lt_of_le hxn (min_le_left _ _)), hfx' x hx (lt_of_lt_of_le hxn (min_le_right _ _))⟩)
  refine ⟨PΓ, QΓ, ρ', hPΓ, hQΓ, hρ', hrel, ?_⟩
  have hcore' := hcore (q v) Pg Qg PΓ QΓ A (RamifiedPartIntegral (S.erase v) κ₁ κ') (fun s => B (1 - s)) (fun s => RamifiedPartIntegral (S.erase v) (κ₁ ∘ th) (κ' ∘ th) (1 - s)) Z hq hPg hQg hPΓ hQΓ hZinf
    (fun ζ hζ => (hZ ζ hζ).1) (by
      intro ζ hζ
      obtain ⟨T, e, E₁, E₂, E₃, op, j, j', σ, Zf, cc, bb, σ', hE, hJ, hn, n1, n2, n3⟩ := key ζ hζ
      obtain ⟨σ'', hGl⟩ := hgl k v _ _ e ζ _ _ _ _ E₁ E₂ E₃ op j j' σ Pg Qg A B Zf cc bb σ' PΓ QΓ ρ' hE hJ hn n1 n2 hρ' hrel
      exact ⟨σ'', _, hGl⟩)
  intro z hz
  have h1 := hcore' z⁻¹ (inv_ne_zero hz)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hPΓ hPg), Polynomial.rootMultiplicity_mul (mul_ne_zero hQΓ hQg)] at h1
  have h2 := hdiv z hz
  rw [h2]
  have h3 : ((PΓ.rootMultiplicity z⁻¹ : ℤ) + Pg.rootMultiplicity z⁻¹) = (QΓ.rootMultiplicity z⁻¹ : ℤ) + Qg.rootMultiplicity z⁻¹ := by exact_mod_cast h1
  linarith

end GeneralLinearForms.Proofs₂.GammaMultiplicativityPair
