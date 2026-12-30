import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Evaluation.CutoffAtPlace
import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.LocalPairSeries
import Gln.AutomorphicForms.GeneralLinear.FiniteTemperedness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalIntertwining GeneralLinearForms.Proofs₂.GammaLocalIntegralEvaluation

open GeneralLinearForms.Proofs₂.GammaMultiplicativityPair (q_gt small_level_mono_of_norm_le act_single pack)

theorem two (hactl : TranslatesPreserveLocalWhittaker) {k : Type} [Field k] [NumberField k] (v : Pl k) (m : ℕ) (c : k) (t₀ : v.adicCompletion k) (w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (w' : GL (Fin m) (v.adicCompletion k) → ℂ)
    (μ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ) (μ' : GL (Fin m) (v.adicCompletion k) →₀ ℂ) (ht : t₀ ≠ 0)
    (h1 : IsLocalWhittakerType v c w) (h2 : IsCongruenceRightInvariant v t₀ w) (h3 : Mgl v w) (h1' : IsLocalWhittakerType v (-c) w') (h2' : IsCongruenceRightInvariant v t₀ w') (h3' : Mgl v w') :
    ∃ t, t ≠ 0 ∧ IsLocalWhittakerType v c (act μ w) ∧ IsCongruenceRightInvariant v t (act μ w) ∧ Mgl v (act μ w) ∧ IsLocalWhittakerType v (-c) (act μ' w') ∧ IsCongruenceRightInvariant v t (act μ' w') ∧ Mgl v (act μ' w') := by
  obtain ⟨p1, p2, t1, ht1, -, p3⟩ := pack hactl v (m + 1) c t₀ w μ ht h1 h2 h3
  obtain ⟨r1, r2, t2, ht2, -, r3⟩ := pack hactl v m (-c) t₀ w' μ' ht h1' h2' h3'
  rcases le_total ‖t1‖ ‖t2‖ with h | h
  · exact ⟨t1, ht1, p1, p3, p2, r1, small_level_mono_of_norm_le r3 h, r2⟩
  · exact ⟨t2, ht2, p1, small_level_mono_of_norm_le p3 h, p2, r1, r3, r2⟩

theorem ev4 (hq1 : NumberFieldPlaces.St_q1) (hb : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) (hd : AdelicAnalysis.St_dif) (hs5 : ExistsHeckeSumOfTranslates) (hfpT : WhittakerFactorisationExtends) (hzrT : UnramifiedPlacesFactoredIntegral) (heval : St_eval) (hcutv : ExistsCutoffVector) (hTl : RamifiedTwistLocalIntegralEntire) (hLz : LocalSeriesHolomorphicExtension)
    (hmgl : LocalWhittakerFactorModerateGrowth) (hthl : InvolutionPreservesLocalWhittaker) (hactl : TranslatesPreserveLocalWhittaker)
    (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (m : ℕ) (c : k) (S : Finset (Pl k)) (a b : Sys k) r ϖ (Φ₁ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) w w' κ κ' (t₀ : v.adicCompletion k) μv V N T χ e ζ
    (hPD : IsPreparedPair v c S a b r ϖ Φ₁ Ξ w w' κ κ' t₀) (hCut : LocalIntegralIsConstantMultiple v (ϖ v) c t₀ μv V) (hmN : m ≤ N) (hTw : IsTwistingIdeleClassCharacter v S T N χ e ζ) (hζ : ‖ζ‖ = 1)
    (μ₀ : GL (Fin (m + 1)) (v.adicCompletion k) →₀ ℂ) (μ₀' : GL (Fin m) (v.adicCompletion k) →₀ ℂ) : ∃ E₁ E₂ E₃ op j j' σ E,
    EntireGlobalIntegrals v (S ∪ T) (tn a b) e ζ (LocalPairPowerSeries v (ϖ v) (act μv w ∘ th) (w' ∘ th) fun _ => 1) (LocalPairPowerSeries v (ϖ v) (w3 μv w) (fun h => w' (h * (th 1)⁻¹)) fun _ => 1) (RamifiedPartIntegral (S.erase v) κ κ') (RamifiedPartIntegral (S.erase v) (κ ∘ th) (κ' ∘ th)) E₁ E₂ E₃ op j j' σ ∧
    Differentiable ℂ E ∧ ∀ s : ℂ, σ < s.re → ∀ L L', LR (S ∪ T) (tn a b) e s L → LR (S ∪ T) (iv (tn a b)) (fun u => (e u)⁻¹) s L' →
      LocalPairPowerSeries v (ϖ v) (w3 μv w) (fun h => w' (h * (th 1)⁻¹)) (fun _ => 1) (ζ * (q v : ℂ) ^ (-(s - 1 / 2))) * E s =
        LocalPairPowerSeries v (ϖ v) (act μ₀ w) (act μ₀' w') (fun _ => 1) (ζ * (q v : ℂ) ^ (-(s - 1 / 2))) * E₃ s ∧
      V * w 1 * w' 1 * E (1 - s) = LocalPairPowerSeries v (ϖ v) (act μ₀ w ∘ th) (act μ₀' w' ∘ th) (fun _ => 1) (ζ⁻¹ * (q v : ℂ) ^ (-(s - 1 / 2))) * E₃ (1 - s) := by
  have hc0 : c ≠ 0 := hPD.hc.1
  have hm := hPD.hm
  have hTS : ∀ u ∈ T, u ∉ S := fun u hu => Finset.disjoint_right.1 hTw.dj hu
  have hvT : v ∉ T := fun h => hTS v h hPD.hv
  haveI := (hq1 k).2.1
  obtain ⟨u₁, hu₁⟩ := Infinite.exists_notMem_finset (S ∪ T)
  have hu₁S : u₁ ∉ S := fun h => hu₁ (Finset.mem_union_left _ h)
  obtain ⟨μ₁, hZ, hop⟩ := hs5 k m c u₁ (a u₁) hc0 (hPD.isPreparedVector.sat u₁ hu₁S).1.1 (hPD.isPreparedVector.sat u₁ hu₁S).2
  have he1 : e u₁ ≠ 0 := by
    intro h0
    have h1 := hTw.un u₁ hu₁ (ϖ u₁) 1 (hPD.hϖ u₁)
    have h2 := hTw.ch.abs (GeneralLinearGroup.det (finitePlaceEmbedding u₁ (blockScalarDiagonal 1 (ϖ u₁)) : G k 1))
    rw [h1, h0] at h2
    simp at h2
  obtain ⟨op, dop, op0, hrel⟩ := hop Ξ (b u₁) χ (e u₁) (hPD.satX u₁ hu₁S).1 (hPD.satX u₁ hu₁S).2 (hTw.un u₁ hu₁) he1
  obtain ⟨W, κP, hWv, hWT, hFP, hκP⟩ := hfpT k (m + 1) c v S T Φ₁ w κ hPD.hv hTw.dj hPD.hc hPD.isPreparedVector.mg.1 hPD.isPreparedVector.inv
    (fun u hu => ⟨a u, hPD.isPreparedVector.sat u (hTS u hu)⟩) hPD.fk
  obtain ⟨W', κP', hWv', hWT', hFP', hκP'⟩ := hfpT k m (-c) v S T Ξ w' κ' hPD.hv hTw.dj (unit_condition_neg hPD.hc) hPD.mgX.1 hPD.invX
    (fun u hu => ⟨b u, hPD.satX u (hTS u hu)⟩) hPD.fk'
  have hzr := hzrT k m c v S T Φ₁ Ξ w w' κ κ' κP κP' hPD.hv hTw.dj hPD.isPreparedVector.mg.1 hPD.isPreparedVector.inv hPD.mgX.1 hPD.invX
    (fun u hu => ⟨⟨a u, (hPD.isPreparedVector.sat u (hTS u hu)).1⟩, ⟨b u, (hPD.satX u (hTS u hu)).1⟩⟩) hPD.fk hPD.fk' hPD.w1.1 hPD.w1.2 hκP hκP'
  subst hWv
  subst hWv'
  obtain ⟨hWw, hSw, hWw', hSw'⟩ := hPD.wh
  have hκ1 : κ ≠ 0 := by
    intro h; apply hPD.zr.2; simp [RamifiedPartIntegral, h]
  have hκ' : κ' ≠ 0 := by
    intro h; apply hPD.zr.2; simp [RamifiedPartIntegral, h]
  have hMw : Mgl v (W v) := hmgl k v (m + 1) r c Φ₁ (W v) κ hPD.isPreparedVector.mg hPD.fk hκ1
  have hMw' : Mgl v (W' v) := hmgl k v m r (-c) Ξ (W' v) κ' hPD.mgX hPD.fk' hκ'
  obtain ⟨σ₀, hV⟩ := atV hb hcmp hthl hactl hLz v c (ϖ v) t₀ μv V χ ζ (W v) (W' v) hc0 hm (hPD.hϖ v) hPD.t0.1 hCut hTw.atv hζ hWw hSw hMw hWw' hSw' hMw'
  have hloc : ∀ l : Pl k, ∃ (μ : GL (Fin (m + 1)) (l.adicCompletion k) →₀ ℂ) (Vl : ℂ) (j j' : ℂ → ℂ), l ∈ T → Vl ≠ 0 ∧ Differentiable ℂ j ∧ Differentiable ℂ j' ∧ ∀ s,
      LocalTorusSeries l (ϖ l) (lf l (act μ (W l)) (act (Finsupp.single 1 1) (W' l)) (cu χ l) s) = Vl ∧
      LocalTorusSeries l (ϖ l) (lf l (act μ (W l) ∘ th) (act (Finsupp.single 1 1) (W' l) ∘ th) (cu (ci χ) l) s) = j s ∧
      LocalTorusSeries l (ϖ l) (lf l (act (μ.mapDomain transposeInverse₃) (W l)) (act (Finsupp.single 1 1) (W' l)) (cu χ l) s) = j' s ∧
      LocalTorusSeries l (ϖ l) (lf l (act (μ.mapDomain transposeInverse₃) (W l) ∘ th) (act (Finsupp.single 1 1) (W' l) ∘ th) (cu (ci χ) l) s) = Vl := by
    intro l
    by_cases hl : l ∈ T
    · obtain ⟨μ, Vl, t, hcut, hsm⟩ := exists_cutoff_localCharacter_eq_one (m := m) hb hd hcutv l c (ϖ l) χ hPD.hc (hTS l hl) hm (hPD.hϖ l) (hTw.sm l hl)
      obtain ⟨j, j', dj, dj', h⟩ := atT hcmp hthl hTl l c (ϖ l) t μ Vl χ (W l) (W' l) hc0 hm (hPD.hϖ l) hcut hTw.ch (ram_ci (hTw.ram l hl) hmN) hsm
        (hWT l hl).1 (hWT l hl).2.1 (hWT l hl).2.2 (hWT' l hl).1 (hWT' l hl).2.1 (hWT' l hl).2.2
      exact ⟨μ, Vl, j, j', fun _ => ⟨hcut.1, dj, dj', h⟩⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hl⟩
  choose μT VT jT jT' hT using hloc
  have hlv : ∀ u ∈ insert v T, IsLocalWhittakerType u c (W u) ∧ IsLocalWhittakerType u (-c) (W' u) ∧ ∃ t : u.adicCompletion k, t ≠ 0 ∧ IsCongruenceRightInvariant u t (W u) ∧ IsCongruenceRightInvariant u t (W' u) := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact ⟨hWw, hWw', t₀, hPD.t0.1, hSw, hSw'⟩
    · exact ⟨(hWT u hu).1, (hWT' u hu).1, 1, one_ne_zero, sml_of_sph (hWT u hu).2.1 1, sml_of_sph (hWT' u hu).2.1 1⟩
  let δ : ∀ u : Pl k, GL (Fin m) (u.adicCompletion k) →₀ ℂ := fun _ => Finsupp.single 1 1
  have ev := fun ν ν' => heval k v m c S a b r ϖ Φ₁ Ξ (W v) (W' v) κ κ' t₀ N T χ e ζ u₁ μ₁ op W W' κP κP' ν ν' hPD hTw hu₁ hZ hrel hFP hFP' hlv
  obtain ⟨E₁, σ₁, dE₁, hE₁⟩ := ev (Function.update μT v μv) (Function.update δ v (Finsupp.single 1 1))
  obtain ⟨E₂, σ₂, dE₂, hE₂⟩ := ev (Function.update (fun u => (μT u).mapDomain transposeInverse₃) v μv) (Function.update δ v (Finsupp.single 1 1))
  obtain ⟨E₃, σ₃, dE₃, hE₃⟩ := ev (Function.update μT v ((μv.mapDomain transposeInverse₃).mapDomain (· * (th 1)⁻¹))) (Function.update δ v (Finsupp.single (th 1)⁻¹ 1))
  obtain ⟨E, σ₄, dE, hE⟩ := ev (Function.update μT v μ₀) (Function.update δ v μ₀')
  obtain ⟨t1, ht1, p1, p2, p3, p4, p5, p6⟩ := two hactl v m c t₀ (W v) (W' v) μ₀ μ₀' hPD.t0.1 hWw hSw hMw hWw' hSw' hMw'
  have T1 := hthl k v (m + 1) c t1 (act μ₀ (W v))
  have T1' := hthl k v m (-c) t1 (act μ₀' (W' v))
  obtain ⟨-, ρ₁, -, hρ₁, -, -, hL1⟩ := hLz k v m c (ϖ v) t1 _ _ hc0 hm (hPD.hϖ v) ht1 p1 p2 p3 p4 p5 p6
  obtain ⟨-, ρ₂, -, hρ₂, -, -, hL2⟩ := hLz k v m c (ϖ v) t1 _ _ hc0 hm (hPD.hϖ v) ht1 (T1.1 p1) (T1.2.1 p2) (T1.2.2.1 p3) (T1'.1 p4) (T1'.2.1 p5) (T1'.2.2.1 p6)
  obtain ⟨σ₅, hσ₅⟩ := far (q_gt v) (lt_min hρ₁ hρ₂)
  have hVT : ∏ u ∈ T, VT u ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => (hT u hu).1
  have hV0 : V * W v 1 * W' v 1 ≠ 0 := mul_ne_zero (mul_ne_zero hCut.1 hPD.w1.1) hPD.w1.2
  have FR := fun s => prod_insert_update v T hvT (fun u α β => LocalTorusSeries u (ϖ u) (lf u (act α (W u)) (act β (W' u)) (cu χ u) s))
  have FL := fun s => prod_insert_update v T hvT (fun u α β => LocalTorusSeries u (ϖ u) (lf u (act α (W u) ∘ th) (act β (W' u) ∘ th) (cu (ci χ) u) s))
  refine ⟨E₁, E₂, E₃, op, fun s => ∏ u ∈ T, jT u s, fun s => ∏ u ∈ T, jT' u s, max (max σ₄ σ₅) (max σ₀ (max σ₁ (max σ₂ σ₃))), E, ⟨dE₁, dE₂, dE₃, dop,
    Differentiable.fun_finset_prod fun u hu => (hT u hu).2.1, Differentiable.fun_finset_prod fun u hu => (hT u hu).2.2.1, op0,
    V * W v 1 * W' v 1 * ∏ u ∈ T, VT u, V * W v 1 * W' v 1, ∏ u ∈ T, VT u, 1, ∏ u ∈ T, VT u, V * W v 1 * W' v 1,
    mul_ne_zero hV0 hVT, hV0, hVT, one_ne_zero, hVT, hV0, fun s hs L L' hL hL' => ?_⟩, dE, fun s hs L L' hL hL' => ?_⟩
  swap
  · simp only [max_lt_iff] at hs
    obtain ⟨⟨hs4, hs5⟩, hs0, hs1, hs2, hs3⟩ := hs
    obtain ⟨v1, v2, v3, v4⟩ := hV s hs0
    obtain ⟨A3, B3⟩ := hE₃ s hs3 L L' hL hL'
    obtain ⟨A4, B4⟩ := hE s hs4 L L' hL hL'
    have P3 := FR s μT ((μv.mapDomain transposeInverse₃).mapDomain (· * (th 1)⁻¹)) δ (Finsupp.single (th 1)⁻¹ 1) _ VT v3 fun u hu => ((hT u hu).2.2.2 s).1
    have Q3 := FL s μT ((μv.mapDomain transposeInverse₃).mapDomain (· * (th 1)⁻¹)) δ (Finsupp.single (th 1)⁻¹ 1) _ (fun u => jT u s) v4 fun u hu => ((hT u hu).2.2.2 s).2.1
    have P4 := FR s μT μ₀ δ μ₀' _ VT (hL1 χ ζ s hTw.atv (lt_of_lt_of_le (hσ₅ s hs5 _ hζ) (min_le_left _ _))) fun u hu => ((hT u hu).2.2.2 s).1
    have Q4 := FL s μT μ₀ δ μ₀' _ (fun u => jT u s) (hL2 (ci χ) ζ⁻¹ s (chAt_ci_inv hTw.atv) (lt_of_lt_of_le (hσ₅ s hs5 _ (by rw [norm_inv, hζ, inv_one])) (min_le_right _ _))) fun u hu => ((hT u hu).2.2.2 s).2.1
    beta_reduce at P3 Q3 P4 Q4
    rw [P3] at A3
    rw [Q3] at B3
    rw [P4] at A4
    rw [Q4] at B4
    constructor
    · rw [A3, A4]; ring
    · rw [B3, B4]; ring
  simp only [max_lt_iff] at hs
  obtain ⟨-, hs0, hs1, hs2, hs3⟩ := hs
  obtain ⟨v1, v2, v3, v4⟩ := hV s hs0
  obtain ⟨A1, B1⟩ := hE₁ s hs1 L L' hL hL'
  obtain ⟨A2, B2⟩ := hE₂ s hs2 L L' hL hL'
  obtain ⟨A3, B3⟩ := hE₃ s hs3 L L' hL hL'
  have P1 := FR s μT μv δ (Finsupp.single 1 1) _ VT v1 fun u hu => ((hT u hu).2.2.2 s).1
  have Q1 := FL s μT μv δ (Finsupp.single 1 1) _ (fun u => jT u s) v2 fun u hu => ((hT u hu).2.2.2 s).2.1
  have P2 := FR s (fun u => (μT u).mapDomain transposeInverse₃) μv δ (Finsupp.single 1 1) _ (fun u => jT' u s) v1 fun u hu => ((hT u hu).2.2.2 s).2.2.1
  have Q2 := FL s (fun u => (μT u).mapDomain transposeInverse₃) μv δ (Finsupp.single 1 1) _ VT v2 fun u hu => ((hT u hu).2.2.2 s).2.2.2
  have P3 := FR s μT ((μv.mapDomain transposeInverse₃).mapDomain (· * (th 1)⁻¹)) δ (Finsupp.single (th 1)⁻¹ 1) _ VT v3 fun u hu => ((hT u hu).2.2.2 s).1
  have Q3 := FL s μT ((μv.mapDomain transposeInverse₃).mapDomain (· * (th 1)⁻¹)) δ (Finsupp.single (th 1)⁻¹ 1) _ (fun u => jT u s) v4 fun u hu => ((hT u hu).2.2.2 s).2.1
  beta_reduce at P1 Q1 P2 Q2 P3 Q3
  rw [P1, (hzr s).1] at A1
  rw [Q1, (hzr s).2] at B1
  rw [P2, (hzr s).1] at A2
  rw [Q2, (hzr s).2] at B2
  rw [P3, (hzr s).1] at A3
  rw [Q3, (hzr s).2] at B3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [A1]; ring
  · rw [A2]; ring
  · rw [A3]; ring
  · rw [B1]; ring
  · rw [B2]; ring
  · rw [B3]; ring

end GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation
