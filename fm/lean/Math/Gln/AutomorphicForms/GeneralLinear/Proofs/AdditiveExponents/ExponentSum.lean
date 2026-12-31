import Gln.AutomorphicForms.GeneralLinear.Proofs.AdditiveExponents.PaddedSatakeParameters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TotalAdditiveExponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation GeneralLinearForms.AdditiveExponents
open GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum (multiset_map_finset_sum₂₇ comb ShiftedParameterMultiset map_snd_shiftedParams)
open GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter (norm_dirichletPlaceValue_le_one norm_inv_dirichletPlaceValue_le_one EL_multiset_add ER_multiset_add EL_nsmul_eq_pow ER_nsmul_eq_pow EL_sum_eq_prod₂ ER_sum_eq_prod₃)

theorem conv (m : Multiset ℂ) (t : ℂ) : (m.map (·⁻¹)).map (· * t⁻¹) = m.map fun z => (z * t)⁻¹ := by
  simp [Multiset.map_map, mul_comm]

theorem half (hq1 : NumberFieldPlaces.St_q1) (hok : RankinSelbergIntegrals.St_ok0) (heul : EulerProductPoles.St_eul) (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (hsd : ProductsFromTransfers.LebesgueMeasureSelfDual) (hdch : DeepCharacters.HighlyRamifiedCharacterFamily) (hGA : ArchimedeanParameters.GodementJacquetRamifiedTwist)
    (hset : LevelFunctionalEquation.St_set) (hdv : GammaFactorIdentityDeterminesExponents) (hil : ExponentsOfRelatedForms) (hpr : FormPairStatement)
    (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (c d : Form k) (W : RealIsobaricSum k) (Lc Ld : (k →+* ℂ) → List CharacterEntry)
    (L : Fin W.r → (k →+* ℂ) → List CharacterEntry) (hgA : ∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) (hW : IsWeakProduct c d W) (hLc : IsArchimedeanParameterList volume A c Lc)
    (hLd : IsArchimedeanParameterList volume A d Ld) (hL : ∀ i, IsArchimedeanParameterList volume A (W.f i) (L i)) (hle : c.n ≤ d.n) :
    ∑ τ, ∑ i, (ex (L i τ)).map (· + (W.x i : ℂ)) = ∑ τ, (ex (Lc τ)).bind fun z => (ex (Ld τ)).map (z + ·) := by
  have hq := fun v => (hq1 k).1 v
  have hfin : {u : Pl k | ¬ ∃ a b, Sat u c.φ a ∧ Sat u d.φ b ∧ W.HasIsobaricSatakeParameters u (ten a b)}.Finite := hW
  obtain ⟨K, hK, hS⟩ := hset k d.n
  have hN : (∏ v ∈ hfin.toFinset, Ideal.absNorm v.asIdeal) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  obtain ⟨S, M, hEx, hDq, hUn, hPt, hpv, -⟩ := hS _ hN
  have hgood : ∀ v, v ∉ S → ∃ a b, Sat v c.φ a ∧ Sat v d.φ b ∧ W.HasIsobaricSatakeParameters v (ten a b) := by
    intro v hv
    by_contra hc
    apply hv
    rw [hEx.2 v]
    have hm : v ∈ hfin.toFinset := hfin.mem_toFinset.2 hc
    have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k) ∈ v.asIdeal := Ideal.absNorm_mem _
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun v : Pl k => Ideal.absNorm v.asIdeal) hm
    rw [ht, show 2 * K * (Ideal.absNorm v.asIdeal * t) = Ideal.absNorm v.asIdeal * (2 * K * t) by ring, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h1
  generalize (∏ v ∈ hfin.toFinset, Ideal.absNorm v.asIdeal) = N at hEx hpv
  choose! a b hPc hPd h3 using hgood
  have h3' : ∀ v, v ∉ S → ∃ bi : Fin W.r → Multiset ℂ, (∀ i, Sat v (W.f i).φ (bi i)) ∧ ten (a v) (b v) = ∑ i, (bi i).map fun z : ℂ => z * (q v ^ (-W.x i) : ℝ) := h3
  choose! ai h4 hab using h3'
  have hPi : ∀ i, Par (W.f i) S (fun v => ai v i) := fun i v hv => h4 v hv i
  obtain ⟨L0, L0', β, j0, hL0, hL0', hβ, hRS⟩ := hpr k A S M hgA hDq hUn c d a b (2 * K * N) hle hPc hPd hEx hpv hPt
  choose j1 G1 using fun i => hGA k ℝ (k →+* ℂ) A volume hsd (2 * K * N) S (W.f i) (fun v => ai v i) (L i) hEx (hPi i) (hL i)
  obtain ⟨j3, G3⟩ := hGA k ℝ (k →+* ℂ) A volume hsd (2 * K * N) S d b Ld hEx hPd hLd
  obtain ⟨J, ⟨χ, hχJ⟩, hJ, -⟩ := hdch (2 * K * N) (max 2 (max j0 (max j3 (Finset.univ.sup j1)))) hEx.1 (le_max_left _ _)
  have hχ := hJ χ hχJ
  obtain ⟨Hd, Hd', cd, bd, dd, dd', hcd, Ed, Ed', fd⟩ := G3 _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) χ hχ
  choose H1 H1' c1 b1 d1 d1' hc1 E1 E1' f1 using fun i => G1 i _
    (le_trans (Finset.le_sup (f := j1) (Finset.mem_univ i)) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) χ hχ
  obtain ⟨C1, B1, hC1, F1⟩ := comb W.x L H1 H1' c1 b1 hc1 f1
  obtain ⟨Λ, z, dΛ, hz, hY⟩ := hRS _ (le_trans (le_max_left _ _) (le_max_right _ _)) χ hχ
  generalize hp0 : d.n + 1 - c.n = p at hβ hY
  have api := hok.api k
  obtain ⟨na, -, hna⟩ := api.card S a ⟨c, hPc⟩
  obtain ⟨nb, -, hnb⟩ := api.card S b ⟨d, hPd⟩
  have sm : Small S ((na + p) * nb) (gam a b p (DeepCharacters.dc χ)) := small hq S a b p na nb _ (norm_dirichletPlaceValue_le_one χ)
    (fun v hv => ⟨(hna v hv).le, (api.uni S a ⟨c, hPc⟩ v hv).2⟩) (fun v hv => ⟨(hnb v hv).le, (api.uni S b ⟨d, hPd⟩ v hv).2⟩)
  have inv : ∀ (f : Form k) (a : Sys k) (n : ℕ), Par f S a → (∀ v ∉ S, (a v).card = n) → ∀ v ∉ S, ((a v).map (·⁻¹)).card ≤ n ∧ ∀ z ∈ (a v).map (·⁻¹), ‖z‖ ^ 2 < q v := by
    intro f a n hP hn v hv
    refine ⟨by rw [Multiset.card_map]; exact (hn v hv).le, fun z hz => ?_⟩
    rw [(api.uni S a ⟨f, hP⟩ v hv).1] at hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    rw [RCLike.norm_conj]
    exact (api.uni S a ⟨f, hP⟩ v hv).2 w hw
  have sm' : Small S ((na + p) * nb) (gam (fun v => (a v).map (·⁻¹)) (fun v => (b v).map (·⁻¹)) p fun v => (DeepCharacters.dc χ v)⁻¹) :=
    small hq S _ _ p na nb _ (norm_inv_dirichletPlaceValue_le_one χ) (inv c a na hPc hna) (inv d b nb hPd hnb)
  obtain ⟨Y, hYe⟩ := ex_euler hq sm
  obtain ⟨Y', hYe'⟩ := ex_euler hq sm'
  have hYe'' : IsEuler S (fun u => eulerFactorPolynomial ((gam a b p (DeepCharacters.dc χ) u).map (·⁻¹))) Y' := by simpa only [gam_inv] using hYe'
  obtain ⟨σ, hσ⟩ := hY Y Y' hYe hYe''
  obtain ⟨Ce, hCe⟩ := heul k ((na + p) * nb)
  have hR := core hdv heb (ShiftedParameterMultiset W.x L + p • ∑ τ, (Ld τ : Multiset CharacterEntry)) (∑ τ, ArchimedeanWhittaker.entrySums (β τ) (L0' τ)) Λ z
    (fun s => (∏ i, H1 i (s + W.x i)) * Hd s ^ p) (fun s => (∏ i, H1' i (s + ((-W.x i : ℝ) : ℂ))) * Hd' s ^ p) (C1 * cd ^ p) (B1 + p * bd)
    (max σ (2 + ∑ i, |W.x i|)) dΛ
    ((Differentiable.fun_finsetProd fun i _ => (d1 i).comp (by fun_prop)).mul (dd.pow p)) hz (mul_ne_zero hC1 (pow_ne_zero _ hcd))
    (fun s => by
      simp only [ER_multiset_add, EL_multiset_add, ER_nsmul_eq_pow, EL_nsmul_eq_pow, ER_sum_eq_prod₃, EL_sum_eq_prod₂]
      rw [add_mul, exp_add, mul_assoc (p : ℂ), exp_nat_mul]
      have f1 := F1 s
      have f2 := fd s
      calc _ = ((∏ i, H1 i (s + W.x i)) * GaussianGammaProductRight ℝ (ShiftedParameterMultiset W.x L) s) * (Hd s * ∏ τ, GaussianGammaProductRight ℝ (Ld τ) s) ^ p := by ring
        _ = _ := by rw [f1, f2]; ring)
    (fun s hs => by
      have hs1 : σ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
      have hs0 : 2 + ∑ i, |W.x i| < s.re := lt_of_le_of_lt (le_max_right _ _) hs
      have hx : ∀ i, |W.x i| ≤ ∑ i, |W.x i| := fun i => Finset.single_le_sum (f := fun i => |W.x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hs2 : 2 < s.re := by linarith [hx, Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => abs_nonneg (W.x i)]
      have p1 := hp S (fun i v => ai v i) W.x a b p (DeepCharacters.dc χ) hab H1 Hd E1 Ed s
        (fun i => by simp only [add_re, ofReal_re]; linarith [hx i, neg_abs_le (W.x i)]) hs2
      have p2 := hp S (fun i v => (ai v i).map (·⁻¹)) (fun i => -W.x i) (fun v => (a v).map (·⁻¹)) (fun v => (b v).map (·⁻¹)) p (fun v => (DeepCharacters.dc χ v)⁻¹)
        (fun v hv => tensor_map_inv_eq_sum hq v (fun i v => ai v i) W.x _ _ (hab v hv)) H1' Hd' (fun i => by simpa only [conv] using E1' i) (by simpa only [conv] using Ed') s
        (fun i => by simp only [add_re, ofReal_re]; linarith [hx i, le_abs_self (W.x i)]) hs2
      have y1 := (hYe s hs2).unique p1
      have y2 := (hYe' s hs2).unique p2
      refine ⟨(hσ s hs1).1.trans y1, ?_, ?_⟩
      · rw [← y2]; exact (hσ s hs1).2
      · rw [← y2]; exact ((hCe S _ Y' sm' hYe').1 s hs2).1)
  have eC : ∀ τ, ex (L0 τ) = ex (Lc τ) := fun τ => (hil k A c c Lc L0 τ hLc hL0).1 (hW.mono fun u ⟨x, _, h, _, _⟩ => ⟨x, h, h⟩)
  have eD : ∀ τ, ex (L0' τ) = ex (Ld τ) := fun τ => (hil k A d d Ld L0' τ hLd hL0').1 (hW.mono fun u ⟨_, x, _, h, _⟩ => ⟨x, h, h⟩)
  have hT : (∑ τ, ArchimedeanWhittaker.entrySums (β τ) (L0' τ)).map Prod.snd = (∑ τ, (ex (Lc τ)).bind fun z => (ex (Ld τ)).map (z + ·)) + p • ∑ τ, ex (Ld τ) := by
    rw [multiset_map_finset_sum₂₇, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_snd_tenE_eq_bind, ← bind_rep, ← eC, ← eD, ← hβ]; rfl
  have hRm : (ShiftedParameterMultiset W.x L + p • ∑ τ, (Ld τ : Multiset CharacterEntry)).map Prod.snd = (∑ τ, ∑ i, (ex (L i τ)).map (· + (W.x i : ℂ))) + p • ∑ τ, ex (Ld τ) := by
    rw [Multiset.map_add, map_snd_shiftedParams, Multiset.map_nsmul, multiset_map_finset_sum₂₇]
    simp only [ex, Multiset.map_map, Function.comp_def]
  exact add_right_cancel (hRm.symm.trans (hR.trans hT))

end GeneralLinearForms.Proofs₂.TotalAdditiveExponents
