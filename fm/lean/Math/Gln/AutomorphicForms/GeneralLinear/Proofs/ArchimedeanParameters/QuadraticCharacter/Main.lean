import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.Sign

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.ParameterGodementJacquet

theorem conv {k : Type} [Field k] [NumberField k] (T : Finset (Pl k)) (E : Pl k → ℂ → ℂ) (z : Pl k → ℂ) (H : ℂ → ℂ) (h : IsEuler T E H)
    (hz : ∀ v ∉ T, ∀ X, E v X = 1 - z v * X) : ∀ s : ℂ, 2 < s.re → HasProd (fun v : {v : Pl k // v ∉ T} => (1 - z v.1 * qs v.1 s)⁻¹) (H s) := by
  intro s hs
  have : (fun v : {v : Pl k // v ∉ T} => (1 - z v.1 * qs v.1 s)⁻¹) = fun v : {v : Pl k // v ∉ T} => (E v.1 (qs v.1 s))⁻¹ :=
    funext fun v => by rw [hz v.1 v.2]
  rw [this]; exact h s hs

theorem conv' {k : Type} [Field k] [NumberField k] (T : Finset (Pl k)) (z z' : Pl k → ℂ) (H : ℂ → ℂ)
    (h : ∀ s : ℂ, 2 < s.re → HasProd (fun v : {v : Pl k // v ∉ T} => (1 - z v.1 * qs v.1 s)⁻¹) (H s)) (hz : ∀ v ∉ T, z' v = z v) :
    IsEuler T (fun v => eulerFactorPolynomial {z' v}) H := by
  intro s hs
  have : (fun v : {v : Pl k // v ∉ T} => (eulerFactorPolynomial {z' v.1} (qs v.1 s))⁻¹) = fun v : {v : Pl k // v ∉ T} => (1 - z v.1 * qs v.1 s)⁻¹ :=
    funext fun v => by rw [euler_factor_singleton, hz v.1 v.2]
  rw [this]; exact h s hs

theorem norm_dirichletPlaceValue_le_one {k : Type} [Field k] [NumberField k] {m : ℕ} (χ : DirichletCharacter ℂ m) (v : Pl k) : ‖DeepCharacters.dc χ v‖ ≤ 1 := by
  unfold DeepCharacters.dc; exact (norm_dirichletCharacter_inv_le_one χ _).1
theorem norm_inv_dirichletPlaceValue_le_one {k : Type} [Field k] [NumberField k] {m : ℕ} (χ : DirichletCharacter ℂ m) (v : Pl k) : ‖(DeepCharacters.dc χ v)⁻¹‖ ≤ 1 := by
  unfold DeepCharacters.dc; exact (norm_dirichletCharacter_inv_le_one χ _).2

theorem mid (hdvR : RealGammaQuotientDeterminesEntries) (he2n : DegreeOneEulerProductNonzero) (hcL : WhittakerExponentBound.St_cL) (hup : NumberFieldPlaces.St_up) (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay)
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] (hfin : Module.finrank F K = 2)
    (T : Finset (Pl F)) (T' : Finset (Pl K)) (κ : Pl F → ℂ) (hOver : Over T T') (hQL : QuadLaw K κ T)
    (hind : ∀ v ∉ T, WhittakerExponentBound.ind K (SatakeSystemBackground.one : Sys K) v = {1, κ v}) (x : (F →+* ℂ) → CharacterEntry) (hx : ∀ τ, ((x τ).1 = 0 ∨ (x τ).1 = 1) ∧ (x τ).2.re = 0)
    {m : ℕ} (χ : DirichletCharacter ℂ m) (H1 H1' Hη Hη' HK HK' : ℂ → ℂ) (c1 b1 cη bη cK bK : ℂ)
    (d1 : Differentiable ℂ H1) (d1' : Differentiable ℂ H1') (dη : Differentiable ℂ Hη) (dη' : Differentiable ℂ Hη')
    (dK : Differentiable ℂ HK) (dK' : Differentiable ℂ HK') (hc1 : c1 ≠ 0) (hcη : cη ≠ 0) (hcK : cK ≠ 0)
    (E1 : IsEuler T (fun v => eulerFactorPolynomial (((SatakeSystemBackground.one : Sys F) v).map (· * DeepCharacters.dc χ v))) H1)
    (E1' : IsEuler T (fun v => eulerFactorPolynomial (((SatakeSystemBackground.one : Sys F) v).map fun z => (z * DeepCharacters.dc χ v)⁻¹)) H1')
    (Eη : IsEuler T (fun v => eulerFactorPolynomial ((SatakeSystemBackground.ch κ v).map (· * DeepCharacters.dc χ v))) Hη)
    (Eη' : IsEuler T (fun v => eulerFactorPolynomial ((SatakeSystemBackground.ch κ v).map fun z => (z * DeepCharacters.dc χ v)⁻¹)) Hη')
    (EK : IsEuler T' (fun v => eulerFactorPolynomial (((SatakeSystemBackground.one : Sys K) v).map (· * DeepCharacters.dc χ v))) HK)
    (EK' : IsEuler T' (fun v => eulerFactorPolynomial (((SatakeSystemBackground.one : Sys K) v).map fun z => (z * DeepCharacters.dc χ v)⁻¹)) HK')
    (f1 : ∀ s, H1 s * ∏ _i : F →+* ℂ, GaussianGammaProductRight ℝ ([(0, 0)] : List CharacterEntry) s = c1 * exp (b1 * s) * H1' (1 - s) * ∏ _i : F →+* ℂ, GaussianGammaProductLeft ℝ ([(0, 0)] : List CharacterEntry) s)
    (fη : ∀ s, Hη s * ∏ i : F →+* ℂ, GaussianGammaProductRight ℝ ([x i] : List CharacterEntry) s = cη * exp (bη * s) * Hη' (1 - s) * ∏ i : F →+* ℂ, GaussianGammaProductLeft ℝ ([x i] : List CharacterEntry) s)
    (fK : ∀ s, HK s * ∏ _w : InfinitePlace K, GaussianGammaProductRight ℂ ([(0, 0)] : List CharacterEntry) s = cK * exp (bK * s) * HK' (1 - s) * ∏ _w : InfinitePlace K, GaussianGammaProductLeft ℂ ([(0, 0)] : List CharacterEntry) s) :
    ∀ τ, x τ = (1, 0) := by
  have hκ : ∀ v ∉ T, κ v = 1 ∨ κ v = -1 := fun v hv => (hQL v hv).imp (·.1) (·.1)
  have hκi : ∀ v ∉ T, (κ v)⁻¹ = κ v := fun v hv => by rcases hκ v hv with h | h <;> rw [h] <;> norm_num
  have hκn : ∀ v ∉ T, ‖κ v‖ = 1 := fun v hv => by rcases hκ v hv with h | h <;> rw [h] <;> simp
  have P1 := conv T _ (DeepCharacters.dc χ) H1 E1 (fun v _ X => by simp [SatakeSystemBackground.one, eulerFactorPolynomial])
  have P1' := conv T _ (fun v => (DeepCharacters.dc χ v)⁻¹) H1' E1' (fun v _ X => by simp [SatakeSystemBackground.one, eulerFactorPolynomial])
  have Pη := conv T _ (fun v => κ v * DeepCharacters.dc χ v) Hη Eη (fun v _ X => by simp [SatakeSystemBackground.ch, eulerFactorPolynomial])
  have Pη' := conv T _ (fun v => κ v * (DeepCharacters.dc χ v)⁻¹) Hη' Eη' (fun v hv X => by simp [SatakeSystemBackground.ch, eulerFactorPolynomial, hκi v hv, mul_comm])
  have PK := conv T' _ (characterBaseChange K (DeepCharacters.dc χ : Pl F → ℂ)) HK EK (fun w _ X => by rw [dirichletCharacter_eq_restriction (F := F) hup χ w]; simp [SatakeSystemBackground.one, eulerFactorPolynomial])
  have PK' := conv T' _ (characterBaseChange K (fun v : Pl F => (DeepCharacters.dc χ v)⁻¹)) HK' EK' (fun w _ X => by
    rw [dirichletCharacter_eq_restriction (F := F) hup χ w]; simp [SatakeSystemBackground.one, eulerFactorPolynomial, characterBaseChange, inv_pow])
  have hHK : HK = fun s => H1 s * Hη s := id_right dK (d1.mul dη) 2
    (fun s hs => split hcL T T' hOver κ hind (DeepCharacters.dc χ) s _ _ _ (PK s hs) (P1 s hs) (Pη s hs))
  have hHK' : HK' = fun s => H1' s * Hη' s := id_right dK' (d1'.mul dη') 2
    (fun s hs => split hcL T T' hOver κ hind (fun v => (DeepCharacters.dc χ v)⁻¹) s _ _ _ (PK' s hs) (P1' s hs) (Pη' s hs))
  have n1 := he2n F T (DeepCharacters.dc χ) H1 (norm_dirichletPlaceValue_le_one χ) (conv' T (DeepCharacters.dc χ) (DeepCharacters.dc χ) H1 P1 fun _ _ => rfl)
  have n1' := he2n F T (fun v => (DeepCharacters.dc χ v)⁻¹) H1' (norm_inv_dirichletPlaceValue_le_one χ) (conv' T (fun v => (DeepCharacters.dc χ v)⁻¹) (fun v => (DeepCharacters.dc χ v)⁻¹) H1' P1' fun _ _ => rfl)
  have nη := he2n F T (fun v => if v ∈ T then 0 else κ v * DeepCharacters.dc χ v) Hη (fun v => by
    by_cases hv : v ∈ T
    · simp [hv]
    · simp only [hv, if_false, norm_mul, hκn v hv, one_mul]; exact norm_dirichletPlaceValue_le_one χ v) (conv' T (fun v => κ v * DeepCharacters.dc χ v) _ Hη Pη fun v hv => by simp [hv])
  have nη' := he2n F T (fun v => if v ∈ T then 0 else κ v * (DeepCharacters.dc χ v)⁻¹) Hη' (fun v => by
    by_cases hv : v ∈ T
    · simp [hv]
    · simp only [hv, if_false, norm_mul, hκn v hv, one_mul]; exact norm_inv_dirichletPlaceValue_le_one χ v) (conv' T (fun v => κ v * (DeepCharacters.dc χ v)⁻¹) _ Hη' Pη' fun v hv => by simp [hv])
  exact arch hdvR heb (card_eq hfin) x hx H1 H1' Hη Hη' d1 d1' dη dη' n1 n1' nη nη'
    c1 b1 cη bη cK bK hc1 hcη hcK f1 fη (fun s => by have := fK s; rw [hHK, hHK'] at this; exact this)

theorem main : GodementJacquetRamifiedTwist → RealGammaQuotientDeterminesEntries → RankOneArchimedeanLists → QuadraticCMCharacterForm → TotallyRealRankOneCharacter → TrivialFormParameterLists → DegreeOneEulerProductNonzero → WhittakerExponentBound.St_cL → WhittakerExponentBound.St_cIv → WhittakerExponentBound.CharacterValuesInfinite → NumberFieldPlaces.St_up → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → CMQuadraticCharacterExists := by
  intro hGA hdvR hil1 he2Y he2c he2t he2n hcL _ hzinf hup heb hF0 hFA hFL F K _ _ _ _ _ _ _ _ _ _ _ A A' μ μ' hSD hSD' hfin hj
  obtain ⟨N, T, T', η, κ, hEx, hEx', hOver, hn, hPar, hQL, hind⟩ := he2Y hF0 hFA hFL F K hfin
  obtain ⟨x, hx⟩ := he2c F A η hn
  have hLη : IsArchimedeanParameterList μ A η (fun τ => [x τ]) := hil1 F ℝ (F →+* ℂ) A μ η x hSD hn (fun i t g => (hx i).2.2.2 t g)
  obtain ⟨o, -, hoS, hoL⟩ := he2t F ℝ (F →+* ℂ) A μ hSD
  obtain ⟨o', -, hoS', hoL'⟩ := he2t K ℂ (InfinitePlace K) A' μ' hSD'
  obtain ⟨j1, g1⟩ := hGA F ℝ (F →+* ℂ) A μ hSD N T o SatakeSystemBackground.one (fun _ => [(0, 0)]) hEx (fun v _ => hoS v) hoL
  obtain ⟨j2, g2⟩ := hGA F ℝ (F →+* ℂ) A μ hSD N T η (SatakeSystemBackground.ch κ) (fun τ => [x τ]) hEx hPar hLη
  obtain ⟨j3, g3⟩ := hGA K ℂ (InfinitePlace K) A' μ' hSD' N T' o' SatakeSystemBackground.one (fun _ => [(0, 0)]) hEx' (fun v _ => hoS' v) hoL'
  obtain ⟨ζ, j, hjj, χ, hχ, -⟩ := ((hzinf N (N + 1) (max j1 (max j2 j3)) hEx.1 (by have := hEx.1; omega) (by simp)).1).nonempty
  obtain ⟨H1, H1', c1, b1, d1, d1', hc1, E1, E1', f1⟩ := g1 j (le_trans (le_max_left _ _) hjj) χ hχ
  obtain ⟨Hη, Hη', cη, bη, dη, dη', hcη, Eη, Eη', fη⟩ := g2 j (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hjj) χ hχ
  obtain ⟨HK, HK', cK, bK, dK, dK', hcK, EK, EK', fK⟩ := g3 j (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hjj) χ hχ
  have hxx := mid hdvR he2n hcL hup heb hfin T T' κ hOver hQL hind x (fun τ => ⟨(hx τ).1, (hx τ).2.1⟩) χ H1 H1' Hη Hη' HK HK' c1 b1 cη bη cK bK
    d1 d1' dη dη' dK dK' hc1 hcη hcK E1 E1' Eη Eη' EK EK' f1 fη fK
  have hx1 : x = fun _ => (1, 0) := funext hxx
  refine ⟨T, η, κ, ⟨hPar, fun τ => ⟨fun e' => ?_, fun e' _ _ => (no_iso τ e').elim⟩, fun w e' g => ?_⟩, hQL, ?_⟩
  · have := (hx τ).2.2.1
    rw [hxx τ, hj η.n τ e'] at this
    exact this
  · obtain ⟨τ, rfl⟩ : ∃ τ, InfinitePlace.mk τ = w := ⟨w.embedding, w.mk_embedding⟩
    rw [← hj η.n τ e', (hx τ).2.2.2, hxx τ, sign_character_det_neg_one hn]; ring
  · rw [hx1] at hLη; exact hLη
end GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter
