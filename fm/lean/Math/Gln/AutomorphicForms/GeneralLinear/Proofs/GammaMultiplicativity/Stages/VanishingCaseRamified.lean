import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Stages.VanishingCase
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Triangular.DeterminantNearOne
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedExponentRemoval

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.VanishingCaseRamified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries
open GeneralLinearForms.Proofs₂.GammaInductiveStep GeneralLinearForms.Proofs₂.GammaVanishingCase GeneralLinearForms.Proofs₂.L_k37

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}

theorem localCharacter_inv_ne_zero (η : CharactersOfLevelTrivialAt v ϖ t) (x : (v.adicCompletion k)ˣ) : cx v η.1⁻¹ x ≠ 0 := by
  unfold cx; exact Units.ne_zero _

theorem cx_eq_one_of_near_one (η : CharactersOfLevelTrivialAt v ϖ t) (x : (v.adicCompletion k)ˣ) (h : ‖x.val - 1‖ ≤ ‖t‖) : cx v η.1⁻¹ x = 1 := by
  have := (η⁻¹).2.2 x h
  show (((η.1⁻¹ : (v.adicCompletion k)ˣ →* ℂˣ) x : ℂˣ) : ℂ) = 1
  have e : ((η⁻¹ : CharactersOfLevelTrivialAt v ϖ t) : (v.adicCompletion k)ˣ →* ℂˣ) = η.1⁻¹ := rfl
  rw [← e, this, Units.val_one]

theorem cx_inv_varpi_eq_one (η : CharactersOfLevelTrivialAt v ϖ t) : cx v η.1⁻¹ ϖ = 1 := by
  have := (η⁻¹).2.1
  show (((η.1⁻¹ : (v.adicCompletion k)ˣ →* ℂˣ) ϖ : ℂˣ) : ℂ) = 1
  have e : ((η⁻¹ : CharactersOfLevelTrivialAt v ϖ t) : (v.adicCompletion k)ˣ →* ℂˣ) = η.1⁻¹ := rfl
  rw [← e, this, Units.val_one]

theorem exists_level_localTwist (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (η : CharactersOfLevelTrivialAt v ϖ t) (ht : t ≠ 0) {F : GL (Fin n) (v.adicCompletion k) → ℂ} {t' : v.adicCompletion k} (ht' : t' ≠ 0)
    (hF : HasLevelAlong v (MonoidHom.id _) t' F) : ∃ s : v.adicCompletion k, s ≠ 0 ∧ HasLevelAlong v (MonoidHom.id _) s (auxiliaryLocalDatum₂ v η F) := by
  obtain ⟨s, s0, s1, s2⟩ : ∃ s : v.adicCompletion k, s ≠ 0 ∧ ‖s‖ ≤ ‖t'‖ ∧ ‖s‖ ≤ ‖t‖ := by
    rcases le_total ‖t‖ ‖t'‖ with h | h
    · exact ⟨t, ht, h, le_rfl⟩
    · exact ⟨t', ht', le_rfl, h⟩
  refine ⟨s, s0, fun κ hκ g => ?_⟩
  have h1 : F (g * κ) = F g := hF κ ⟨hκ.1, fun a b => (hκ.2 a b).trans s1⟩ g
  have h2 : ‖(GeneralLinearGroup.det κ).val - 1‖ ≤ ‖t‖ :=
    (GeneralLinearForms.Proofs₂.RankinSelbergTriangular.det_sub_one_le (K := v.adicCompletion k) (fun x y => ((Bs.nrm v x).2.2 y).2) κ.val (norm_nonneg s)
      (fun a b => ((C.ko v κ).1 hκ.1 a b).1) hκ.2).trans s2
  show auxiliaryLocalDatum₂ v η F (g * κ) = auxiliaryLocalDatum₂ v η F g
  unfold auxiliaryLocalDatum₂
  rw [h1, map_mul, map_mul, cx_eq_one_of_near_one η _ h2, mul_one]

theorem localTwist_mid (Bs : AdeleComponentProperties k) (hϖ : Unif v ϖ) {F : GL (Fin n) (v.adicCompletion k) → ℂ} {s : v.adicCompletion k} (hs : s ≠ 0) (hF : HasLevelAlong v (MonoidHom.id _) s F) : Mid F := fun g => by
  obtain ⟨t', t0, -, -, hc⟩ := conj_kl' Bs hϖ g hs
  refine ⟨t', t0, fun κ hκ x => ?_⟩
  have := hF _ (hc κ hκ) (x * g)
  rw [← this]; congr 1
  simp [mul_assoc]

theorem det_singleEntryDiagonal (hm : St_mat) {i : ℕ} (hi : i < n) (τ : (v.adicCompletion k)ˣ) : GeneralLinearGroup.det (ai n i τ) = τ := by
  unfold ai
  rw [(hm _ n).dg.2.1, Finset.prod_eq_single (⟨i, hi⟩ : Fin n)]
  · simp
  · intro b _ hb
    rw [if_neg fun h => hb (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem unitMean_twl_eq_akX_mul_cx (hm : St_mat) (μ : Measure (v.adicCompletion k)) (η : CharactersOfLevelTrivialAt v ϖ t) {i : ℕ} (hi : i < n) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) (j : ℕ) :
    ak v μ ϖ i (auxiliaryLocalDatum₂ v η F) g j = torusCharacterCoeff v μ η i F g j * cx v η.1⁻¹ (GeneralLinearGroup.det g) := by
  unfold ak torusCharacterCoeff
  have e : (fun x : v.adicCompletion k => if hx : x = 0 then 0 else auxiliaryLocalDatum₂ v η F (ai n i (ϖ ^ j * Units.mk0 x hx) * g)) =
      fun x => e0 v (fun u => cx v η.1⁻¹ u * F (ai n i (ϖ ^ j * u) * g)) x * cx v η.1⁻¹ (GeneralLinearGroup.det g) := by
    funext x
    unfold e0
    by_cases hx : x = 0
    · rw [dif_pos hx, dif_pos hx, zero_mul]
    · rw [dif_neg hx, dif_neg hx]
      unfold auxiliaryLocalDatum₂
      rw [map_mul, det_singleEntryDiagonal hm hi, map_mul, map_mul, map_pow, cx_inv_varpi_eq_one, one_pow, one_mul]
      ring
  rw [e, integral_mul_const]
  ring

theorem main : GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_cmp → LocalZetaFunction.St_ball → LocalZetaFunction.St_chr → IwahoriForms.LocalCharactersFiniteUnitary → TranslatesPreserveLocalWhittaker → AdelicAnalysis.St_bas → ReductionTheory.St_mat → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.TruncatedOperatorFiniteSum → LocalZetaFunction.St_ser → RecurrencesAndSeparation.LocalZetaIntegralRaySeries → EventualVanishingOfCoefficients := by
  intro hlc hc hball hchr _ _ hb hm _ hfs hser hza
  intro k _ _ _ _ v μ _ ϖ t f φ c₀ i l h L F c η hLab _ hPe hak
  obtain ⟨hϖ, ht0, -⟩ := hLab
  obtain ⟨ρ₀, hch⟩ := hchr k v
  obtain ⟨t', ht', hFl'⟩ := hPe.ty.lev
  obtain ⟨s, hs, hFl⟩ := exists_level_localTwist (hb k) (hc k f.n) η ht0 ht' hFl'
  have hMid : Mid (auxiliaryLocalDatum₂ v η F) := localTwist_mid (hb k) hϖ hs hFl
  obtain ⟨g₀, hg₀⟩ : ∃ g, F g ≠ 0 := by
    by_contra hh; push Not at hh; exact hPe.ne (funext hh)
  have hg₁ : auxiliaryLocalDatum₂ v η F g₀ ≠ 0 := mul_ne_zero hg₀ (localCharacter_inv_ne_zero η _)
  have hty : ∀ y g, Uni y → auxiliaryLocalDatum₂ v η F (y * g) = psi (ev v (sup i y)) * auxiliaryLocalDatum₂ v η F g := fun y g hy => by
    unfold auxiliaryLocalDatum₂
    rw [hPe.ty.ty y g hy, map_mul, ((hm _ f.n).z0 y).2.2.2.2.2.2 hy, one_mul, mul_assoc]
  have hak' : ∀ g, ∃ k₀, ∀ j ≥ k₀, ak v μ ϖ i (auxiliaryLocalDatum₂ v η F) g j = 0 := fun g => by
    obtain ⟨k₀, hk⟩ := hak g
    exact ⟨k₀, fun j hj => by rw [unitMean_twl_eq_akX_mul_cx hm μ η (by omega), hk j hj, zero_mul]⟩
  obtain ⟨t₂, t0, t1, hlv⟩ := exists_level_restriction hb hϖ h hs hFl g₀
  obtain ⟨R, hR, hRpos⟩ := (((hPe.ser η).2 g₀).and (eventually_gt_atTop 0)).exists
  have hΨ : TruncatedTraceCharacter₂ v (l + 1) R ∈ TsF (v.adicCompletion k) (l + 1) := (hball k v (l + 1) _ ρ₀ t₂ R hch t1.le hRpos).1
  obtain ⟨N, ν, hfix, hT⟩ := tail hser hfs (GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality.one_lt_q v) μ t0 hΨ (hza k v μ (l + 1) ϖ t₂ (Nat.succ_pos l) hϖ t0 _ hΨ)
  have hv := fun r => van hb hlc hc hm μ hMid ϖ h g₀ (hfix r) hlv hak'
  choose Jr hJr using hv
  obtain ⟨e₁, he₁⟩ := hT _ (La_unipotent_mul_eq_psi_mul hm h hty g₀) hlv (∑ r, Jr r) fun r j hj =>
    hJr r j (le_trans (Finset.single_le_sum (f := Jr) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)) hj)
  refine ⟨e₁, fun e he => ?_⟩
  have h1 := hR e 1
  rw [he₁ e he, La_apply_one] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_right hg₁

end GeneralLinearForms.Proofs₂.VanishingCaseRamified
