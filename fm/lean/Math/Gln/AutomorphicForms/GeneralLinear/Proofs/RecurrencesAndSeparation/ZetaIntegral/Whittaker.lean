import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.SchwartzBruhatInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Recurrences.Existence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.WhittakerZetaIntegral₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrenceExistence

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem valuation_det_eq_one_of_mem_integralGL {v : Pl k} {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) : Valued.v κ.val.det = 1 := by
  obtain ⟨κ₀, rfl⟩ := hκ
  have e : ∀ g : GL (Fin n) (v.adicCompletionIntegers k), (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype g).val.det = (g.val.det : v.adicCompletion k) := fun g =>
    ((v.adicCompletionIntegers k).subtype.map_det g.val).symm
  have h1 : Valued.v ((κ₀.val.det : v.adicCompletionIntegers k) : v.adicCompletion k) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (κ₀.val.det).2
  have h2 : Valued.v ((κ₀.inv.det : v.adicCompletionIntegers k) : v.adicCompletion k) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (κ₀.inv.det).2
  have h3 : ((κ₀.val.det : v.adicCompletionIntegers k) : v.adicCompletion k) * ((κ₀.inv.det : v.adicCompletionIntegers k) : v.adicCompletion k) = 1 := by
    rw [← MulMemClass.coe_mul, ← Matrix.det_mul, κ₀.val_inv, Matrix.det_one]; rfl
  rw [e]
  refine le_antisymm h1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (((κ₀.val.det : v.adicCompletionIntegers k) : v.adicCompletion k) * ((κ₀.inv.det : v.adicCompletionIntegers k) : v.adicCompletion k)) := by rw [h3, map_one]
    _ = _ * _ := map_mul _ _ _
    _ ≤ _ * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

theorem act_mapDomain_hom_apply {H H' : Type} [Group H] [Group H'] (j : H →* H') (ν : H →₀ ℂ) (F : H' → ℂ) (g : H') : act (ν.mapDomain j) F g = ν.sum fun y c => c * F (g * j y) := by
  unfold act
  rw [Finsupp.sum_mapDomain_index (by intro; simp) (by intros; ring)]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → ClassAdmissibility.ClassFiniteTranslateCombination → WhittakerRays.LevelVectorsFiniteDimensional → WhittakerDualBasisExpansion →
    LocalZetaFunction.TruncatedOperatorFiniteSum → LocalZetaFunction.IntegralOperatorLevel → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.St_ser → ZetaIntegralWhittakerExpansion := by
  intro hb hc _ _ _ _ _ _ co1 _ clA adm1 dualW fsum iolev levj ser k _ _ _ _ v μ _ f φ hCl Ψ hΨ
  have Bs := hb k
  have C := hc k f.n
  have A := co1 k f.n 1
  obtain ⟨hcf, -, M₀, hM₀, hL₀⟩ := id hCl
  have t0 : pv v M₀.val ≠ 0 := (M₀.isUnit.map (pv v)).ne_zero
  have Ljφ : HasLevelAlong v (finitePlaceEmbedding v) (pv v M₀.val) φ := (levj k v f.n M₀ φ).1 fun y g hy => hL₀ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  obtain ⟨t₁, ht₁, ht₁', hfix⟩ := schwartzBruhat_biinvariant_congruence_subgroup Bs C v hΨ
  obtain ⟨M₁, hM₁⟩ := idele_at Bs v (Units.mk0 t₁ ht₁)
  have ce : ((({v} : Finset (Pl k)) : Set (Pl k))) = {v} := Finset.coe_singleton v
  have fin := adm1 k f φ {v} M₁ hCl
  rw [ce] at fin
  set V := Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ Lev {v} M₁ ψ} with hV
  have Vs : V ≤ spn {v} φ := Submodule.span_le.2 fun ψ h => h.1
  obtain ⟨N, g, e, he, hrep⟩ := dualW k f V fin fun ψ hψ => by
    by_cases z : ψ = 0
    · exact Or.inl z
    · obtain ⟨ν, νon, rfl⟩ := exists_eq_act_of_mem_spn (Vs hψ)
      exact Or.inr (clA k f φ {v} ν hCl νon z)
  choose m _ hm using fun e : ℤ => fsum k v f.n μ (pv v M₀.val) e t0 Ψ hΨ
  obtain ⟨φb, rfl⟩ := exists_boundedContinuous_of_class hCl
  have τe : ∀ e : ℤ, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) ⇑φb = act ((m e).mapDomain (finitePlaceEmbedding v)) ⇑φb := fun e => by
    funext x; rw [hm e _ _ _ Ljφ, act_mapDomain_hom_apply]
  have mon : ∀ e : ℤ, ∀ y ∈ ((m e).mapDomain (finitePlaceEmbedding v : _ →* G k f.n)).support, IsTrivialOffPlaces {v} y := fun e y hy => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    exact on_jFin C v x
  have τV : ∀ e : ℤ, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) ⇑φb ∈ V := fun e => by
    refine Submodule.subset_span ⟨?_, ?_⟩
    · rw [τe]
      exact act_mem_spn (mon e) (Submodule.subset_span ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by funext g; simp⟩)
    · refine (levj k v f.n M₁ _).2 ?_
      rw [hM₁]
      refine iolev k v f.n μ t₁ _ (finitePlaceEmbedding v) ⇑φb (restrictToDetValuation e Ψ) ht₁'.le fun κ hκ x => ?_
      unfold restrictToDetValuation
      have d : (of (of.symm (κ.val * of x)) : Matrix (Fin f.n) (Fin f.n) _).det = κ.val.det * (of x).det := Matrix.det_mul _ _
      rw [d, map_mul, valuation_det_eq_one_of_mem_integralGL hκ.1, one_mul, (hfix κ hκ x).1]
  have LjW : HasLevelAlong v (finitePlaceEmbedding v) (pv v M₀.val) (co 1 0 ⇑φb) := fun κ hκ x => by
    rw [← A.rt]
    congr 1
    funext y
    exact Ljφ κ hκ y
  have Wτ : ∀ e : ℤ, co 1 0 (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) ⇑φb) = LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) (co 1 0 ⇑φb) := fun e => by
    rw [τe, co_act A]
    funext x
    rw [hm e _ _ _ LjW, act_mapDomain_hom_apply]
  obtain ⟨Lc, -, hLc⟩ := A.clm 0
  refine ⟨N, g, e, fun r => Vs (he r), fun s x hs => ?_⟩
  have S1 := (ser k v f.n μ _ (finitePlaceEmbedding v) ⇑φb (pv v M₀.val) ‖φb‖ t0 Ljφ (fun h => φb.norm_coe_le_norm h) Ψ hΨ).2 s x hs
  have S2 := fun r => (ser k v f.n μ _ (finitePlaceEmbedding v) (co 1 0 ⇑φb) (pv v M₀.val) ‖Lc φb‖ t0 LjW (fun h => by rw [← hLc]; exact (Lc φb).norm_coe_le_norm h) Ψ hΨ).2 s (g r) hs
  have S3 := hasSum_sum (s := Finset.univ) fun r _ => (S2 r).mul_right (e r x)
  have e2 : ∀ e' : ℤ, exp (-(s - (f.n + 1) / 2) * e' * Real.log (q v)) * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e' Ψ) ⇑φb x =
      ∑ r, exp (-(s - (f.n + 1) / 2) * e' * Real.log (q v)) * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e' Ψ) (co 1 0 ⇑φb) (g r) * e r x := fun e' => by
    conv_lhs => rw [hrep _ (τV e')]
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Wτ]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [e2] at S1
  exact S1.unique S3

end GeneralLinearForms.Proofs₂.WhittakerZetaIntegral₂
