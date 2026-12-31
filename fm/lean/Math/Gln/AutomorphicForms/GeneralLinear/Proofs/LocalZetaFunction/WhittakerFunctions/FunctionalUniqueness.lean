import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.WhittakerFunctions.FunctionalLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFunctionalUniqueness₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter GeneralLinearForms.Proofs₂.RationalSeriesExtension

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem lam_uniq (hlcF : GodementJacquet.AdicCompletionProperMeasure) (hnu : GodementJacquet.St_nu) (hnrE : UnipotentSubgroupsCompact) (v : Pl k) (c : k) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (ℓ ℓ' : ℂ)
    (h : IsLam v c F ℓ) (h' : IsLam v c F ℓ') : ℓ = ℓ' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  obtain ⟨J, hJ, hJc⟩ := (hnrE k v n).1 (max r r')
  have pr : ProperSpace (v.adicCompletion k) := (hlcF k v).1
  obtain ⟨ν, hν⟩ := hnu _ n J hJc
  rw [← hr _ (le_max_left _ _) J ν hJ hν, ← hr' _ (le_max_right _ _) J ν hJ hν]

theorem core (hlcF : GodementJacquet.AdicCompletionProperMeasure) (hbas : AdelicAnalysis.St_bas) (hnu : GodementJacquet.St_nu) (hnrE : UnipotentSubgroupsCompact) (he0 : St_e0) (hlam : WhittakerFunctionalExists) (hnuF : TwistedUnipotentMeanFiniteSum) (hkcj : CongruenceSubgroupConjugate)
    (v : Pl k) (c : k) (t₁ : v.adicCompletion k) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ)
    (hc : c ≠ 0) (ht0 : t₁ ≠ 0) (ht : ‖t₁‖ < 1) (h1 : IsTrivialOnOneUnits v t₁ (fun i t => ξ i t)) (g : GL (Fin n) (v.adicCompletion k)) :
    ∃ (C : ℂ) (e : GL (Fin n) (v.adicCompletion k) →₀ ℂ), ∀ β ∈ Tor n,
      IsLam v c (fun x => E0 v t₁ (chX v ξ (List.ofFn β)) (x * g)) (C * act e (fun x => E0 v t₁ (chX v ξ (List.ofFn β)) (x * g)) (wl n)) := by
  obtain ⟨t', ht', -, hk⟩ := hkcj k v n t₁ g⁻¹ ht0
  obtain ⟨r₀, hr₀⟩ := hlam k v n c t' hc ht'
  obtain ⟨J, hJ, hJc⟩ := (hnrE k v n).1 r₀
  have pr : ProperSpace (v.adicCompletion k) := (hlcF k v).1
  obtain ⟨ν, hν⟩ := hnu _ n J hJc
  obtain ⟨e, -, -, he⟩ := hnuF k v n c t' J ν hc ht' (fun y hy => ((hJ y).1 hy).1) hJc hν
  refine ⟨(q v : ℂ) ^ (r₀ * dN n), e, fun β hβ => ?_⟩
  obtain ⟨⟨U', -, hCT⟩, hL⟩ := e0Spec (n := n) hnrE he0 v t₁ ht0 ht _ (torusChar_multiplicative v ξ _ (notMem0 hβ)) (torusChar_trivial_on_congruence hbas v ξ _ t₁ ht h1)
  have hI : Ind (chX v ξ (List.ofFn β)) (fun x => E0 v t₁ (chX v ξ (List.ofFn β)) (x * g)) := fun y t x hy => by
    show E0 v t₁ (chX v ξ (List.ofFn β)) (y * dg t * x * g) = _
    rw [mul_assoc]; exact hCT.ind y t (x * g) hy
  have hL' : HasLevelAlong v (MonoidHom.id _) t' (fun x => E0 v t₁ (chX v ξ (List.ofFn β)) (x * g)) := fun κ hκ x => by
    show E0 v t₁ (chX v ξ (List.ofFn β)) (x * κ * g) = E0 v t₁ (chX v ξ (List.ofFn β)) (x * g)
    have := hL _ (hk κ hκ) (x * g)
    rw [← this]; congr 1
    simp [mul_assoc]
  obtain ⟨ℓ, hℓ, -⟩ := hr₀ _ _ hI hL'
  refine ⟨r₀, fun r hr J' ν' hJ' hν' => ?_⟩
  rw [hℓ r hr J' ν' hJ' hν', ← hℓ r₀ le_rfl J ν hJ hν, he _ hL']

theorem main : AdelicAnalysis.St_bas → GodementJacquet.St_nu → UnipotentSubgroupsCompact → St_e0 → WhittakerFunctionalExists → TwistedUnipotentMeanFiniteSum → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → CellVectorWhittakerLaurent := by
  intro hbas hnu hnrE he0 hlam hnuF _ hq hlcF _ _ _ _ _ _ hkcj _ _ k _ _ v n c t₁ ξ hc ht0 ht h1
  have hW : ∀ g, ∃ (C : ℂ) (e : GL (Fin n) (v.adicCompletion k) →₀ ℂ), ∀ β ∈ Tor n,
      IsLam v c (fun x => E0 v t₁ (chX v ξ (List.ofFn β)) (x * g)) (Wbt v c t₁ ξ β g) ∧
      Wbt v c t₁ ξ β g = C * act e (fun x => E0 v t₁ (chX v ξ (List.ofFn β)) (x * g)) (wl n) := fun g => by
    obtain ⟨C, e, h⟩ := core hlcF hbas hnu hnrE he0 hlam hnuF hkcj v c t₁ ξ hc ht0 ht h1 g
    refine ⟨C, e, fun β hβ => ?_⟩
    have hs : IsLam v c (fun x => E0 v t₁ (chX v ξ (List.ofFn β)) (x * g)) (Wbt v c t₁ ξ β g) :=
      Classical.epsilon_spec (p := fun ℓ => IsLam v c (fun x => E0 v t₁ (chX v ξ (List.ofFn β)) (x * g)) ℓ) ⟨_, h β hβ⟩
    exact ⟨hs, lam_uniq hlcF hnu hnrE v c _ _ _ hs (h β hβ)⟩
  refine ⟨fun β hβ g => ?_, fun g => ?_⟩
  · obtain ⟨C, e, h⟩ := hW g
    exact (h β hβ).1
  · obtain ⟨C, e, h⟩ := hW g
    refine lp_congr (lp_mul (lp_const C) (lp_sum e.support (fun y β => e y * E0 v t₁ (chX v ξ (List.ofFn β)) (wl n * y * g))
      fun y _ => lp_mul (lp_const _) (val hbas hq hnrE he0 v t₁ ξ ht0 ht h1 _))) fun β hβ => ?_
    rw [(h β hβ).2]; rfl

end GeneralLinearForms.Proofs₂.WhittakerFunctionalUniqueness₂
