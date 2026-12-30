import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedSections.BigCellSection

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation GeneralLinearForms.Proofs₂.LocalZetaLinearCombination GeneralLinearForms.Proofs₂.LocalModelTranslateLevel

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem indTr {v : Pl k} {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (h : Ind χ F) (x : GL (Fin n) (v.adicCompletion k)) : Ind χ fun g => F (g * x) := by
  intro y τ g hy
  show F (y * dg τ * g * x) = _ * F (g * x)
  rw [mul_assoc (y * dg τ) g x, h y τ (g * x) hy]

theorem zero_notMem_ofFn_of_mem_torus (β : Fin n → ℂ) (h : β ∈ Tor n) : (0 : ℂ) ∉ List.ofFn β := by
  intro h0
  obtain ⟨i, hi⟩ := (List.mem_ofFn' β 0).1 h0
  exact h i hi

theorem main : St_e0 → UnipotentSubgroupsCompact → WhittakerFunctionalExists → WhittakerFunctionalUniqueLinear → GenerationByOpenCellTranslates → ModelWhittakerFactorization → CellVectorWhittakerLaurent → WhittakerValueAtOneNonzero → TranslateSumStaysAutomorphic → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → WhittakerFunctionFromCellModel := by
  intro he0 hnrE hlamE hlamL hgenU hmdF hwbL hwb1 haaJ hbas hcmp _ _ _ _ _ _ _ _ hkcj hljC hcoL k _ _ _ v n c S t₁ ξ a β Φ F U hc hvS ht0 ht hξ1 hψ hβ hAA hM hCT
  set χ := chX v ξ (List.ofFn β) with hχ
  have hChM : ChM v χ := torusChar_multiplicative v ξ _ (zero_notMem_ofFn_of_mem_torus β hβ)
  have hCh1 : IsTrivialOnOneUnits v t₁ χ := torusChar_trivial_on_congruence hbas v ξ _ t₁ ht hξ1
  obtain ⟨⟨U₀, hU₀, hCT₀⟩, hLj₀⟩ := e0Spec (n := n) hnrE he0 v t₁ ht0 ht χ hChM hCh1
  obtain ⟨m, hm⟩ := hgenU k v n t₁ χ U F ht0 ht hChM hCh1 hCT
  obtain ⟨hInd, ⟨t, htt, hLj⟩, hrel⟩ := id hM
  obtain ⟨r, hΦc, -⟩ := hAA.mg
  have hMdl' : IsInducedModelOf v χ (aJ v m Φ) (E0 v t₁ χ) := by
    refine ⟨hCT₀.ind, ⟨t₁, ht0, hLj₀⟩, fun m' hm' => ?_⟩
    rw [hm] at hm'
    have h3 : WhittakerRays.act (conv m' m) F = 0 := by
      have := actConv (MonoidHom.id _) m' m F
      rw [mapId, mapId, mapId] at this
      rw [this]; exact hm'
    have := hrel _ h3
    unfold aJ at this ⊢
    rw [← actConv]; exact this
  have hcm : Continuous (aJ v m Φ) := by
    have : aJ v m Φ = fun a => ∑ i ∈ m.support, (m i • Φ ∘ fun x => x * finitePlaceEmbedding v i) a := by
      funext g; unfold aJ; rw [act_mapDomain_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum]; rfl
    rw [this]
    exact continuous_finset_sum _ fun x _ => (hΦc.comp (continuous_mul_const (finitePlaceEmbedding v x))).const_smul (m x)
  have hIn : IsInvariantRationalUnipotentFromRow n (aJ v m Φ) := by
    intro γ g hγ
    unfold aJ
    rw [act_mapDomain_eq_linearCombination, act_mapDomain_eq_linearCombination]
    have : (fun x => Φ (rat γ * g * finitePlaceEmbedding v x)) = fun x => Φ (g * finitePlaceEmbedding v x) := by
      funext x; rw [mul_assoc]; exact hAA.inv γ _ hγ
    rw [this]
  obtain ⟨κ, hκ⟩ := hmdF k v n c χ (aJ v m Φ) (E0 v t₁ χ) (Wbt v c t₁ ξ β) hc hcm hIn hMdl' ((hwbL k v n c t₁ ξ hc ht0 ht hξ1).1 β hβ)
  refine ⟨aJ v m Φ, κ, haaJ k v n c S a Φ m hvS hAA ?_, hκ⟩
  have hwF : ∀ g, ∃ ℓ, IsLam v c (fun x => F (x * g)) ℓ := by
    intro g
    obtain ⟨t', ht', hL'⟩ := exists_level_translate hkcj t htt F hLj g
    obtain ⟨r₀, hr₀⟩ := hlamE k v n c t' hc ht'
    obtain ⟨ℓ, h1, -⟩ := hr₀ χ _ (indTr hInd g) hL'
    exact ⟨ℓ, r₀, h1⟩
  choose wF hwF' using hwF
  obtain ⟨κF, hκF, hblind⟩ := hmdF k v n c χ Φ F wF hc hΦc hAA.inv hM hwF'
  have hκ1 : κF 1 ≠ 0 := by
    intro h0
    apply hAA.one
    rw [hκF 1, h0, mul_zero]
  have hj : ∀ x : GL (Fin n) (v.adicCompletion k), gv v (finitePlaceEmbedding v x) = x := fun x => ((hcmp k n).jF v x).2.1
  have e1 : co c 0 (aJ v m Φ) 1 = (∑ x ∈ m.support, m x * wF x) * κF 1 := by
    unfold aJ
    rw [hcoL k n c 0 _ Φ hΦc, act_mapDomain_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_eq_mul, hκF, map_mul, map_one, one_mul, hj, hblind]; ring
  obtain ⟨hcont, hlam⟩ := lamAct hlamL hkcj hljC c t htt F hLj wF hwF' m.support (fun x => m x)
  have hFm : E0 v t₁ χ = ∑ x ∈ m.support, m x • fun g => F (g * x) := by
    rw [hm]; funext g; unfold WhittakerRays.act; rw [Finsupp.sum, Finset.sum_apply]; rfl
  rw [← hFm] at hcont hlam
  have hl1 : IsLam v c (E0 (n := n) v t₁ χ) (Wbt v c t₁ ξ β 1) := by
    have := (hwbL k v n c t₁ ξ hc ht0 ht hξ1).1 β hβ 1
    simpa using this
  have e2 := (hlamL k v n c _ _ _ _ 0 hcont hcont hlam).1 hl1
  rw [e1, e2]
  exact mul_ne_zero (hwb1 k v n c t₁ ξ hc ht0 ht hξ1 hψ β hβ) hκ1

end GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter
