import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.IndexedTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalInducedModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation GeneralLinearForms.Proofs₂.LocalZetaLinearCombination GeneralLinearForms.Proofs₂.LocalModelTranslateLevel GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter

theorem main : AdelicAnalysis.St_bas → GammaMultiplicativity.IteratedInfiniteSetZariskiDense → ScaledCharacterConductor → St_e0 → UnipotentSubgroupsCompact → WhittakerFunctionalExists → WhittakerFunctionalUniqueLinear → CellVectorWhittakerLaurent → ExistsModelsOnParameterSet → WhittakerFunctionFromCellModel → ModelFromIwahoriExponents → ModelExtendsByCharacters → SmoothPrincipalSeriesGeneration → ModelWhittakerFactorization → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → GammaMultiplicativity.ExistsModelFamily := by
  intro hbas hzdI hchrc he0 hnrE hlamE hlamL hwbL hchD hchF hmdE hfuD hgenA hmdF hcmp hq1 _ _ _ _ hkcj hljC _ k _ _ _ _ v n c S hn hvS hUn
  have hc : c ≠ 0 := hUn.1
  obtain ⟨ρ, hρ⟩ := hchrc k v c hc
  obtain ⟨t₁, ht0, ht, htρ⟩ := smallT hbas hq1 v ρ hρ.pos
  have hψ : ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₁‖ → psi (algebraMap k _ c * ev v x) = 1 := fun x hx => hρ.one x (hx.trans htρ)
  let ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ := fun _ => 1
  have hξ1 : IsTrivialOnOneUnits v t₁ (fun i t => ξ i t) := fun i x _ => rfl
  have hT := ThX_one v S
  have base : ∀ (N : ℕ) (β : Fin N → ℂ), β ∈ Tor N → ChM v (chX v ξ (List.ofFn β)) ∧ IsTrivialOnOneUnits v t₁ (chX v ξ (List.ofFn β)) ∧ HasLevelAlong v (MonoidHom.id _) t₁ (E0 (n := N) v t₁ (chX v ξ (List.ofFn β))) := by
    intro N β hβ
    have h1 := torusChar_multiplicative v ξ _ (zero_notMem_ofFn_of_mem_torus β hβ)
    have h2 := torusChar_trivial_on_congruence hbas v ξ (List.ofFn β) t₁ ht hξ1
    exact ⟨h1, h2, (e0Spec (n := N) hnrE he0 v t₁ ht0 ht _ h1 h2).2⟩
  refine ⟨Wbt v c t₁ ξ, t₁, ht0, ?_, (hwbL k v n c t₁ ξ hc ht0 ht hξ1).2, ?_, ?_⟩
  · intro β hβ
    obtain ⟨-, -, hLj⟩ := base n β hβ
    have hw := (hwbL k v n c t₁ ξ hc ht0 ht hξ1).1 β hβ
    have hcont : ∀ x, Continuous fun g => E0 (n := n) v t₁ (chX v ξ (List.ofFn β)) (g * x) := fun x => by
      obtain ⟨t', ht', h⟩ := exists_level_translate hkcj t₁ ht0 _ hLj x
      exact (hljC k v n t' _ ht' h).continuous
    refine ⟨fun y g hy => ?_, fun κ hκ hκ1 g => ?_⟩
    · have h1 := (hlamL k v n c _ _ _ 0 0 (hcont g) (hcont g) (hw g)).2.2 y hy
      have h2 := hw (y * g)
      have e : (fun x => E0 (n := n) v t₁ (chX v ξ (List.ofFn β)) (x * (y * g))) = fun x => E0 (n := n) v t₁ (chX v ξ (List.ofFn β)) (x * y * g) := by
        funext x; rw [mul_assoc]
      rw [e] at h2
      exact (hlamL k v n c _ _ _ _ 0 ((hcont g).comp (continuous_mul_const y)) (hcont g) h2).1 h1
    · unfold Wbt
      have e : (fun x => E0 (n := n) v t₁ (chX v ξ (List.ofFn β)) (x * (g * κ))) = fun x => E0 (n := n) v t₁ (chX v ξ (List.ofFn β)) (x * g) := by
        funext x
        rw [← mul_assoc]
        exact hLj κ ⟨hκ, hκ1⟩ (x * g)
      rw [e]
  · obtain ⟨D, hDT, hIt, hD⟩ := hchD k v n c S _ _ ξ hn hvS hUn hT
    refine ⟨D, hDT, hzdI n D hIt, fun β hβ => ?_⟩
    obtain ⟨z, Φ, F, U, hz, hAA, hM, hCT⟩ := hD β hβ
    obtain ⟨Φ', κ, hAA', hFk⟩ := hchF k v n c S t₁ ξ _ β Φ F U hc hvS ht0 ht hξ1 hψ (hDT hβ) hAA hM hCT
    rw [powerSystem_one] at hAA'
    exact ⟨z, Φ', κ, hz, hAA', hFk⟩
  · intro d βd ad A hdn hExq hPar
    subst hdn
    obtain ⟨Φ₀, F₀, hAA₀, hM₀⟩ := hmdE k v c S d βd ad hvS hUn hExq hPar
    obtain ⟨z, Φ, F, hAA, hM⟩ := hfuD k v c S _ _ ξ d.n ad βd Φ₀ F₀ A hvS hUn hT hExq.1 hAA₀ hM₀
    rw [powerSystem_one] at hAA
    set L : List ℂ := βd ++ List.ofFn fun j => (((q v) ^ (-z j) : ℝ) : ℂ) with hL
    have hLl : L.length = d.n + A := by simp [hL, hExq.1]
    have hq : 0 < q v := by have := (hq1 k).1 v; linarith
    have hL0 : (0 : ℂ) ∉ L := by
      intro h0
      rcases List.mem_append.1 h0 with h | h
      · exact hExq.2.1 h
      · obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 h
        have : (0 : ℝ) < (q v) ^ (-z j) := Real.rpow_pos_of_pos hq _
        have hj' : (((q v) ^ (-z j) : ℝ) : ℂ) = 0 := hj
        exact this.ne' (by exact_mod_cast hj')
    have hbj : List.ofFn (bj (n := d.n + A) v βd z) = L := ofFnGetD L hLl
    have hTor : bj (n := d.n + A) v βd z ∈ Tor (d.n + A) := by
      intro i h0
      apply hL0
      have : L.getD i.val 0 = 0 := h0
      rw [List.getD_eq_getElem _ _ (by rw [hLl]; exact i.isLt)] at this
      exact this ▸ List.getElem_mem _
    obtain ⟨hChM, hCh1, hLj⟩ := base _ _ hTor
    have hw := (hwbL k v (d.n + A) c t₁ ξ hc ht0 ht hξ1).1 _ hTor
    rw [hbj] at hChM hCh1 hLj hw
    obtain ⟨hInd, ⟨t, htt, hLjF⟩, -⟩ := id hM
    obtain ⟨μd, hμd⟩ := hgenA k v (d.n + A) t₁ t _ F ht0 ht htt hChM hCh1 hInd hLjF
    obtain ⟨r, hΦc, -⟩ := hAA.mg
    obtain ⟨κ, hκ⟩ := hmdF k v (d.n + A) c _ Φ F (WhittakerRays.act μd (Wbt v c t₁ ξ (bj v βd z))) hc hΦc hAA.inv hM (by
      intro g
      have h1 := (lamAct' hlamL hkcj hljC c t₁ ht0 _ hLj _ hw μd.support (fun y => μd y) (fun y => g * y)).2
      have e : (fun x => F (x * g)) = ∑ y ∈ μd.support, μd y • fun x => E0 (n := d.n + A) v t₁ (chX v ξ L) (x * (g * y)) := by
        funext x
        rw [hμd, Finset.sum_apply]
        unfold WhittakerRays.act
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_assoc]; rfl
      rw [e]
      exact h1)
    exact ⟨z, μd, Φ, κ, hAA, hκ⟩

end GeneralLinearForms.Proofs₂.LocalInducedModel
