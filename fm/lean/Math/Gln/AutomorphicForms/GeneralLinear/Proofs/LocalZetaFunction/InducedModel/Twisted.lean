import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.IndexedTranslates
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedMultiplicativity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistedInducedModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation GeneralLinearForms.Proofs₂.LocalZetaLinearCombination GeneralLinearForms.Proofs₂.LocalModelTranslateLevel GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter GeneralLinearForms.Proofs₂.LocalInducedModel

theorem main : AdelicAnalysis.St_bas → GammaMultiplicativity.IteratedInfiniteSetZariskiDense → ScaledCharacterConductor → St_e0 → UnipotentSubgroupsCompact → WhittakerFunctionalExists → WhittakerFunctionalUniqueLinear → CellVectorWhittakerLaurent → ExistsModelsOnParameterSet → WhittakerFunctionFromCellModel → ModelExtendsByCharacters → SmoothPrincipalSeriesGeneration → ModelWhittakerFactorization → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → GammaMultiplicativity.ExistsRamifiedModelFamily := by
  intro hbas hzdI hchrc he0 hnrE hlamE hlamL hwbL hchD hchF hfuD hgenA hmdF hcmp hq1 hkcj hljC k _ _ _ _ v n c S θ e ξ t hn hvS hUn hT htt0 hCh
  have hc : c ≠ 0 := hUn.1
  obtain ⟨ρ, hρ⟩ := hchrc k v c hc
  obtain ⟨t₁, ht0, ht, htρ⟩ := smallT hbas hq1 v (min ρ ‖t‖) (lt_min hρ.pos (norm_pos_iff.2 htt0))
  have hψ : ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₁‖ → psi (algebraMap k _ c * ev v x) = 1 := fun x hx => hρ.one x (hx.trans (htρ.trans (min_le_left _ _)))
  have hξ1 : IsTrivialOnOneUnits v t₁ (fun i x => ξ i x) := fun i x hx => hCh i x (hx.trans (htρ.trans (min_le_right _ _)))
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
      have e' : (fun x => E0 (n := n) v t₁ (chX v ξ (List.ofFn β)) (x * (y * g))) = fun x => E0 (n := n) v t₁ (chX v ξ (List.ofFn β)) (x * y * g) := by
        funext x; rw [mul_assoc]
      rw [e'] at h2
      exact (hlamL k v n c _ _ _ _ 0 ((hcont g).comp (continuous_mul_const y)) (hcont g) h2).1 h1
    · unfold Wbt
      have e' : (fun x => E0 (n := n) v t₁ (chX v ξ (List.ofFn β)) (x * (g * κ))) = fun x => E0 (n := n) v t₁ (chX v ξ (List.ofFn β)) (x * g) := by
        funext x
        rw [← mul_assoc]
        exact hLj κ ⟨hκ, hκ1⟩ (x * g)
      rw [e']
  · obtain ⟨D, hDT, hIt, hD⟩ := hchD k v n c S θ e ξ hn hvS hUn hT
    refine ⟨D, hDT, hzdI n D hIt, fun β hβ => ?_⟩
    obtain ⟨z, Φ, F, U, hz, hAA, hM, hCT⟩ := hD β hβ
    obtain ⟨Φ', κ, hAA', hFk⟩ := hchF k v n c S t₁ ξ _ β Φ F U hc hvS ht0 ht hξ1 hψ (hDT hβ) hAA hM hCT
    exact ⟨z, Φ', κ, hz, hAA', hFk⟩
  · intro n₀ A a β₀ Φ₀ F₀ hdn hlen hβ0 hAA₀ hM₀
    subst hdn
    obtain ⟨z, Φ, F, hAA, hM⟩ := hfuD k v c S θ e ξ n₀ a β₀ Φ₀ F₀ A hvS hUn hT hlen hAA₀ hM₀
    set L : List ℂ := β₀ ++ List.ofFn fun j => (((q v) ^ (-z j) : ℝ) : ℂ) with hL
    have hLl : L.length = n₀ + A := by simp [hL, hlen]
    have hq : 0 < q v := by have := (hq1 k).1 v; linarith
    have hL0 : (0 : ℂ) ∉ L := by
      intro h0
      rcases List.mem_append.1 h0 with h | h
      · exact hβ0 h
      · obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 h
        have : (0 : ℝ) < (q v) ^ (-z j) := Real.rpow_pos_of_pos hq _
        have hj' : (((q v) ^ (-z j) : ℝ) : ℂ) = 0 := hj
        exact this.ne' (by exact_mod_cast hj')
    have hbj : List.ofFn (bj (n := n₀ + A) v β₀ z) = L := ofFnGetD L hLl
    have hTor : bj (n := n₀ + A) v β₀ z ∈ Tor (n₀ + A) := by
      intro i h0
      apply hL0
      have : L.getD i.val 0 = 0 := h0
      rw [List.getD_eq_getElem _ _ (by rw [hLl]; exact i.isLt)] at this
      exact this ▸ List.getElem_mem _
    obtain ⟨hChM, hCh1, hLj⟩ := base _ _ hTor
    have hw := (hwbL k v (n₀ + A) c t₁ ξ hc ht0 ht hξ1).1 _ hTor
    rw [hbj] at hChM hCh1 hLj hw
    obtain ⟨hInd, ⟨t', htt, hLjF⟩, -⟩ := id hM
    obtain ⟨μd, hμd⟩ := hgenA k v (n₀ + A) t₁ t' _ F ht0 ht htt hChM hCh1 hInd hLjF
    obtain ⟨r, hΦc, -⟩ := hAA.mg
    obtain ⟨κ, hκ⟩ := hmdF k v (n₀ + A) c _ Φ F (WhittakerRays.act μd (Wbt v c t₁ ξ (bj v β₀ z))) hc hΦc hAA.inv hM (by
      intro g
      have h1 := (lamAct' hlamL hkcj hljC c t₁ ht0 _ hLj _ hw μd.support (fun y => μd y) (fun y => g * y)).2
      have e' : (fun x => F (x * g)) = ∑ y ∈ μd.support, μd y • fun x => E0 (n := n₀ + A) v t₁ (chX v ξ L) (x * (g * y)) := by
        funext x
        rw [hμd, Finset.sum_apply]
        unfold WhittakerRays.act
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_assoc]; rfl
      rw [e']
      exact h1)
    exact ⟨z, μd, Φ, κ, hAA, hκ⟩

end GeneralLinearForms.Proofs₂.TwistedInducedModel
