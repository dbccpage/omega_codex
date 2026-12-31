import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.LevelOfTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalModelTranslateLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation GeneralLinearForms.Proofs₂.LocalZetaLinearCombination

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem lamAct (hlamL : WhittakerFunctionalUniqueLinear) (hkcj : CongruenceSubgroupConjugate) (hljC : LocallyConstantOfHasLevel) {v : Pl k} (c : k) (t : v.adicCompletion k) (ht : t ≠ 0) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (hF : HasLevelAlong v (MonoidHom.id _) t F)
    (w : GL (Fin n) (v.adicCompletion k) → ℂ) (hw : ∀ g, IsLam v c (fun x => F (x * g)) (w g)) (s : Finset (GL (Fin n) (v.adicCompletion k))) (a : GL (Fin n) (v.adicCompletion k) → ℂ) :
    Continuous (∑ x ∈ s, a x • fun g => F (g * x)) ∧ IsLam v c (∑ x ∈ s, a x • fun g => F (g * x)) (∑ x ∈ s, a x * w x) := by
  have hc : ∀ x, Continuous fun g => F (g * x) := fun x => by
    obtain ⟨t', ht', h⟩ := exists_level_translate hkcj t ht F hF x
    exact (hljC k v n t' _ ht' h).continuous
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact continuous_zero, ⟨0, fun r _ J ν _ _ => by simp [eN]⟩⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ⟨((hc x).const_smul _).add ih.1, (hlamL k v n c _ _ (w x) _ (a x) (hc x) ih.1 (hw x)).2.1 ih.2⟩

theorem main : AdelicAnalysis.St_bas → GodementJacquet.St_nu → UnipotentSubgroupsCompact → WhittakerFunctionalExists → WhittakerFunctionalUniqueLinear → TwistedUnipotentMeanFiniteSum → LocalZetaFunction.AveragingKeepsWhittakerCoefficient → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → RecurrencesAndSeparation.CoefficientTranslationLinearity → ModelWhittakerFactorization := by
  intro _ hnu hnrE hlamE hlamL hnuF hcoN hcmp _ hlcF _ _ _ _ _ _ hkcj hljC hcoL k _ _ _ v n c χ Φ F w hc hΦc hInv ⟨hInd, ⟨t, ht, hLj⟩, hrel⟩ hw
  haveI : ProperSpace (v.adicCompletion k) := (hlcF k v).1
  have hcoA : ∀ (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) y, co c 0 (aJ v m Φ) y = m.sum fun x a => a * co c 0 Φ (y * finitePlaceEmbedding v x) := by
    intro m y
    unfold aJ
    rw [hcoL k n c 0 _ Φ hΦc, act_mapDomain_eq_linearCombination, Finsupp.linearCombination_apply]; rfl
  have hA : ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, (m.sum fun x a => a * w x) = 0 → ∀ y, gv v y = 1 → (m.sum fun x a => a * co c 0 Φ (y * finitePlaceEmbedding v x)) = 0 := by
    intro m hm y hy
    have hFm : WhittakerRays.act m F = ∑ x ∈ m.support, m x • fun g => F (g * x) := by
      funext g; unfold WhittakerRays.act; rw [Finsupp.sum, Finset.sum_apply]; rfl
    obtain ⟨hcont, hlam⟩ := lamAct hlamL hkcj hljC c t ht F hLj w hw m.support (fun x => m x)
    rw [← hFm] at hcont hlam
    have hlam0 : IsLam v c (WhittakerRays.act m F) 0 := by
      have : ∑ x ∈ m.support, m x * w x = 0 := hm
      rwa [this] at hlam
    obtain ⟨t', ht', hL'⟩ := exists_level_act hkcj t ht F hLj m
    have hInd' : Ind χ (WhittakerRays.act m F) := by
      intro y₀ τ g hy₀
      unfold WhittakerRays.act
      rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_assoc (y₀ * dg τ) g x, hInd y₀ τ (g * x) hy₀]; ring
    obtain ⟨r₀, hr₀⟩ := hlamE k v n c t' hc ht'
    obtain ⟨ℓ, h1, h2⟩ := hr₀ χ _ hInd' hL'
    have hℓ : ℓ = 0 := ((hlamL k v n c _ _ ℓ 0 0 hcont hcont ⟨r₀, h1⟩).1 hlam0)
    obtain ⟨J, hJ, hJc⟩ := (hnrE k v n).1 r₀
    obtain ⟨ν, hν⟩ := hnu (v.adicCompletion k) n J hJc
    have h0 := h2 hℓ r₀ le_rfl J ν hJ hν
    obtain ⟨e, hNP, -, he⟩ := hnuF k v n c t' J ν hc ht' (fun y hy => ((hJ y).1 hy).1) hJc hν
    rw [he _ hL'] at h0
    have h3 : WhittakerRays.act (conv e m) F = 0 := by
      have := actConv (MonoidHom.id _) e m F
      rw [mapId, mapId, mapId] at this
      rw [this]; exact h0
    have h4 : aJ v e (aJ v m Φ) = 0 := by
      have := hrel _ h3
      unfold aJ at this ⊢
      rw [← actConv]; exact this
    have hcm : Continuous (aJ v m Φ) := by
      have : aJ v m Φ = ∑ x ∈ m.support, m x • fun g => Φ (g * finitePlaceEmbedding v x) := by
        funext g; unfold aJ; rw [act_mapDomain_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]; rfl
      rw [this]
      have h8 : (∑ x ∈ m.support, m x • fun g => Φ (g * finitePlaceEmbedding v x)) = fun a => ∑ i ∈ m.support, (m i • Φ ∘ fun x => x * finitePlaceEmbedding v i) a := by
        funext a; rw [Finset.sum_apply]; rfl
      rw [h8]
      exact continuous_finset_sum _ fun x _ => (hΦc.comp (continuous_mul_const (finitePlaceEmbedding v x))).const_smul (m x)
    have hI0 : IsInvariantRationalUnipotentFromRow 0 (aJ v m Φ) := by
      intro γ g _
      unfold aJ
      rw [act_mapDomain_eq_linearCombination, act_mapDomain_eq_linearCombination]
      have : (fun x => Φ (rat γ * g * finitePlaceEmbedding v x)) = fun x => Φ (g * finitePlaceEmbedding v x) := by
        funext x
        rw [mul_assoc]
        exact hInv γ _ (fun a b h => absurd a.isLt (by omega))
      rw [this]
    have h5 := hcoN k v n c _ e hcm hI0 hNP y hy
    rw [h4] at h5
    have h6 : co c 0 (0 : G k n → ℂ) y = 0 := by
      have := congrFun (hcoL k n c 0 0 Φ hΦc) y
      have z : ∀ Θ : G k n → ℂ, WhittakerRays.act (0 : G k n →₀ ℂ) Θ = 0 := fun Θ => by funext g; simp [WhittakerRays.act]
      rw [z, z] at this
      exact this
    rw [h6, hcoA] at h5
    exact h5.symm
  have hB : ∃ κ₀ : G k n → ℂ, ∀ y, gv v y = 1 → ∀ x, co c 0 Φ (y * finitePlaceEmbedding v x) = w x * κ₀ y := by
    by_cases hw0 : ∀ x, w x = 0
    · refine ⟨0, fun y hy x => ?_⟩
      have := hA (Finsupp.single x 1) (by simp [hw0]) y hy
      simpa [hw0] using this
    · push Not at hw0
      obtain ⟨x₀, hx₀⟩ := hw0
      refine ⟨fun y => co c 0 Φ (y * finitePlaceEmbedding v x₀) / w x₀, fun y hy x => ?_⟩
      have e1 : ∀ θ : GL (Fin n) (v.adicCompletion k) → ℂ, ((Finsupp.single x 1 - Finsupp.single x₀ (w x / w x₀) : GL (Fin n) (v.adicCompletion k) →₀ ℂ).sum fun z a => a * θ z) = θ x - w x / w x₀ * θ x₀ := by
        intro θ
        rw [Finsupp.sum_sub_index (by intro z a b; ring), Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]; ring
      have := hA _ (by rw [e1]; field_simp; ring) y hy
      rw [e1] at this
      field_simp
      field_simp at this
      linear_combination this
  obtain ⟨κ₀, hκ₀⟩ := hB
  have hj : ∀ x : GL (Fin n) (v.adicCompletion k), gv v (finitePlaceEmbedding v x) = x := fun x => ((hcmp k n).jF v x).2.1
  refine ⟨fun h => κ₀ (h * finitePlaceEmbedding v (gv v h)⁻¹), fun h => ?_, fun x h => ?_⟩
  · have h1 : gv v (h * finitePlaceEmbedding v (gv v h)⁻¹) = 1 := by rw [map_mul, hj, mul_inv_cancel]
    have := hκ₀ _ h1 (gv v h)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    exact this
  · show κ₀ _ = κ₀ _
    congr 1
    rw [map_mul, hj, _root_.mul_inv_rev, map_mul, mul_assoc, ← mul_assoc (finitePlaceEmbedding v x), ← map_mul, mul_inv_cancel, map_one, one_mul]

end GeneralLinearForms.Proofs₂.LocalModelTranslateLevel
