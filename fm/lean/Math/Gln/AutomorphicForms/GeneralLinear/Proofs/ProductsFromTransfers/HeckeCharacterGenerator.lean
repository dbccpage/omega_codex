import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.UnramifiedHeckeCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate nonZeroDivisors

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterGenerator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem exists_gen {K : Type} [Field K] [NumberField K] (v : Pl K) :
    ∃ π : 𝓞 K, v.asIdeal ^ classNumber K = Ideal.span {π} := by
  have hv : v.asIdeal ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have hp : (v.asIdeal ^ classNumber K).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hv _)]
    have : ClassGroup.mk0 ⟨v.asIdeal, hv⟩ ^ classNumber K = 1 := by
      rw [classNumber]; exact pow_card_eq_one
    rwa [← map_pow, SubmonoidClass.mk_pow] at this
  obtain ⟨π, hπ⟩ := hp.principal
  exact ⟨π, hπ⟩

theorem main : WeakTransferTowers.NormGeneratesPrimePower → UnramifiedCharacterNormCompatibility := by
  intro hN k K _ _ _ _ _ n t n' t' κ κ' hy hV hV'
  refine ⟨classNumber K, classNumber_pos K, fun w => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_gen w
  have hρ0 : (ρ : K) ≠ 0 := by
    intro h0
    have h1 : ρ = 0 := by exact_mod_cast h0
    rw [h1, Set.singleton_zero, Ideal.span_zero] at hρ
    exact w.ne_bot (pow_eq_zero_iff (classNumber_pos K).ne' |>.1 hρ)
  obtain ⟨ν, hν, hs⟩ := hN k K w ρ _ hρ
  have e1 := hV' w ρ _ hρ.symm
  have e2 := hV _ ν _ hs
  rw [hy _ hρ0, ← hν] at e1
  have hA : archimedeanTypeCharacter n t (mixedEmbedding k (ν : k)) ≠ 0 := fun h => by simp [h] at e2
  have : characterBaseChange K κ w ^ classNumber K = κ (w.under (𝓞 k)) ^ (w.asIdeal.inertiaDeg (𝓞 k) * classNumber K) := by
    unfold characterBaseChange; rw [pow_mul]
  rw [this]
  exact mul_right_cancel₀ hA (e1.trans e2.symm)

end GeneralLinearForms.Proofs₂.HeckeCharacterGenerator
