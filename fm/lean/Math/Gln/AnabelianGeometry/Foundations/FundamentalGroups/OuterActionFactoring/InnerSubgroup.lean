import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.InnerModuloOpen
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FaithfulAction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

section
variable (hgen : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
  (io : twT k L A l S →+* ExtendedTower k L A F AA l S)
  (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
  (U : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) [hUn : U.Normal]
  (hUs : ∀ σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S),
      Continuous σ → ∀ g ∈ U, σ g ∈ U)

def ConjModuloSubgroup : Subgroup (A ≃ₐ[L] A) where
  carrier := {si | ActsByConjModulo io U si}
  one_mem' := actsByConjModulo_one hgen io hio U
  mul_mem' := fun h1 h2 => actsByConjModulo_mul hgen io hio U hUs h1 h2
  inv_mem' := fun h => actsByConjModulo_inv hgen io hio U h

theorem conjModuloSubgroup_normal (hex : ∀ si : A ≃ₐ[L] A, ∃ τ : RingAut (ExtendedTower k L A F AA l S),
      IsTowerLift io si τ) : (ConjModuloSubgroup hgen io hio U hUs).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨τ0, hτ0⟩ := hex g
  exact actsByConjModulo_conj hgen io hio U hUs hn τ0 hτ0

theorem conjModuloSubgroup_open (hV : ∃ V : Subgroup (A ≃ₐ[L] A), IsOpen (V : Set (A ≃ₐ[L] A)) ∧ ∀ si ∈ V,
      ∃ τ, IsTowerLift io si τ ∧ ∀ g g', twIsConj τ g g' → g' * g⁻¹ ∈ U) :
    IsOpen (ConjModuloSubgroup hgen io hio U hUs : Set (A ≃ₐ[L] A)) := by
  obtain ⟨V, hVo, hVs⟩ := hV
  refine Subgroup.isOpen_mono (fun si hsi => ?_) hVo
  obtain ⟨τ, hτ, hτU⟩ := hVs si hsi
  exact ⟨τ, hτ, 1, (EmbeddingFixingSubgroup io).one_mem, fun g g' hgg => by simpa using hτU g g' hgg⟩

theorem conjModuloSubgroup_pow (hl : l.Prime) (hAut : AutPrimePowerOrderOnFiniteQuotients l)
    (hproL : CgProL l (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)))
    (hUo : IsOpen (U : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))))
    (hex : ∀ si : A ≃ₐ[L] A, ∃ τ : RingAut (ExtendedTower k L A F AA l S), IsTowerLift io si τ)
    (hfr : ∀ (si : A ≃ₐ[L] A) (τ : RingAut (ExtendedTower k L A F AA l S)), IsTowerLift io si τ →
      ∀ χ : CgChar l (⊤ : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))),
      ∀ g g' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), twIsConj (τ ^ l) g g' →
        χ.1 ⟨g', Subgroup.mem_top _⟩ = χ.1 ⟨g, Subgroup.mem_top _⟩)
    (si : A ≃ₐ[L] A) : ∃ a : ℕ, si ^ (l ^ a) ∈ ConjModuloSubgroup hgen io hio U hUs := by
  have := isIntegral_extendedTower k L A F AA l S
  have := compactSpace_towerGaloisGroup k L A F AA l S
  have := totallyDisconnectedSpace_twDe k L A F AA l S
  obtain ⟨τ, hτ⟩ := hex si
  have hρ : IsTowerLift io (si ^ l) (τ ^ l) := isTowerLift_pow io hτ l
  have hk := keepsBaseField_of_isTowerLift hgen io hio _ _ hρ
  let σ := GaloisConjMulEquiv (τ ^ l : RingAut _) hk
  have hσc : Continuous σ := galoisConjMulEquiv_cont _ hk
  have hχ : ∀ χ : CgChar l (⊤ : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))),
      ∀ g : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S),
      χ.1 ⟨σ g, Subgroup.mem_top _⟩ = χ.1 ⟨g, Subgroup.mem_top _⟩ :=
    fun χ g => hfr si τ hτ χ g (σ g) (fun x => rfl)
  obtain ⟨a, ha⟩ := hAut _ hl hproL σ hσc hχ U hUn hUo (fun g hg => hUs σ hσc g hg)
  refine ⟨a + 1, ?_⟩
  rw [pow_succ', pow_mul]
  refine ⟨(τ ^ l) ^ (l ^ a), isTowerLift_pow io hρ _, 1, (EmbeddingFixingSubgroup io).one_mem, fun g g' hgg => ?_⟩
  have hg' : g' = σ^[l ^ a] g := by
    rw [← galoisConjMulEquiv_pow]
    exact AlgEquiv.ext fun x => hgg x
  have hw := ha g
  rw [hg']
  simp only [one_mul, inv_one, mul_one]
  have : σ^[l ^ a] g * g⁻¹ = g * ((σ^[l ^ a] g)⁻¹ * g)⁻¹ * g⁻¹ := by group
  rw [this]
  exact hUn.conj_mem _ (U.inv_mem hw) g
end

end G
end PadicSections
