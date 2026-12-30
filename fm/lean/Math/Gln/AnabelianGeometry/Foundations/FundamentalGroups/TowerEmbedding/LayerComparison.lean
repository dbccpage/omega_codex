import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.DescentGaloisCoreVariant
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.ResidueFieldMap
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.AdjoinAutomorphismExtensionality
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.ValuationSubringLemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V IntermediateField

theorem layer_reduction_comparison {F AA L E Eb Mb : Type} [Field F] [Field AA] [Field L] [Field E] [Field Eb]
    [Field Mb] [Algebra F AA] [Algebra L F] [Algebra L E] [FiniteDimensional L E] [Algebra L Eb]
    [Algebra L Mb] [Normal L Eb] (G : ValuationSubring F) (hGL : ∀ a : L, algebraMap L F a ∈ G)
    (E' K : IntermediateField F AA) [FiniteDimensional F E'] [IsGalois F E']
    [FiniteDimensional F (adjoin F ((E' : Set AA) ∪ K))]
    [IsGalois F (adjoin F ((E' : Set AA) ∪ K))]
    (BE : ValuationSubring E') (resE : BE →+* Eb) (hEs : Function.Surjective resE)
    (hE0 : ∀ b : BE, resE b = 0 ↔ BE.valuation (b : E') < 1)
    (hEu : ∀ B : ValuationSubring E', B.comap (algebraMap F E') = G → B = BE)
    (hEL : ∀ a : L, ∃ h : algebraMap F E' (algebraMap L F a) ∈ BE, resE ⟨_, h⟩ = algebraMap L Eb a)
    (φE : (E' ≃ₐ[F] E') ≃* (Eb ≃ₐ[L] Eb))
    (hφE : ∀ (σ : E' ≃ₐ[F] E') (b : BE), ∃ h : σ b ∈ BE, resE ⟨σ b, h⟩ = φE σ (resE b))
    (BM : ValuationSubring (adjoin F ((E' : Set AA) ∪ K))) (resM : BM →+* Mb)
    (hM0 : ∀ b : BM, resM b = 0 ↔ BM.valuation (b : adjoin F ((E' : Set AA) ∪ K)) < 1)
    (hMc : BM.comap (algebraMap F _) = G)
    (hML : ∀ a : L, ∃ h : algebraMap F (adjoin F ((E' : Set AA) ∪ K)) (algebraMap L F a) ∈ BM,
      resM ⟨_, h⟩ = algebraMap L Mb a)
    (φM : (adjoin F ((E' : Set AA) ∪ K) ≃ₐ[F] adjoin F ((E' : Set AA) ∪ K)) ≃* (Mb ≃ₐ[L] Mb))
    (hφM : ∀ (σ : adjoin F ((E' : Set AA) ∪ K) ≃ₐ[F] adjoin F ((E' : Set AA) ∪ K)) (b : BM),
      ∃ h : σ b ∈ BM, resM ⟨σ b, h⟩ = φM σ (resM b))
    (ιE : E →+* AA) (hιE : ∀ a : L, ιE (algebraMap L E a) = algebraMap F AA (algebraMap L F a))
    (hK : K = adjoin F (Set.range ιE)) (j : Eb →ₐ[L] E) : E' ≤ K := by
  let M : IntermediateField F AA := adjoin F ((E' : Set AA) ∪ K)
  have hE'M : E' ≤ M := fun x hx => subset_adjoin F _ (Or.inl hx)
  have hKM : K ≤ M := fun x hx => subset_adjoin F _ (Or.inr hx)
  let _ : Algebra E' M := (inclusion hE'M).toRingHom.toAlgebra
  have : IsScalarTower F E' M :=
    IsScalarTower.of_algebraMap_eq (fun x => ((inclusion hE'M).commutes x).symm)
  let Km : IntermediateField F M := (inclusion hKM).fieldRange
  have hgen : ∀ σ : M ≃ₐ[F] M, (∀ x ∈ Km, σ x = x) →
      (∀ a : E', σ (algebraMap E' M a) = algebraMap E' M a) → σ = 1 := by
    intro σ hσK hσE
    refine adjoin_algEquiv_eq_one_of_fixes _ σ ?_
    rintro x (hx | hx)
    · exact hσE ⟨x, hx⟩
    · exact hσK _ ⟨⟨x, hx⟩, rfl⟩
  have hBEeq : BM.comap (algebraMap E' M) = BE := by
    apply hEu
    ext x
    simp only [ValuationSubring.mem_comap]
    show algebraMap E' M (algebraMap F E' x) ∈ BM ↔ x ∈ G
    rw [← IsScalarTower.algebraMap_apply, ← hMc]
    rfl
  have hBE' : ∀ a : E', a ∈ BE ↔ algebraMap E' M a ∈ BM := fun a => by rw [← hBEeq]; rfl
  have hval : ∀ x : E', BE.valuation x < 1 ↔ BM.valuation (algebraMap E' M x) < 1 := by
    intro x
    rw [valuation_lt_one_iff_eq_zero_or_mem_and_inv_not_mem, valuation_lt_one_iff_eq_zero_or_mem_and_inv_not_mem, hBE', hBE', map_inv₀, map_eq_zero]
  obtain ⟨ε0, hε0⟩ := exists_residueField_hom_compatible BE BM hBE' resE hEs hE0 resM hM0 hval
  have hεc : ∀ a : L, ε0 (algebraMap L Eb a) = algebraMap L Mb a := by
    intro a
    obtain ⟨h, he⟩ := hEL a
    obtain ⟨h2, h2e⟩ := hML a
    rw [← he, hε0, ← h2e]
    rfl
  let εa : Eb →ₐ[L] Mb := { ε0 with commutes' := hεc }
  have hιK : ∀ e, ιE e ∈ K := fun e => by rw [hK]; exact subset_adjoin F _ ⟨e, rfl⟩
  let ιM : E →+* M := ιE.codRestrict M (fun e => hKM (hιK e))
  have hιM : ∀ a : L, ιM (algebraMap L E a) = ((algebraMap F M).comp (algebraMap L F)) a :=
    fun a => Subtype.ext (hιE a)
  have hg : ∀ a : L, ((algebraMap F M).comp (algebraMap L F)) a ∈ BM := by
    intro a
    have : algebraMap L F a ∈ BM.comap (algebraMap F M) := by rw [hMc]; exact hGL a
    exact this
  have hmemE : ∀ e, ιM e ∈ BM := fun e =>
    map_mem_valuationSubring_of_isIntegral BM _ hg ιM hιM e (IsIntegral.of_finite L e)
  let κ0 : E →+* Mb := resM.comp (ιM.codRestrict BM.toSubring hmemE)
  have hκc : ∀ a : L, κ0 (algebraMap L E a) = algebraMap L Mb a := by
    intro a
    obtain ⟨h2, h2e⟩ := hML a
    show resM ⟨ιM (algebraMap L E a), _⟩ = _
    rw [← h2e]
    congr 1
    exact Subtype.ext (hιM a)
  let κ : E →ₐ[L] Mb := { κ0 with commutes' := hκc }
  have hcover : ∀ (a : E') (ha : algebraMap E' M a ∈ BM),
      ∃ x ∈ Km, ∃ hx : x ∈ BM, resM ⟨x, hx⟩ = resM ⟨_, ha⟩ := by
    intro a ha
    have hb := (hBE' a).2 ha
    obtain ⟨e, he⟩ := exists_algHom_apply_eq_of_normal εa κ j (resE ⟨a, hb⟩)
    refine ⟨ιM e, ⟨⟨ιE e, hιK e⟩, rfl⟩, hmemE e, ?_⟩
    calc resM ⟨ιM e, hmemE e⟩ = κ e := rfl
      _ = εa (resE ⟨a, hb⟩) := he
      _ = resM ⟨_, ha⟩ := hε0 ⟨a, hb⟩
  have hKtop := galoisDescent_core_equivariant (Fb := L) Km hgen BM resM hM0 φM hφM BE resE hEs hE0 φE hφE
    hBE' hcover
  intro x hx
  have : (⟨x, hE'M hx⟩ : M) ∈ Km := by rw [hKtop]; trivial
  obtain ⟨y, hy⟩ := this
  have hyx : (y : AA) = x := congrArg Subtype.val hy
  rw [← hyx]; exact y.2

end G
end PadicSections
