import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.LevelImages
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def ExistsQuotientBijection : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ (l : ℕ) (W : ℕ → AddSubgroup T.M),
    l.Prime → l ≠ p → (∀ m ≥ 1, IsStableMaximalIsotropic T (l ^ (2 * m)) (W m)) →
    ∃ m₀ ≥ 1, ∀ a : ℕ, ∃ m ≥ a, ∃ e : T.M ⧸ W m₀ ≃ T.M ⧸ W m, e 0 = 0 ∧
      (∀ X Y : T.M, e (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y →
        (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) →
          e (QuotientAddGroup.mk (σ • X)) = QuotientAddGroup.mk (σ • Y)) ∧
        ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) →
          e (QuotientAddGroup.mk (T.red s X)) = QuotientAddGroup.mk (T.red s Y)) ∧
      ∀ τ : Ω, Transcendental k τ → ∀ X Y : T.M,
        e (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y →
        (IsAlgebraicOverSimpleExtension k T τ X ↔ IsAlgebraicOverSimpleExtension k T τ Y) ∧
          (IsAlgebraicOverSimpleExtension k T τ X → ((l ^ (2 * m₀) : ℕ) : ℚ) * ht k T τ X = ((l ^ (2 * m) : ℕ) : ℚ) * ht k T τ Y)

def QuotientBijectionAdditive : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l m₀ m : ℕ) (W₀ W : AddSubgroup T.M), l.Prime → l ≠ p → 1 ≤ m₀ → 1 ≤ m →
    IsStableMaximalIsotropic T (l ^ (2 * m₀)) W₀ → IsStableMaximalIsotropic T (l ^ (2 * m)) W → ∀ e : T.M ⧸ W₀ ≃ T.M ⧸ W, e 0 = 0 →
    (∀ X Y : T.M, e (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y →
      (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) →
        e (QuotientAddGroup.mk (σ • X)) = QuotientAddGroup.mk (σ • Y)) ∧
      ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) →
        e (QuotientAddGroup.mk (T.red s X)) = QuotientAddGroup.mk (T.red s Y)) →
    ∀ x y, e (x + y) = e x + e y

def QuotientBijectionAdjoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (ν₀ ν : ℕ) (W₀ W : AddSubgroup T.M), T.Λ ≤ W₀ → T.Λ ≤ W → W₀ ≤ T.TorsionPreimageSubgroup ν₀ → W ≤ T.TorsionPreimageSubgroup ν →
    ∀ ū : T.M ⧸ W₀ ≃+ T.M ⧸ W,
    (∀ X Y : T.M, ū (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y →
      (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) →
        ū (QuotientAddGroup.mk (σ • X)) = QuotientAddGroup.mk (σ • Y)) ∧
      ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) →
        ū (QuotientAddGroup.mk (T.red s X)) = QuotientAddGroup.mk (T.red s Y)) →
    (∀ τ : Ω, Transcendental k τ → ∀ X Y : T.M,
      ū (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y →
      (IsAlgebraicOverSimpleExtension k T τ X ↔ IsAlgebraicOverSimpleExtension k T τ Y) ∧ (IsAlgebraicOverSimpleExtension k T τ X → (ν₀ : ℚ) * ht k T τ X = (ν : ℚ) * ht k T τ Y)) →
    ∀ u u' : ThetaQuotientGroup T →+ ThetaQuotientGroup T,
      (∀ X Y : T.M, ū (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y →
        u (cl T X) = cl T (ν • Y) ∧ u' (cl T Y) = cl T (ν₀ • X)) → IsHeightPairingAdjoint k u u'

theorem lattice_le_of_isStableMaximalIsotropic {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hS2 : S2) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) {W : AddSubgroup T.M}
    (hW : IsStableMaximalIsotropic T (l ^ (2 * m)) W) : T.Λ ≤ W := by
  have hpn : ¬ p ∣ l ^ (2 * m) := fun hd =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hd)).symm
  have h2 := (hS2 p K k Ω hp hU h T hT (l ^ (2 * m)) hpn).2.1
  intro A hA
  rw [hW.1 A]
  refine ⟨?_, fun B hB => ?_⟩
  · show l ^ (2 * m) • A ∈ T.Λ
    exact T.Λ.nsmul_mem hA _
  · exact (h2 B A (((hW.1 B).1 hB).1) hA).2

theorem infinitelyManyLevelsIsomorphic_of_quotientBijection (hS2 : S2) (hCls : ExistsQuotientBijection) (hAdd : QuotientBijectionAdditive) (hAd : QuotientBijectionAdjoint) : InfinitelyManyLevelsIsomorphic := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hKf l W hl hlp hW
  obtain ⟨m₀, hm₀, hcl⟩ := hCls p K k Ω hp hU h T hT hKf l W hl hlp hW
  refine ⟨m₀, hm₀, fun a => ?_⟩
  obtain ⟨m, hma, e, he0, hcomp, hht⟩ := hcl (max a 1)
  have hm : 1 ≤ m := le_trans (le_max_right _ _) hma
  have hadd := hAdd p K k Ω hp hU h T hT l m₀ m (W m₀) (W m) hl hlp hm₀ hm (hW m₀ hm₀) (hW m hm)
    e he0 hcomp
  let ū : T.M ⧸ W m₀ ≃+ T.M ⧸ W m := AddEquiv.mk' e hadd
  have hΛW : ∀ m', 1 ≤ m' → T.Λ ≤ W m' := fun m' hm' => lattice_le_of_isStableMaximalIsotropic hS2 hp hU hT hl hlp (hW m' hm')
  have hWT : ∀ m', 1 ≤ m' → W m' ≤ T.TorsionPreimageSubgroup (l ^ (2 * m')) := fun m' hm' A hA =>
    (((hW m' hm').1 A).1 hA).1
  let sm : ℕ → (T.M →+ T.M) := fun ν =>
    { toFun := fun x => ν • x, map_zero' := smul_zero _, map_add' := fun x y => smul_add _ x y }
  let π₀ : ThetaQuotientGroup T →+ T.M ⧸ W m₀ :=
    QuotientAddGroup.map T.Λ (W m₀) (AddMonoidHom.id _) (fun x hx => hΛW m₀ hm₀ hx)
  let π : ThetaQuotientGroup T →+ T.M ⧸ W m :=
    QuotientAddGroup.map T.Λ (W m) (AddMonoidHom.id _) (fun x hx => hΛW m hm hx)
  let μ₀ : T.M ⧸ W m₀ →+ ThetaQuotientGroup T :=
    QuotientAddGroup.map (W m₀) T.Λ (sm (l ^ (2 * m₀))) (fun x hx => hWT m₀ hm₀ hx)
  let μ : T.M ⧸ W m →+ ThetaQuotientGroup T :=
    QuotientAddGroup.map (W m) T.Λ (sm (l ^ (2 * m))) (fun x hx => hWT m hm hx)
  refine ⟨m, le_trans (le_max_left _ _) hma, ū, μ.comp (ū.toAddMonoidHom.comp π₀),
    μ₀.comp (ū.symm.toAddMonoidHom.comp π), ?_, ?_⟩
  · refine hAd p K k Ω hp hU h T hT (l ^ (2 * m₀)) (l ^ (2 * m)) (W m₀) (W m) (hΛW m₀ hm₀)
      (hΛW m hm) (hWT m₀ hm₀) (hWT m hm) ū hcomp hht _ _ ?_
    intro X Y hXY
    have hs : ū.symm (QuotientAddGroup.mk Y) = QuotientAddGroup.mk X :=
      ū.symm_apply_eq.2 hXY.symm
    constructor
    · show μ (ū (QuotientAddGroup.mk X)) = _
      rw [hXY]
      rfl
    · show μ₀ (ū.symm (QuotientAddGroup.mk Y)) = _
      rw [hs]
      rfl
  · intro X Y hXY
    have hs : ū.symm (QuotientAddGroup.mk Y) = QuotientAddGroup.mk X :=
      ū.symm_apply_eq.2 hXY.symm
    constructor
    · show μ (ū (QuotientAddGroup.mk X)) = _
      rw [hXY]
      rfl
    · show μ₀ (ū.symm (QuotientAddGroup.mk Y)) = _
      rw [hs]
      rfl

end PadicSections.G.ZarhinThetaJacobians
