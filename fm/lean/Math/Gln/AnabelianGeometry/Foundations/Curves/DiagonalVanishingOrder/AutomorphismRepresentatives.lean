import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.DifferenceVanishes

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition PadicSections.G.ThetaVarieties.GenericPairOverField

theorem exists_automorphism_representatives (hS2 : S2) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (hJ : Jac) {C : Cv K Ω} (hC : C.IsCurveModelWithThetaCharacteristic) (hNH : IsNonHyperellipticGenusGeThree C) (S : Sf T C C) (hΔ : S.Δ₁ = S.Δ₂)
    (hπ : S.π₂ = -S.π₁) (hS : S.IsAdmissible₂ k p) (hO : SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂) (hF : Find C T S.π₁ S.π₂)
    (x : S.X) [Fintype (T.TorsionQuotient S.m)] :
    ∃ (Hs : Finset (T.TorsionQuotient S.m)) (σf : T.TorsionQuotient S.m → (Ω ≃ₐ[K] Ω)),
      (∀ q ∈ Hs, (∀ a ∈ S.E₀ (k0 K k Ω), σf q a = a) ∧
        σf q • S.rep x - S.rep x - TorsionRepresentativeCharSum.rep T S.m q ∈ T.Λ) ∧
      (∀ τ : Ω ≃ₐ[K] Ω, (∀ a ∈ S.E₀ (k0 K k Ω), τ a = a) → ∀ y ∈ S.E (k0 K k Ω) x,
        ∑ q ∈ Hs, τ (σf q y) = ∑ q ∈ Hs, σf q y) ∧
      (0 ∈ Hs) ∧ (∀ q ∈ Hs, σf q • S.rep x - S.rep x ∈ T.Λ → q = 0) ∧
      (∀ y ∈ S.E (k0 K k Ω) x, σf 0 y = y) := by
  have hpm : ¬ p ∣ S.m := hS.2.2.2.2.1
  have c0 := c0_of p K k Ω hp hU
  set X := S.rep x
  have hkE : k0 K k Ω ≤ S.E₀ (k0 K k Ω) := fun c hc =>
    le_sup_left (b := C.ptF (k0 K k Ω) S.P₂) (IntermediateField.subset_adjoin K _ (Or.inl hc))
  have hmv : ∀ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ S.E₀ (k0 K k Ω), σ a = a) → σ • X - X ∈ T.TorsionPreimageSubgroup S.m := fun σ hσ =>
    galoisMovesByTorsionPoint_holds p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x σ hσ
  have hfixT : ∀ τ : Ω ≃ₐ[K] Ω, (∀ a ∈ S.E₀ (k0 K k Ω), τ a = a) → ∀ Z ∈ T.TorsionPreimageSubgroup S.m, τ • Z - Z ∈ T.Λ := by
    intro τ hτ Z hZ
    have hfl := PadicSections.G.PointFieldGenericSum.tors_le hT hpm hZ (k0 K k Ω) c0.1.1
    exact hT.o5e Z τ fun a ha => hτ a (hkE (hfl ha))
  set P : T.TorsionQuotient S.m → Prop := fun q => ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ S.E₀ (k0 K k Ω), σ a = a) ∧
    σ • X - X - TorsionRepresentativeCharSum.rep T S.m q ∈ T.Λ with hPd
  set Hs := Finset.univ.filter P
  have hσf : ∀ q ∈ Hs, P q := fun q hq => (Finset.mem_filter.1 hq).2
  set σf : T.TorsionQuotient S.m → (Ω ≃ₐ[K] Ω) := fun q => if hq : P q then Classical.choose hq else 1 with hσfd
  have hσf1 : ∀ q ∈ Hs, (∀ a ∈ S.E₀ (k0 K k Ω), σf q a = a) ∧ σf q • X - X - TorsionRepresentativeCharSum.rep T S.m q ∈ T.Λ := by
    intro q hq
    have hP := hσf q hq
    simp only [hσfd, dif_pos hP]
    exact Classical.choose_spec hP
  have hcls : ∀ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ S.E₀ (k0 K k Ω), σ a = a) →
      ∃ q ∈ Hs, σ • X - X - TorsionRepresentativeCharSum.rep T S.m q ∈ T.Λ := by
    intro σ hσ
    obtain ⟨q, hq⟩ := TorsionRepresentativeCharSum.exists_rep T S.m _ (hmv σ hσ)
    exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, σ, hσ, hq⟩, hq⟩
  have hcomp : ∀ σ τ : Ω ≃ₐ[K] Ω, (∀ a ∈ S.E₀ (k0 K k Ω), σ a = a) → (∀ a ∈ S.E₀ (k0 K k Ω), τ a = a) →
      (τ * σ) • X - X = τ • (σ • X - X) + (τ • X - X) := by
    intro σ τ _ _; rw [mul_smul, smul_sub]; abel
  have hadd : ∀ q ∈ Hs, ∀ q' ∈ Hs, q + q' ∈ Hs := by
    intro q hq q' hq'
    obtain ⟨h1, e1⟩ := hσf1 q hq
    obtain ⟨h2, e2⟩ := hσf1 q' hq'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, σf q' * σf q, fun a ha => by
      rw [AlgEquiv.mul_apply, h1 a ha, h2 a ha], ?_⟩
    rw [hcomp _ _ h1 h2]
    have f1 := hfixT _ h2 _ (hmv _ h1)
    have ra := TorsionRepresentativeCharSum.rep_add T S.m q q'
    have : σf q' • (σf q • X - X) + (σf q' • X - X) - TorsionRepresentativeCharSum.rep T S.m (q + q') =
        (σf q' • (σf q • X - X) - (σf q • X - X)) + (σf q • X - X - TorsionRepresentativeCharSum.rep T S.m q) +
          (σf q' • X - X - TorsionRepresentativeCharSum.rep T S.m q') -
          (TorsionRepresentativeCharSum.rep T S.m (q + q') - (TorsionRepresentativeCharSum.rep T S.m q + TorsionRepresentativeCharSum.rep T S.m q')) := by abel
    rw [this]
    exact T.Λ.sub_mem (T.Λ.add_mem (T.Λ.add_mem f1 e1) e2) ra
  have hagree : ∀ τ : Ω ≃ₐ[K] Ω, (∀ a ∈ S.E₀ (k0 K k Ω), τ a = a) → ∀ qτ ∈ Hs,
      τ • X - X - TorsionRepresentativeCharSum.rep T S.m qτ ∈ T.Λ → ∀ q ∈ Hs, ∀ y ∈ S.E (k0 K k Ω) x,
        τ (σf q y) = σf (q + qτ) y := by
    intro τ hτ qτ hqτ eτ q hq y hy
    obtain ⟨h1, e1⟩ := hσf1 q hq
    obtain ⟨h3, e3⟩ := hσf1 (q + qτ) (hadd q hq qτ hqτ)
    have hτσ : ∀ a ∈ S.E₀ (k0 K k Ω), (τ * σf q) a = a := fun a ha => by
      rw [AlgEquiv.mul_apply, h1 a ha, hτ a ha]
    have := aut_eq_on_extension_of_sub_mem_lattice hT S x (τ * σf q) (σf (q + qτ)) hτσ h3 ?_ y hy
    · rw [← this]; rfl
    rw [hcomp _ _ h1 hτ]
    have f1 := hfixT _ hτ _ (hmv _ h1)
    have ra := TorsionRepresentativeCharSum.rep_add T S.m q qτ
    have : τ • (σf q • X - X) + (τ • X - X) - (σf (q + qτ) • X - X) =
        (τ • (σf q • X - X) - (σf q • X - X)) + (σf q • X - X - TorsionRepresentativeCharSum.rep T S.m q) +
          (τ • X - X - TorsionRepresentativeCharSum.rep T S.m qτ) -
          (TorsionRepresentativeCharSum.rep T S.m (q + qτ) - (TorsionRepresentativeCharSum.rep T S.m q + TorsionRepresentativeCharSum.rep T S.m qτ)) -
          (σf (q + qτ) • X - X - TorsionRepresentativeCharSum.rep T S.m (q + qτ)) := by abel
    rw [this]
    exact T.Λ.sub_mem (T.Λ.sub_mem (T.Λ.add_mem (T.Λ.add_mem f1 e1) eτ) ra) e3
  have h0 : (0 : T.TorsionQuotient S.m) ∈ Hs := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a _ => rfl, ?_⟩
    have hr := TorsionRepresentativeCharSum.rep_add T S.m 0 0
    simp only [add_zero] at hr
    have h2 : TorsionRepresentativeCharSum.rep T S.m 0 ∈ T.Λ := by
      have := T.Λ.neg_mem hr
      rwa [show -(TorsionRepresentativeCharSum.rep T S.m 0 - (TorsionRepresentativeCharSum.rep T S.m 0 + TorsionRepresentativeCharSum.rep T S.m 0)) =
        TorsionRepresentativeCharSum.rep T S.m 0 by abel] at this
    rw [one_smul, sub_self, zero_sub]; exact T.Λ.neg_mem h2
  refine ⟨Hs, σf, hσf1, ?_, h0, ?_, ?_⟩
  · intro τ hτ y hy
    obtain ⟨qτ, hqτ, eτ⟩ := hcls τ hτ
    rw [Finset.sum_congr rfl fun q hq => hagree τ hτ qτ hqτ eτ q hq y hy]
    have hneg := TorsionCharacterSum.neg_mem Hs hadd h0 hqτ
    exact Finset.sum_nbij' (· + qτ) (· - qτ) (fun a ha => hadd a ha qτ hqτ)
      (fun a ha => by rw [sub_eq_add_neg]; exact hadd a ha _ hneg) (fun a _ => add_sub_cancel_right a qτ)
      (fun a _ => sub_add_cancel a qτ) (fun a _ => rfl)
  · intro q hq hΛ
    obtain ⟨-, e1⟩ := hσf1 q hq
    have hrq : TorsionRepresentativeCharSum.rep T S.m q ∈ T.Λ := by
      have := T.Λ.sub_mem hΛ e1; rwa [sub_sub_cancel] at this
    have : (QuotientAddGroup.mk (Quotient.out q) : T.TorsionQuotient S.m) = q := QuotientAddGroup.out_eq' q
    rw [← this, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact hrq
  · intro y hy
    obtain ⟨h1, e1⟩ := hσf1 0 h0
    have hr := TorsionRepresentativeCharSum.rep_add T S.m 0 0
    simp only [add_zero] at hr
    have h2 : TorsionRepresentativeCharSum.rep T S.m 0 ∈ T.Λ := by
      have := T.Λ.neg_mem hr
      rwa [show -(TorsionRepresentativeCharSum.rep T S.m 0 - (TorsionRepresentativeCharSum.rep T S.m 0 + TorsionRepresentativeCharSum.rep T S.m 0)) =
        TorsionRepresentativeCharSum.rep T S.m 0 by abel] at this
    have := aut_eq_on_extension_of_sub_mem_lattice hT S x (σf 0) 1 h1 (fun a _ => rfl) (by
      rw [one_smul, sub_self, sub_zero]
      have := T.Λ.add_mem e1 h2; rwa [sub_add_cancel] at this) y hy
    rw [this]; rfl

end PadicSections.G
