import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.Defs

noncomputable section

namespace PadicSections
namespace G

open B

section Grp

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def towerPlaceComap (Wp : towerPlace k L A l S) (γ : towerGaloisGroup₂ k L A l S) : towerPlace k L A l S :=
  ⟨Wp.1.comap γ.toRingEquiv.toRingHom, by
    intro h
    apply Wp.2.1
    rw [eq_top_iff]
    intro x _
    have hx : γ.symm x ∈ Wp.1.comap γ.toRingEquiv.toRingHom := by rw [h]; trivial
    rw [ValuationSubring.mem_comap] at hx
    change γ (γ.symm x) ∈ Wp.1 at hx
    rwa [AlgEquiv.apply_symm_apply] at hx, fun c => by
    rw [ValuationSubring.mem_comap]
    change γ _ ∈ Wp.1
    rw [AlgEquiv.commutes]
    exact Wp.2.2 c⟩

theorem towerPlaceComap_mem (Wp : towerPlace k L A l S) (γ : towerGaloisGroup₂ k L A l S) (x) :
    x ∈ (towerPlaceComap Wp γ).1 ↔ γ x ∈ Wp.1 := Iff.rfl

theorem towerPlaceComap_below (Wp : towerPlace k L A l S) (γ : towerGaloisGroup₂ k L A l S) :
    (towerPlaceComap Wp γ).1.comap (algebraMap L (twT k L A l S)) =
      Wp.1.comap (algebraMap L (twT k L A l S)) := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, towerPlaceComap_mem,
    AlgEquiv.commutes]

end Grp


section Main

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {W : ValuationSubring (twT k₁ L A l (Set.range S))}

theorem reduction_mk_congr (a b : twT k₁ L A l (Set.range S)) (ha : a ∈ W) (hb : b ∈ W) (e : a = b) :
    grdOneRed W ⟨a, ha⟩ = grdOneRed W ⟨b, hb⟩ := by subst e; rfl

theorem residuePlaceStabilizer_le_cuspGroup (hSt : IsGaloisStableTowerValuation W) (y : ValuationSubring (AlgebraicClosure (IsLocalRing.ResidueField W)))
    (Wi : towerPlace k₁ L A l (Set.range S)) (hWi : twOverSet k₁ L (Set.range S) _ Wi.1)
    (hinf : (twStab Wi : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))).Infinite)
    (hdis : ∀ W' : towerPlace k₁ L A l (Set.range S), twOverSet k₁ L (Set.range S) _ W'.1 → Wi ≠ W' →
      twStab Wi ⊓ twStab W' = ⊥)
    (hZ : ∀ σ ∈ twStab Wi, stabilizesResiduePlace hSt σ y)
    (hab : ∀ σ τ : towerGaloisGroup₂ k₁ L A l (Set.range S), stabilizesResiduePlace hSt σ y →
      stabilizesResiduePlace hSt τ y → σ * τ = τ * σ)
    (τ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (hτ : stabilizesResiduePlace hSt τ y) : τ ∈ twStab Wi := by
  have hle : twStab Wi ≤ twStab (towerPlaceComap Wi τ) := by
    intro σ hσ x
    rw [towerPlaceComap_mem, towerPlaceComap_mem]
    have hc := hab τ σ hτ (hZ σ hσ)
    have : τ (σ x) = σ (τ x) := by
      rw [← AlgEquiv.mul_apply, hc, AlgEquiv.mul_apply]
    rw [this]
    exact hσ (τ x)
  have hov : twOverSet k₁ L (Set.range S) _ (towerPlaceComap Wi τ).1 := by
    obtain ⟨V, hV, e⟩ := hWi
    exact ⟨V, hV, by rw [towerPlaceComap_below]; exact e⟩
  have heq : Wi = towerPlaceComap Wi τ := by
    by_contra hne
    have h0 := hdis _ hov hne
    rw [inf_eq_left.mpr hle] at h0
    apply hinf
    rw [h0]
    exact Set.finite_singleton 1
  intro x
  have h : x ∈ (towerPlaceComap Wi τ).1 ↔ x ∈ Wi.1 := by rw [← heq]
  exact (towerPlaceComap_mem Wi τ x).symm.trans h

theorem residuePlaceStabilizer_conj (hSt : IsGaloisStableTowerValuation W)
    (yi yj : ValuationSubring (AlgebraicClosure (IsLocalRing.ResidueField W)))
    (γ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (hγ : residuePlaceCarriedBy hSt γ yi yj)
    (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (hσ : stabilizesResiduePlace hSt σ yj) :
    stabilizesResiduePlace hSt (γ * σ * γ⁻¹) yi := by
  intro a
  let c : W := ⟨γ⁻¹ (a : twT k₁ L A l (Set.range S)), (hSt γ⁻¹ a).2 a.2⟩
  let d : W := ⟨σ (c : twT k₁ L A l (Set.range S)), (hSt σ c).2 c.2⟩
  have e1 : grdOneRed W ⟨γ (c : twT k₁ L A l (Set.range S)), (hSt γ c).2 c.2⟩ = grdOneRed W a :=
    reduction_mk_congr _ _ _ _ (by
      show γ (γ⁻¹ (a : twT k₁ L A l (Set.range S))) = a
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
  have e3 : grdOneRed W ⟨γ (d : twT k₁ L A l (Set.range S)), (hSt γ d).2 d.2⟩ =
      grdOneRed W ⟨(γ * σ * γ⁻¹) (a : twT k₁ L A l (Set.range S)), (hSt _ a).2 a.2⟩ :=
    reduction_mk_congr _ _ _ _ (by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply])
  have h1 := hγ c
  have h2 := hσ c
  have h3 := hγ d
  rw [e1] at h1
  rw [e3] at h3
  exact h1.symm.trans (h2.trans h3)

theorem reducedCusps_injective_of_conj_of_comm (hCj : ResidueTowerPlacesConjugate) (hAb : ResiduePlaceStabilizerCommutative) :
    CuspResiduePlacesDistinct := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro y hy i j hij
  have hij' : (y i).comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))) = (y j).comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))) := hij
  obtain ⟨γ, hγ⟩ := hCj hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt (y i) (y j)
    (hy i).1 (hy i).2.1 hij'
  have hab := hAb hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt (y i) (hy i).1 (hy i).2.1
  obtain ⟨Wi, hWi, hZi⟩ := (hy i).2.2
  obtain ⟨Wj, hWj, hZj⟩ := (hy j).2.2
  have rng : ∀ (m : Fin n) (P : towerPlace k₁ L A l (Set.range S)), twOverSet k₁ L {S m} _ P.1 →
      twOverSet k₁ L (Set.range S) _ P.1 := fun m P ⟨V, hV, e⟩ =>
    ⟨V, by rw [Set.mem_singleton_iff.mp hV]; exact ⟨m, rfl⟩, e⟩
  have hc := residuePlaceStabilizer_le_cuspGroup hSt (y i) Wi (rng i Wi hWi) (hG.2.1 Wi (rng i Wi hWi))
    (fun W' h' hne => hG.2.2 Wi W' (rng i Wi hWi) h' hne) hZi hab
  have hle : twStab Wj ≤ twStab (towerPlaceComap Wi γ) := by
    intro σ hσ x
    rw [towerPlaceComap_mem, towerPlaceComap_mem]
    have h := hc _ (residuePlaceStabilizer_conj hSt (y i) (y j) γ hγ σ (hZj σ hσ)) (γ x)
    have e : (γ * σ * γ⁻¹) (γ x) = γ (σ x) := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply γ⁻¹ γ, inv_mul_cancel,
        AlgEquiv.one_apply]
    rw [e] at h
    exact h
  have hov : twOverSet k₁ L (Set.range S) _ (towerPlaceComap Wi γ).1 := by
    obtain ⟨V, hV, e⟩ := rng i Wi hWi
    exact ⟨V, hV, by rw [towerPlaceComap_below]; exact e⟩
  have heq : Wj = towerPlaceComap Wi γ := by
    by_contra hne
    have h0 := hG.2.2 Wj _ (rng j Wj hWj) hov hne
    rw [inf_eq_left.mpr hle] at h0
    apply hG.2.1 Wj (rng j Wj hWj)
    rw [h0]
    exact Set.finite_singleton 1
  obtain ⟨Vi, hVi, ei⟩ := hWi
  obtain ⟨Vj, hVj, ej⟩ := hWj
  rw [Set.mem_singleton_iff] at hVi hVj
  subst hVi hVj
  have e2 : (S i).1 = (S j).1 := by
    rw [← ei, ← ej, heq, towerPlaceComap_below]
  exact hC.2.2.1 (Subtype.ext e2)

end Main

end G
end PadicSections
