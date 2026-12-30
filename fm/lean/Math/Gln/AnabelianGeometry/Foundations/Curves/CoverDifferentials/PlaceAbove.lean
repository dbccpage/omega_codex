import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverDifferentials.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ExistsPlaceOver

theorem exOver (hMp0 : FunctionFieldMapProperties) (p : ℕ) {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p k k Ω) (C C₁ : Cv k Ω) (hC : C.IsCurveModel) (hC₁ : C₁.IsCurveModel) {G : Type} [Group G] [Fintype G]
    (j : C.F →ₐ[Ω] C₁.F) (ρ : G →* (C₁.F ≃ₐ[Ω] C₁.F)) (hcov : Cov C C₁ j ρ) (V : C.CurvePlace₂) :
    ∃ W : C₁.CurvePlace₂, W.1.comap (j : C.F →+* C₁.F) = V.1 := by
  have : IsAlgClosed Ω := hU.2.2.1
  letI : Algebra C.F C₁.F := (j : C.F →+* C₁.F).toAlgebra
  have hfin : FiniteDimensional C.F C₁.F := (hMp0 p k k Ω hp hU C C₁ hC hC₁ j hcov.1).1
  have : IsScalarTower Ω C.F C₁.F := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  letI : MulSemiringAction G C₁.F := MulSemiringAction.compHom C₁.F ρ
  have hmem : ∀ x : C₁.F, x ∈ FixedPoints.subfield G C₁.F ↔ ∀ g : G, ρ g x = x := fun x => Iff.rfl
  let φ : C.F →+* FixedPoints.subfield G C₁.F :=
    (j : C.F →+* C₁.F).codRestrict (FixedPoints.subfield G C₁.F)
      (fun x => (hmem _).2 ((hcov.2.2.2.2 _).1 ⟨x, rfl⟩))
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b hab => (j : C.F →+* C₁.F).injective (congrArg Subtype.val hab), fun s => ?_⟩
    obtain ⟨x, hx⟩ := (hcov.2.2.2.2 s.1).2 ((hmem _).1 s.2)
    exact ⟨x, Subtype.ext hx⟩
  let e₁ : FixedPoints.subfield G C₁.F ≃+* C.F := (RingEquiv.ofBijective φ hφ).symm
  have he : (algebraMap C.F C₁.F).comp (e₁ : FixedPoints.subfield G C₁.F →+* C.F) =
      (RingEquiv.refl C₁.F : C₁.F →+* C₁.F).comp (algebraMap (FixedPoints.subfield G C₁.F) C₁.F) := by
    ext s
    have h1 : φ (e₁ s) = s := (RingEquiv.ofBijective φ hφ).apply_symm_apply s
    exact congrArg Subtype.val h1
  have hsep : Algebra.IsSeparable C.F C₁.F := Algebra.IsSeparable.of_equiv_equiv e₁ (RingEquiv.refl C₁.F) he
  obtain ⟨-, hFI⟩ := PadicSections.G.fundamentalIdentityRamification_holds Ω C.F C₁.F hC.1 hfin hsep
  obtain ⟨S, e, hS, -, hsum⟩ := hFI V
  have hpos : 0 < Module.finrank C.F C₁.F := Module.finrank_pos
  obtain ⟨W, hW⟩ : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.sum_empty] at hsum
    omega
  exact ⟨W, (hS W).1 hW⟩

end ExistsPlaceOver

end PadicSections.G.Mv
