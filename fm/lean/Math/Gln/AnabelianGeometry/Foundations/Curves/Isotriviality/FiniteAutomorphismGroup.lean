import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.AscentStatements
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements
import Gln.AnabelianGeometry.Foundations.Curves.TowerLevels.LevelStatements

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B PadicSections.G.ThetaVarieties

def FiniteAutomorphismsCharP : Prop :=
  ∀ (p : ℕ) (k E : Type) [Field k] [Field E] [Algebra k E] [CharP k p], p.Prime → IsAlgClosed k →
    IsFunField k E → ∀ g : ℕ, IsGenus k E g → 2 ≤ g → Finite (E ≃ₐ[k] E)

theorem isGenus_unique₆ {k E : Type} [Field k] [Field E] [Algebra k E] {a b : ℤ}
    (ha : IsGenus k E a) (hb : IsGenus k E b) : a = b := by
  obtain ⟨D, hD⟩ := ha.2
  obtain ⟨D', hD'⟩ := hb.2
  have h1 := (hb.1 D).2
  have h2 := (ha.1 D').2
  omega

theorem finiteAutomorphismsCharP_of (hAuF : AuF) (hOm : UniversalDomainExists) (hMdE : MdE) (hGnB : GnB) (hJac : Jac)
    (hEx2 : CurveMapExistence) : FiniteAutomorphismsCharP := by
  intro p k E _ _ _ _ hp hk hE g hg hg2
  have : Fact p.Prime := ⟨hp⟩
  have : IsAlgClosed k := hk
  obtain ⟨Ω, _, _, _, _, -, hUm⟩ := hOm p k k
  obtain ⟨M, hM⟩ := hMdE p k Ω hp hUm E hE g hg (by omega)
  have hgC : (M.C.g : ℤ) = g := isGenus_unique₆ (hGnB p k Ω hp hUm E M hM) hg
  have hC2 : 2 ≤ M.C.g := by omega
  have hfin : (RationalAutomorphisms k M.C).Finite := hAuF p k k Ω hp hUm M.C hM.2.1 hJac hC2
  have hMd0 : M.C.IsCurveModel := hM.2.1.1
  have hLk := hM.2.2
  have hex : ∀ γ : E ≃ₐ[k] E, ∃ J : M.C.F →ₐ[Ω] M.C.F,
      (J : M.C.F →+* M.C.F).comp M.j = M.j.comp (γ.toAlgHom : E →+* E) ∧ Function.Bijective J := by
    intro γ
    obtain ⟨J, huniq, -, -, -, hbij⟩ := hEx2 p k Ω hp hUm M.C M.C hMd0 hMd0 M.C.g M.C.g E E hE hE
      M.j M.e M.j M.e hLk hLk γ.toAlgHom
    exact ⟨J, (huniq J).2 rfl, hbij γ.bijective⟩
  choose J hJc hJb using hex
  have hJapp : ∀ γ x, J γ (M.j x) = M.j (γ x) := fun γ x =>
    congrArg (fun φ : E →+* M.C.F => φ x) (hJc γ)
  have hrange : M.C.FunctionSubfieldOver (k0 k k Ω) = M.j.fieldRange := hLk.2.2.1
  have hmem : ∀ γ : E ≃ₐ[k] E, AlgEquiv.ofBijective (J γ) (hJb γ) ∈ RationalAutomorphisms k M.C := by
    intro γ f
    rw [hrange, AlgEquiv.ofBijective_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨γ x, (hJapp γ x).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨γ.symm y, (hJb γ).1 ?_⟩
      rw [hJapp, AlgEquiv.apply_symm_apply, hy]
  let ψ : (E ≃ₐ[k] E) → RationalAutomorphisms k M.C := fun γ => ⟨_, hmem γ⟩
  have hψ : Function.Injective ψ := by
    intro γ δ h
    have h' : ∀ z, J γ z = J δ z := fun z => congrArg (fun φ : RationalAutomorphisms k M.C => (φ : M.C.F ≃ₐ[Ω] M.C.F) z) h
    ext x
    apply M.j.injective
    rw [← hJapp, ← hJapp, h']
  have : Finite (RationalAutomorphisms k M.C) := hfin.to_subtype
  exact Finite.of_injective ψ hψ

end PadicSections.G.Mv
