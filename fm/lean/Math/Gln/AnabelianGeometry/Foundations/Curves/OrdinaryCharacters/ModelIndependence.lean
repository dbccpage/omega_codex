import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.OneModelReduction
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.CartierInjectivity
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.DerivativeChainRule
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.KummerClassPower
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.ClassInvariance

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.DivisorTransportEquiv PadicSections.G.DivisorClassMap PadicSections.G.KummerTransportInverse PadicSections.G.DerivationChainRule₂ PadicSections.G.CartierInjectivityTransport
  PadicSections.G.KummerPowerTwist

theorem divisorMap_eq_self_of_id {k F : Type} [Field k] [Field F] [Algebra k F] (e : F ≃+* F) (σ : k ≃+* k)
    (he : ∀ c, e (algebraMap k F c) = algebraMap k F (σ c)) (hid : ∀ x, e x = x) (D : HDiv k F) :
    dm e σ he D = D := by
  ext W
  rw [divisorMap_apply]
  congr 1
  apply Subtype.ext
  rw [placeEquiv_symm_val]
  ext x
  have : e.symm x = x := by rw [RingEquiv.symm_apply_eq, hid]
  simp [ValuationSubring.mem_comap, hid]

theorem cartier_injOn_iff_of_models (hEx2 : CurveMapExistence) (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (p : ℕ) [Fact p.Prime]
    {k Ω Fk : Type} [Field k] [Field Ω] [Algebra k Ω] [CharP k p] (hU : IsUniversalDomain p k k Ω)
    [Field Fk] [Algebra k Fk] (M M₁ : CurveModelData k Ω Fk) (hM : M.ok) (hM₁ : M₁.ok) (Δ : CoordinateDerivation₂ M.C) (Δ₁ : CoordinateDerivation₂ M₁.C)
    (D : HDiv k Fk) :
    Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • M.md D) : Set M.C.F) ↔
      Set.InjOn (Δ₁.CartierOperator p) (Δ₁.FormsWithBoundedPoles (p • M₁.md D) : Set M₁.C.F) := by
  have hp : p.Prime := Fact.out
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  haveI : CharP M.C.F p := charP_of_injective_algebraMap (algebraMap Ω M.C.F).injective p
  haveI : CharP M₁.C.F p := charP_of_injective_algebraMap (algebraMap Ω M₁.C.F).injective p
  obtain ⟨hF, hC, hL⟩ := hM
  obtain ⟨hF₁, hC₁, hL₁⟩ := hM₁
  obtain ⟨J, hJ, -, -, -, hbij⟩ := hEx2 p k Ω hp hU M.C M₁.C hC.1 hC₁.1 M.C.g M₁.C.g Fk Fk hF hF₁
    M.j M.e M₁.j M₁.e hL hL₁ (AlgHom.id k Fk)
  have hJj : (J : M.C.F →+* M₁.C.F).comp M.j = M₁.j.comp ((AlgHom.id k Fk : Fk →ₐ[k] Fk) : Fk →+* Fk) :=
    (hJ J).2 rfl
  have hb : Function.Bijective J := hbij Function.bijective_id
  let Θ : M.C.F ≃+* M₁.C.F := RingEquiv.ofBijective (J : M.C.F →+* M₁.C.F) hb
  have hΘa : ∀ ω, Θ (algebraMap Ω M.C.F ω) = algebraMap Ω M₁.C.F ((RingEquiv.refl Ω) ω) :=
    fun ω => J.commutes ω
  have hΘj : ∀ x, Θ (M.j x) = M₁.j ((RingEquiv.refl Fk).symm x) := fun x => by
    have := congrArg (fun φ : Fk →+* M₁.C.F => φ x) hJj
    show J (M.j x) = M₁.j x
    simpa using this
  have hE : ∀ c, (RingEquiv.refl Fk) (algebraMap k Fk c) = algebraMap k Fk ((RingEquiv.refl k) c) :=
    fun c => rfl
  obtain ⟨H1, H2, -⟩ := hDe2 p k k Ω hp hU M₁.C hC₁.1 Δ₁
  obtain ⟨-, ⟨hadd, -⟩, hker, -⟩ := hCa0 p k k Ω hp hU M.C hC.1 Δ
  obtain ⟨-, ⟨hadd₁, -⟩, hker₁, -⟩ := hCa0 p k k Ω hp hU M₁.C hC₁.1 Δ₁
  have hn := hne p Θ Δ Δ₁ H1
  have hr := hdr p Θ Δ Δ₁ H2 hn
  rw [orT Θ _ hΘa Δ Δ₁ _ hn hr p hadd hker hadd₁ hker₁, divisorMap_nsmul,
    divisorMap_md_eq_md_divisorMap _ _ hE M M₁ _ Θ hΘa hΘj hL hL₁, divisorMap_eq_self_of_id _ _ _ (fun x => rfl)]

end PadicSections.G.Mv

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem injOnDependsOnlyOnClass_of (hEx2 : CurveMapExistence) (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hB1 : B1) : InjOnDependsOnlyOnClass := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg Ω _ _ _ _ hU hU' Fk _ _ hF hg hMo M M' Δ Δ' D D' hM hM' hcl hI
  have hp : p.Prime := Fact.out
  haveI : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  have h1 := (cartier_injOn_iff_of_models hEx2 hDe2 hCa0 p hU' M M' hM hM' Δ Δ' D).mp hI
  have hmul := (hCa0 p k k Ω hp hU' M'.C hM'.2.1.1 Δ').2.1.2.1
  exact cartier_injOn_of_class_eq hB1 p hp hU' M' hM' Δ' hmul D D' hcl h1

end PadicSections.G.Mv
