import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ThetaMeasures.EfAuto.CharacteristicZeroChains
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule
open ArtinSoluble ArtinSoluble.L

theorem lift_toAlg {B A C I : Type} [CommRing B] [CommRing A] [CommRing C] (φ : B →+* A) (ψ : A →+* C)
    (θ : I → A) (T : FreeAlgebra B I) :
    ψ (@FreeAlgebra.lift A I _ A _ _ θ (@toAlg B A I _ _ φ.toAlgebra T)) =
      @FreeAlgebra.lift B I _ C _ (ψ.comp φ).toAlgebra (fun i => ψ (θ i)) T := by
  let := φ.toAlgebra
  let : Algebra B C := (ψ.comp φ).toAlgebra
  induction T using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply B A (FreeAlgebra A I), AlgHom.commutes]
    rfl
  | grade1 i => simp [toAlg]
  | mul a c ha hc => rw [map_mul, map_mul, map_mul, ha, hc, map_mul]
  | add a c ha hc => rw [map_add, map_add, map_add, ha, hc, map_add]

theorem step2J_holds : Step2J := by
  intro hValid hBC hKill hNullBC hSmooth hOneLevelDataStatement hPatch hShrink hW3 p _ D 𝔫 S ι x hY E B b xP hbij hxP
  refine hShrink p D 𝔫 S E B b xP ι x hxP ?_
  intro J hJ hJc W₀ hfree hfin Wc wc hwc halg Ws ws hws n
  have := B.fd
  have hq0 : (p : B) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hqm : (p : B) ∈ IsLocalRing.maximalIdeal B := (IsLocalRing.mem_maximalIdeal _).2 B.p_nonunit
  have : IsDiscreteValuationRing B :=
    { toIsPrincipalIdealRing := IsPrincipalIdealRing.of_surjective (algebraMap (IntegerSubring₂ E) B) hbij.2
      toIsLocalRing := inferInstance
      not_a_field' := fun h => hq0 (Ideal.mem_bot.1 (h ▸ hqm)) }
  have hbf : Function.Injective b.f := by
    intro a₁ a₂ h
    obtain ⟨c₁, rfl⟩ := hbij.2 a₁
    obtain ⟨c₂, rfl⟩ := hbij.2 a₂
    rw [b.lin, b.lin] at h
    rw [Subtype.ext h]
  have hφ : Function.Injective ((ι : PadicAlgCl p →+* ℂ).comp b.f) := ι.injective.comp hbf
  obtain ⟨hfreeY, hdB, hdegB, eC, heC⟩ :=
    hBC p D 𝔫 S B ℂ ((ι : PadicAlgCl p →+* ℂ).comp b.f) J hJ W₀ Wc wc hwc hfree hfin
  have hvB := hValid p D.N (UnderlyingNumberField 𝔫) 𝔫.X B (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) J hJ W₀
  have hvC := hValid p D.N (UnderlyingNumberField 𝔫) 𝔫.X ℂ (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) J hJ Wc
  have hlev : ArtinAllFields.Cx.IsLev p (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) := ⟨ArtinAllFields.Cx.Lc.finite_wild p (UnderlyingNumberField 𝔫), le_rfl⟩
  obtain ⟨Tc, hTc0, hTc⟩ := hY (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) J Wc (fun _ => Iff.rfl) hJ halg (-n)
  have := hfin
  obtain ⟨T, m, hT0, hTnull⟩ := hKill B ℂ ((ι : PadicAlgCl p →+* ℂ).comp b.f) hφ (p : B) hq0 hqm (FixedTameHeckeIndex S)
    (fun i => ι (θx S x i)) _ _ hvB.isDifferentialGraded₂ hvC.isDifferentialGraded₂ hfreeY eC (heckeR 𝔫 S B J W₀) (heckeR 𝔫 S ℂ J Wc) heC hdB hdegB (-n)
    (fun n' _ => hW3 p D.N (UnderlyingNumberField 𝔫) 𝔫.X B (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) hlev J hJ hJc W₀ n') ⟨Tc, hTc0, hTc⟩
  let := b.f.toAlgebra
  refine ⟨toAlg B (PadicAlgCl p) (FixedTameHeckeIndex S) T, fun h => hT0 ?_, ?_⟩
  · have key : ι (FreeAlgebra.lift (PadicAlgCl p) (θx S x) (toAlg B (PadicAlgCl p) (FixedTameHeckeIndex S) T)) =
        @FreeAlgebra.lift B (FixedTameHeckeIndex S) _ ℂ _ ((ι : PadicAlgCl p →+* ℂ).comp b.f).toAlgebra (fun i => ι (θx S x i)) T :=
      lift_toAlg b.f (ι : PadicAlgCl p →+* ℂ) (θx S x) T
    rw [← key, h, map_zero]
  · refine hPatch p D 𝔫 S E B b xP hxP J Ws T m n fun j => ?_
    obtain ⟨-, -, -, ej, hej⟩ :=
      hBC p D 𝔫 S B (Sh.TruncatedStageRing B j) (algebraMap B (Sh.TruncatedStageRing B j)) J hJ W₀ (Ws j) (ws j) (hws j) hfree hfin
    have hvj := hValid p D.N (UnderlyingNumberField 𝔫) 𝔫.X (Sh.TruncatedStageRing B j) (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) J hJ (Ws j)
    have h1 := hNullBC B (Sh.TruncatedStageRing B j) (FixedTameHeckeIndex S) _ _ hvB.isDifferentialGraded₂ hvj.isDifferentialGraded₂ ej _ _ hej hdegB _ (-n) hTnull
    have hsm := hSmooth p D 𝔫 ι E B b hbij J hJ W₀ hfree hfin Wc wc hwc halg j (Ws j) (ws j) (hws j)
    have hfinj : Module.Finite (Sh.TruncatedStageRing B j) (Ws j) := by
      obtain ⟨κ, b₁, b₂, -⟩ := hws j
      have : Finite κ := Module.Finite.finite_basis b₁
      exact Module.Finite.of_basis b₂
    have h2 := hOneLevelDataStatement p D 𝔫 S (Sh.TruncatedStageRing B j) J hJ (Ws j) hsm hfinj _ (-n) h1
    rwa [neg_neg] at h2

end ThetaMeasures.EfAuto.CharacteristicZeroChains
