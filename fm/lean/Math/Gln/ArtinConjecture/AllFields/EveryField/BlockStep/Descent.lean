import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.Main
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory ArtinAllFields.CyclicPatchedModules Sh
variable (A : Type) [CommRing A] (𝒞 : Type 1) [Category.{0} 𝒞] [Preadditive 𝒞] (r : ℕ)

structure Fam where
  (E B W X : 𝒞 ⥤ CyclicPatchedModules.Cx A)
  [aE : E.Additive] [aB : B.Additive] [aW : W.Additive] [aX : X.Additive]
  (incl : B ⟶ W) (proj : W ⟶ X) (zB : B ⟶ B) (zW : W ⟶ W) (zX : X ⟶ X)
  z_incl : zB ≫ incl = incl ≫ zW
  z_proj : zW ≫ proj = proj ≫ zX
  above : ∀ Φ ∈ [E, B, W, X], ∀ V, ∀ i > 0, Subsingleton ((Φ.obj V).X i)
  (ϖ : A) (g : ℤ) (t : Fin r → A)
  small : ∀ a, ϖ ∣ t a
  φ : ∀ V, Finset (Fin r) → Mat (B.obj V) (E.obj V)
  kos : ∀ V, IsKos g t (φ V)
  φ_nat : ∀ V V' (f : V ⟶ V') J i j y, φ V' J i j (((B.map f).f i).hom y) = ((E.map f).f j).hom (φ V J i j y)
  ε : ∀ V, Finset (Fin r) → DegreewiseAddEnd (E.obj V)
  ε_nat : ∀ V V' (f : V ⟶ V') J i v, ε V' J i (((E.map f).f i).hom v) = ((E.map f).f i).hom (ε V J i v)
  epsilon_isChain_linear : ∀ V J, (ε V J).IsChainEndomorphism ∧ (ε V J).Lin ϖ
  ε_kos : ∀ V J a i v, ε V J i (t a • v) = t a • ε V (insert a J) i v
attribute [instance] Fam.aE Fam.aB Fam.aW Fam.aX

namespace Fam
variable {A 𝒞 r} (Y : Fam A 𝒞 r)

abbrev obj (V : 𝒞) : BoundarySequence A := ⟨Y.E.obj V, Y.B.obj V, Y.W.obj V, Y.X.obj V, Y.incl.app V, Y.proj.app V⟩
abbrev all := [Y.E, Y.B, Y.W, Y.X]

structure Reduces (V V' : 𝒞) : Prop where
  split : IsSplit (Y.incl.app V) (Y.proj.app V)
  map : ∃ f : V ⟶ V', ∀ Φ ∈ Y.all, ∀ i, Function.Surjective ((Φ.map f).f i).hom ∧ ∀ v, ((Φ.map f).f i).hom v = 0 → ∃ w, v = Y.ϖ • w

theorem nilOn {𝒬 : Set 𝒞} (split : ∀ V ∈ 𝒬, IsSplit (Y.incl.app V) (Y.proj.app V))
    (res : ∀ V ∈ 𝒬, ∃ V'' ∈ 𝒬, ∃ V' ∈ 𝒬, ∃ (a : V'' ⟶ V') (b : V' ⟶ V), (∀ Φ ∈ Y.all, IsSplit (Φ.map a) (Φ.map b)) ∧
      ∃ V₀, Y.Reduces V₀ V' ∧ (Y.obj V₀).Cut (.span {Y.ϖ}) Y.g (Y.zB.app V₀) (Y.zX.app V₀) (Y.φ V₀) (Y.ε V₀))
    {π : CochainComplex 𝒞 ℤ} {b} (within : Within b π) (mem : ∀ k, ∃ V ∈ 𝒬, Y.Reduces (π.X k) V) (flat : ∀ Φ ∈ Y.all, ∀ k i, IsSMulRegular ((Φ.obj (π.X k)).X i) Y.ϖ) :
    NilOn (.span {Y.ϖ}) ((totMap Y.proj).app π) ((totMap Y.zX).app π) ∧ (Y.ε = 0 → NilOn (.span {Y.ϖ}) (𝟙 _) ((totMap Y.zX).app π)) := by
  exact (ArtinAllFieldsProofs.KoszulConeDescent.main { E := Y.E, B := Y.B, W := Y.W, X := Y.X, incl := Y.incl, proj := Y.proj, zB := Y.zB, zW := Y.zW, zX := Y.zX, ϖ := Y.ϖ, g := Y.g, t := Y.t, φ := Y.φ, ε := Y.ε }
    ⟨Y.z_incl, Y.z_proj, Y.above, Y.small, Y.kos, Y.φ_nat, Y.ε_nat, Y.epsilon_isChain_linear, Y.ε_kos⟩
    (fun V hV => by
      obtain ⟨V'', h'', V', h', a, b, hs, V₀, hr, cut⟩ := res V hV
      exact ⟨V'', h'', V', h', a, b, hs, V₀, ⟨hr.split, hr.map⟩, cut⟩)
    within (fun k => by obtain ⟨V, hV, hr⟩ := mem k; exact ⟨V, hV, hr.split, hr.map⟩) flat)

end Fam

end ArtinAllFields.EF.BlockStep₂
