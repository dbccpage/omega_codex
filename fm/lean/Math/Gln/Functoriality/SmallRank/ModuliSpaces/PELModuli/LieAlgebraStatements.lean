import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Ctx ProjectiveModelSetting)
open AbS
attribute [instance] Ctx.fk Ctx.nk Ctx.nz Ctx.fΩ Ctx.ac Ctx.cz
namespace Ctx
open _root_.UnitaryShimuraModels.Ctx
export _root_.UnitaryShimuraModels.Ctx (D M k s Ω)
variable (c : Ctx)
end Ctx
def LieScal {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (j : D.I)
    (p : InfiniteLevelPoint₃ D s) (φ : Hom p.X p.X) (μ : Ω) : Prop :=
  ∃ (d : p.X.Lie) (Da Dφ : Module.End Ω d.V), Lie.IsDifferentialOf d d (End.h (p.i D.α)) Da ∧ Lie.IsDifferentialOf d d φ Dφ ∧
    ∀ v, Da v = s (D.τ j D.α) • v → Dφ v = μ • v
attribute [instance] ProjectiveModelSetting.cr ProjectiveModelSetting.dom ProjectiveModelSetting.dvr ProjectiveModelSetting.loc
namespace ShC
open _root_.UnitaryShimuraModels.ProjectiveModelSetting
variable {c : Ctx} (h : ProjectiveModelSetting c)
end ShC
end SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Coc Hasse IsOrderLinearHom FinitePlace₂ IsTangentBaseChange evalAt spm)
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
def InfiniteLevelPoint₃.IsInfiniteLevelBaseChange {Ω Ω' : Type} [Field Ω] [Field Ω'] {s : 𝓞 k →+* Ω} {s' : 𝓞 k →+* Ω'} (σ : Ω →+* Ω') (p : InfiniteLevelPoint₃ D s)
    (p' : InfiniteLevelPoint₃ D s') : Prop := ∃ g : p'.X.A ⟶ p.X.A, p.toPObj.IsPolarisedBaseChange₂ σ p'.toPObj g ∧
  ∀ y, (p'.μ.η y).1 ≫ g = spm σ ≫ (p.μ.η y).1
def TowerPointCalculus : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω Ω' : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] [Field Ω'] [IsAlgClosed Ω'] [CharZero Ω'] (s : 𝓞 k →+* Ω) (s' : 𝓞 k →+* Ω') (σ : Ω →+* Ω'),
  σ.comp s = s' → IsUnit (s D.dis) →
  (∀ p : InfiniteLevelPoint₃ D s, ∃ p' : InfiniteLevelPoint₃ D s', InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p') ∧
  (∀ (p q : InfiniteLevelPoint₃ D s) (p' q' : InfiniteLevelPoint₃ D s') δ, InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p' → InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ q q' → (Rel δ p q ↔ Rel δ p' q')) ∧
  (∀ (p : InfiniteLevelPoint₃ D s) (p' p'' : InfiniteLevelPoint₃ D s'), InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p' → InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p'' → Rel 1 p' p'') ∧
  (∀ (i : Lev D) (p : InfiniteLevelPoint₃ D s) (p' : InfiniteLevelPoint₃ D s') (u : NaiveModuliObject₃ i Ω) (u' : NaiveModuliObject₃ i Ω') (g : u'.X.A ⟶ u.X.A),
    InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p' → u.IsNaiveObjectBaseChange₃ σ u' g → IsImageAtLevel₃ i p u → IsImageAtLevel₃ i p' u') ∧
  ∀ (p : InfiniteLevelPoint₃ D s) (p' : InfiniteLevelPoint₃ D s') (δ : D.G) (m : ℕ) (φ : Hom p.X p.X) (φ' : Hom p'.X p'.X) (μ : Ω) (μ' : Ω'),
    InfiniteLevelPoint₃.IsInfiniteLevelBaseChange σ p p' → (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y)) →
    (∀ y, Hom.app φ' _ (p'.μ.η (δ • y)) = p'.μ.η (m • y)) → (j : D.I) → LieScal j p φ μ → LieScal j p' φ' μ' → μ' = σ μ
structure HodgeBundleFrameData₂ {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (ω : Coc S.X) : Type 1 where
  str : ∀ a, R →+* Γ(S.X, ω.U a)
  u : ∀ a, NaiveModuliObject₃ i Γ(S.X, ω.U a)
  hu : ∀ a, (ω.aff a).fromSpec ≫ S.c = S.pt (str a) (u a)
  d : ∀ a, (u a).X.Lie
  f : ∀ a, Module.Basis (Fin D.g) Γ(S.X, ω.U a) (d a).V
  chg : ∀ a a' (T : Type) [CommRing T] (φ : Γ(S.X, ω.U a) →+* T) (φ' : Γ(S.X, ω.U a') →+* T) (v : NaiveModuliObject₃ i T)
    (e : v.X.Lie) (g : v.X.A ⟶ (u a).X.A) (g' : v.X.A ⟶ (u a').X.A) (b b' : Fin D.g → e.V)
    (h : ⊤ ≤ (spm φ ≫ (ω.aff a).fromSpec) ⁻¹ᵁ (ω.U a ⊓ ω.U a')),
    (u a).IsNaiveObjectBaseChange₃ φ v g → (u a').IsNaiveObjectBaseChange₃ φ' v g' → spm φ ≫ (ω.aff a).fromSpec = spm φ' ≫ (ω.aff a').fromSpec →
    IsTangentBaseChange φ (d a) e g (f a) b → IsTangentBaseChange φ' (d a') e g' (f a') b' →
    ∃ m : Matrix (Fin D.g) (Fin D.g) T, (∀ j, b j = ∑ l, m j l • b' l) ∧
      m.det = evalAt _ _ h (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a'))
def HodgeBundleExists₃ : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀), Function.Injective s₀ → i.Ok s₀ →
  ∃ ω : Coc S.X, Nonempty (HodgeBundleFrameData₂ S ω)
def ShField : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (K K' : Type) [Field K]
  [CharZero K] [Field K'] (σ : K →+* K') (s₀ : 𝓞 k →+* K) (S : Sh i s₀), Function.Injective s₀ →
  ∃ (S' : Sh i (σ.comp s₀)) (jM : S'.M ⟶ S.M) (j : S'.X ⟶ S.X), IsPullback j S'.f S.f (spm σ) ∧
    j ≫ S.c = S'.c ≫ jM ∧ (∀ (T : Type) [CommRing T] (s : K' →+* T) (u : NaiveModuliObject₃ i T),
      S'.pt s u ≫ jM = S.pt (s.comp σ) u) ∧
    ∀ n : ℕ, (∀ Z ∈ irreducibleComponents S'.X, (n : WithBot ℕ∞) ≤ topologicalKrullDim Z) →
      ∀ Z ∈ irreducibleComponents S.X, (n : WithBot ℕ∞) ≤ topologicalKrullDim Z
end SG

end
end
end MiddleDegreeVanishing
