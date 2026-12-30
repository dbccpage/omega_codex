import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.TwistedCharacterData.Statement

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K]

structure KummerDatumOverConstants (p l : ℕ) (D : HE.Datum K) (io : D.Om → HE.Cl K) where
  k0 : Subfield D.Om
  k0_eq : ∀ x : D.Om, x ∈ k0 ↔ x ∈ HE.algebraicConstants p D
  k : Subfield (HE.Cl K)
  k_eq : ∀ y : HE.Cl K, y ∈ k ↔ y ∈ HE.kSet (K := K) p
  k0_closed : ∀ x : D.Om, IsIntegral k0 x → x ∈ k0
  k0_infinite : Infinite k0
  k_closed : ∀ y : HE.Cl K, IsIntegral k y → y ∈ k
  io' : k0 →+* k
  io'_eq : ∀ c : k0, ((io' c : k) : HE.Cl K) = io c
  DD : Type
  [gDD : AddCommGroup DD]
  TorsionFree₂ : ∀ (n : ℕ) (d : DD), n ≠ 0 → n • d = 0 → d = 0
  ka : D.Omˣ →* Multiplicative DD
  br : (HE.Cl K)ˣ →* Multiplicative DD
  kernelCondition : ∀ y : (HE.Cl K)ˣ, br y = 1 ↔ (y : HE.Cl K) ∈ k
  kummerMap_const : ∀ x : D.Omˣ, (x : D.Om) ∈ HE.algebraicConstants p D → ka x = 1
  kummerClass_zero_iff : ∀ (m : ℕ) (x : D.Omˣ), (x : D.Om) ∈ D.Omm m →
    (HE.KummerClassVanishes p l D m x ↔ ka x = 1)
  sDD : HE.GK K → Multiplicative DD →* Multiplicative DD
  kummerMap_equivariant : ∀ (s : HE.GK K) (x : D.Omˣ),
    ka (Units.map (MulSemiringAction.toRingHom (HE.GK K) D.Om s).toMonoidHom x) = sDD s (ka x)
  compatibility₄ : ∀ (s : HE.GK K) (y : (HE.Cl K)ˣ),
    br (Units.map s.toAlgHom.toRingHom.toMonoidHom y) = sDD s (br y)

attribute [instance] KummerDatumOverConstants.gDD

namespace KummerDatumOverConstants

variable {p l : ℕ} {D : HE.Datum K} {io : D.Om → HE.Cl K}

def toFree (d : KummerDatumOverConstants p l D io) (ka' : D.Omˣ →* Multiplicative d.DD) : FreeP2Datum where
  Om := D.Om
  A := HE.Cl K
  k0 := d.k0
  k := d.k
  k0_closed := d.k0_closed
  k0_infinite := d.k0_infinite
  k_closed := d.k_closed
  io := d.io'
  DD := d.DD
  AddGroupTorsionFree := d.TorsionFree₂
  ka := ka'
  br := d.br
  kernelCondition := d.kernelCondition

end KummerDatumOverConstants

def DegenerateOfKummerVanishing : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    (∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t) → HE.DegreeCondition p l D

def ExistsKummerDatumNormalisation : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    (∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t ∨ HE.GOut p l D io ch t) →
    ∀ m₀, ∀ t₀ ∈ D.Omm m₀, t₀ ∉ HE.algebraicConstants p D → HE.GOut p l D io ch t₀ →
    ∃ (d : KummerDatumOverConstants p l D io) (φ : Multiplicative d.DD →* Multiplicative d.DD), Function.Injective φ ∧
      (∀ s x, φ (d.sDD s x) = d.sDD s (φ x)) ∧
      ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.GOut p l D io ch t →
        t ∈ (d.toFree (φ.comp d.ka)).GG

def KummerVanishingOffNondegenerate : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    (∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t ∨ HE.GOut p l D io ch t) →
    ∀ d : KummerDatumOverConstants p l D io, ∀ φ : Multiplicative d.DD →* Multiplicative d.DD,
      Function.Injective φ →
      (∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.GOut p l D io ch t →
        t ∈ (d.toFree (φ.comp d.ka)).GG) →
      ∀ z w : D.Omˣ, (z : D.Om) ∉ (d.toFree (φ.comp d.ka)).GG → φ (d.ka z) ≠ 1 →
        (w : D.Om) = z - 1 → φ (d.ka w) = 1 ∨ φ (d.ka w) = φ (d.ka z)

def PlaceOfValuesAndRing : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ d : KummerDatumOverConstants p l D io, ∀ φ : Multiplicative d.DD →* Multiplicative d.DD,
      Function.Injective φ → (∀ s x, φ (d.sDD s x) = d.sDD s (φ x)) →
      ∀ (si₀ : d.k ≃+* d.k) (g : D.Om → HE.Cl K),
        (∀ u ∈ (d.toFree (φ.comp d.ka)).GG, (d.toFree (φ.comp d.ka)).HasTwistedCharacterValue u (g u) si₀) →
        (∀ u ∈ (d.toFree (φ.comp d.ka)).GG, ∀ y si, (d.toFree (φ.comp d.ka)).HasTwistedCharacterValue u y si →
          y = g u ∧ ∀ c : d.k0, si (d.io' c) = si₀ (d.io' c)) →
        ∀ (RR : ValuationSubring D.Om) (pi : RR →+* HE.Cl K), (∀ x : RR, pi x ≠ 0 → IsUnit x) →
          (∀ x : RR, ∃ y ∈ (d.toFree (φ.comp d.ka)).GG, ∃ y' ∈ (d.toFree (φ.comp d.ka)).GG,
            (x : D.Om) = y - y') →
          (∀ u ∈ (d.toFree (φ.comp d.ka)).GG, ∃ hu : u ∈ RR, pi ⟨u, hu⟩ = g u) →
          HE.HasStableValuationRing D

theorem kummerDatum_block_of_parts (hPb : DegenerateOfKummerVanishing) (hPc : ExistsKummerDatumNormalisation) (hPp0 : KummerVanishingOffNondegenerate)
    (hPd : PlaceOfValuesAndRing) (hP2 : FreeP2) (hP3 : FreeP3) : BlockP := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo hCG
  by_cases hex : ∃ m, ∃ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D ∧ HE.GOut p l D io ch t
  · obtain ⟨m₀, t₀, ht₀, hk₀, hg₀⟩ := hex
    obtain ⟨d, φ, hφi, hφs, hGG⟩ := hPc p l hp hl hpl ka K hK D hR io ch hKo hCG m₀ t₀ ht₀ hk₀ hg₀
    have hHyp : (d.toFree (φ.comp d.ka)).Hyp :=
      ⟨⟨t₀, hGG m₀ t₀ ht₀ hk₀ hg₀⟩,
        hPp0 p l hp hl hpl ka K hK D hR io ch hKo hCG d φ hφi hGG⟩
    obtain ⟨si₀, g, hg₁, hg₂, _, _, _, hP⟩ := hP2 _ hHyp
    obtain ⟨RR, pi, hloc, hdiff, hgg, _⟩ := hP3 _ hP
    exact Or.inl (hPd p l hp hl hpl ka K hK D hR io ch hKo d φ hφi hφs si₀ g hg₁ hg₂ RR pi
      hloc hdiff hgg)
  · refine Or.inr (hPb p l hp hl hpl ka K hK D hR io ch hKo fun m t ht hk => ?_)
    rcases hCG m t ht hk with h | h
    · exact h
    · exact absurd ⟨m, t, ht, hk, h⟩ hex

end G
end PadicSections
