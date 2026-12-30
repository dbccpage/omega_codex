import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGalois.Fam.EmbeddingPlaces
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open LocalCorrespondence (lf)

def EmbPlace : Prop := ∀ (K L : Fld) [NumberField K] [NumberField L] (h : K ≤ L),
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  ∀ (v : RamanujanSelberg.Pl K) (j : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v j →
    ∃ w : RamanujanSelberg.Pl L, w.under (𝓞 K) = v ∧ ∃ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over ∧ RegularReciprocity.St.Over w (e.b.toRingHom.comp j)

def FrobCyc : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ), 0 < n → Nat.Coprime n x.q →
  (∃ φ : x.Kb ≃ₐ[x.K] x.Kb, ∀ ζ : x.Kb, ζ ^ n = 1 → φ ζ = ζ ^ x.q) ∧
  ∀ α : x.Kb ≃ₐ[x.K] x.Kb, ∃ k : ℕ, ∀ ζ : x.Kb, ζ ^ n = 1 → α ζ = ζ ^ (x.q ^ k)

def WDense : Prop := ∀ (x : LocalCorrespondence.LF) (α : x.Kb ≃ₐ[x.K] x.Kb) (S : Finset x.Kb), ∃ u : x.W, ∀ z ∈ S, u.1.1 z = α z

def N_join : Prop := EmbPlace → WDense → ArtinGalois.Fam.LocalInductionOfCharacter.LocalEmbeddingAtPlaceAbove
end ArtinGalois.Fam.EmbeddingPlaces
