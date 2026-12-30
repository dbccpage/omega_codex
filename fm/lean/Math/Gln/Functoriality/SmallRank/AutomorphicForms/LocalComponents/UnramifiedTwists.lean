import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
open scoped Classical Pointwise
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
namespace kb

def TypeImpliesSupercuspidal : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)) (P : Ideal Zb), 0 < n → Fd K →
  π.Unitary → ∀ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ → IsSupercuspidalAt₂ π P
def TypeUnramifiedTwist : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π π' : Cusp K (Fin n)) (P : Ideal Zb), 0 < n → Fd K →
  π.Unitary → π'.Unitary → IsUnramifiedTwistAt π π' P → ∀ e ϑ, IsDepthZeroSupercuspidalType π' P e ϑ → IsDepthZeroSupercuspidalType π P e ϑ
def TypeConjugatePrime : Prop := ∀ (n : ℕ) (K : Fld) [NumberField K] (π : Cusp K (Fin n)) (P : Ideal Zb), 0 < n → Fd K →
  π.Unitary → ∀ g ∈ Gal (kp K), IsUnitaryConjSelfDual π → ∀ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ →
    IsDepthZeroSupercuspidalType π (g • P) e fun x => ϑ (g⁻¹ * x * g) ^ (if g ∈ Gal K then 1 else -1 : ℤ)

variable {K : Fld} [NumberField K] {n : ℕ} {π π' : Cusp K (Fin n)} {P : Ideal Zb}

theorem isUnramifiedTwistAt_symm (h : IsUnramifiedTwistAt π π' P) : IsUnramifiedTwistAt π' π P := by
  obtain ⟨hP, z, e⟩ := h
  refine ⟨hP, -z, ?_⟩
  rw [e, BaseChangeAndInduction.nu_neg, BaseChangeAndInduction.tw_inv]

theorem isSupercuspidalAt_of_isUnramifiedTwistAt (h : IsUnramifiedTwistAt π π' P) (h' : IsSupercuspidalAt₂ π' P) : IsSupercuspidalAt₂ π P := by
  obtain ⟨hP, z, e⟩ := h
  obtain ⟨hP', c⟩ := h'
  exact ⟨hP, e ▸ c.tw (BaseChangeAndInduction.nu_cont z)⟩

end kb
end PolarisedDeformation
