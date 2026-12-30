import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedTwists
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.TwistsAndDuals
open scoped Classical Pointwise
open NumberField
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
namespace kb
variable {K : Fld} [NumberField K] {n : ℕ}

theorem place_smul_of_mem_gal {g : G} (hg : g ∈ Gal K) (P : Ideal Zb) (hP : P.IsMaximal) (h' : (g • P).IsMaximal) :
    (pt K (g • P) h').v = (pt K P hP).v := by
  refine IsDedekindDomain.HeightOneSpectrum.ext ?_
  ext (x : 𝓞 K)
  show algebraMap (𝓞 K) Zb x ∈ g • P ↔ algebraMap (𝓞 K) Zb x ∈ P
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • algebraMap (𝓞 K) Zb x = algebraMap (𝓞 K) Zb x := by
    apply NumberField.RingOfIntegers.ext
    rw [coe_smul, coe_alg]
    exact mem_Gal.1 (inv_mem hg) _ (x : K).2
  rw [this]

theorem place_smul_eq_conj_of_not_mem_gal [IsCMField K] {g : G} (hg : g ∈ Gal (kp K)) (hk : g ∉ Gal K) (P : Ideal Zb) (hP : P.IsMaximal)
    (h' : (g • P).IsMaximal) : ((pt K (g • P) h').v : AutomorphicTensorProduct.Pl K) = @AutomorphicTensorProduct.cv K _ _ (pt K P hP).v := by
  have := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conjPlace_place K P (s := g) (by rw [maximalReal_eq_maximalReal]; exact hg) hk
  exact this.symm

theorem localComponentClass_conjPlace (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) [IsCMField K] {π : Cusp K (Fin n)}
    (conjSelfDual₂ : π.cj (IsCMField.complexConj K).toRingEquiv = π.dual) (v : AutomorphicTensorProduct.Pl K) :
    ∃ e : (WeilDeligneTheory.ptV K (AutomorphicTensorProduct.cv v)).K ≃+* (WeilDeligneTheory.ptV K v).K, AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧
      AutomorphicTensorProduct.localComponentClass π (AutomorphicTensorProduct.cv v) = LocalHarmonicAnalysis.ClassTwistDual.mirrorClass (BaseChangeAndInduction.pull e.toRingHom (AutomorphicTensorProduct.localComponentClass π v)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hcj, -⟩ := hG K n π v hn
  obtain ⟨⟨e, he⟩, hcl⟩ := hcj (IsCMField.complexConj K).toRingEquiv
  refine ⟨e, BaseChangeAndInduction.splE_aut he, ?_⟩
  have h1 := hcl _ e he
  rw [conjSelfDual₂, (hG K n π _ hn).2.2.2.2.2.1] at h1
  have h2 := congrArg LocalHarmonicAnalysis.ClassTwistDual.mirrorClass h1
  rw [LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_mirrorClass] at h2
  exact h2

end kb
end PolarisedDeformation
