import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.TrivialWeightZeroStatement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsLemmas.TrivialHeckeWeightZero
open ArtinSoluble ArtinSoluble.Z
open AutomorphicRepresentationsGL (Hecke)

theorem loc_triv {π : Form} {η : Hecke π.K} {k : (π.K →+* ℂ) → ℤ} (h : π.IsHecke η k) {w : RamanujanSelberg.Pl π.K}
    (e : π.euler w = 1 - X) (z) : η.loc w z = 1 := by
  have u : η.Unr w := by_contra fun n => by
    have := congrArg (fun P : ℂ[X] => P.coeff 1) (e.symm.trans (h.euler_ram n))
    simp at this
  obtain ⟨a, ε, r, ha, -⟩ := Form.FC.llc.2.2.1
  obtain ⟨su, nm, -⟩ := ha (LocalCorrespondence.lf w)
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
  have hn := nm Φ
  rw [hΦ, zpow_neg_one] at hn
  have hϖ : η.loc w (a (LocalCorrespondence.lf w) Φ) = 1 := by
    refine Units.ext ?_
    have := congrArg (fun P : ℂ[X] => P.coeff 1) (e.symm.trans (h.euler_unr u hn))
    simpa using this.symm
  obtain ⟨g, rfl⟩ := su z
  rw [Form.FC.loc_congr u (b := (a (LocalCorrespondence.lf w) Φ) ^ (-LocalCorrespondence.LF.deg g)), map_zpow, hϖ, one_zpow]
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, hn, nm g]
  simp [zpow_neg]

theorem isHecke_one {π : Form} (h : ArtinAllFieldsProofs.Z.G.IsTriv π) {η : Hecke π.K} {k : (π.K →+* ℂ) → ℤ}
    (H : π.IsHecke η k) : η = Hecke.one π.K := by
  refine LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar (Eventually.of_forall fun w => MonoidHom.ext fun z => ?_)
  obtain ⟨v, hv⟩ : ∃ v, π.pl v = w := ArtinSoluble.C.Zeta.place_surjective_of_field π.K w
  have e := h.2 v
  rw [hv] at e
  refine (loc_triv H e z).trans (Units.ext ?_)
  simp [Hecke.loc_apply, Hecke.one]

end ArtinAllFieldsLemmas.TrivialHeckeWeightZero

namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
open AutomorphicRepresentationsGL (Hecke)

theorem trivW0_holds : ArtinAllFieldsProofs.Z.G.TrivW0 := by
  intro π hπ g
  obtain ⟨η, k, H⟩ := π.exists_isHecke hπ.1
  obtain rfl := ArtinAllFieldsLemmas.TrivialHeckeWeightZero.isHecke_one hπ H
  refine (H.weights _).trans ?_
  have := (Form.FC.alg_iff.1 H.alg _).symm.trans (Form.FC.one_inf (K := π.K)
    (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap π.K Qb))))
  simpa using this

end ArtinAllFieldsProofs.Z.G
