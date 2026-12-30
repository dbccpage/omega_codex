import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralIdentities
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem SupportCharacterSeparation.norm_equiv {A B : Type} [Field A] [Field B] (e : A ≃+* B) (x : A) :
    (letI := e.toRingHom.toAlgebra; Algebra.norm A (e x)) = x := by
  let _ := e.toRingHom.toAlgebra
  have : Module.finrank A B = 1 :=
    (LinearEquiv.ofBijective (Algebra.linearMap A B) e.bijective).finrank_eq.symm.trans (Module.finrank_self _)
  exact (Algebra.norm_algebraMap x).trans (by rw [this, pow_one])
theorem SupportCharacterSeparation.localNorm_ringEquiv_apply {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {v : AdelicSymplecticBasics.Pl K}
    {w : AdelicSymplecticBasics.Pl L} (e : AdelicSymplecticBasics.Fv K v ≃+* AdelicSymplecticBasics.Fv L w) (h : WeilDeligneTheory.F.Ex (algebraMap K L) e.toRingHom) (x) :
    nmL v w (e x) = x := by
  rw [localNorm_eq h]; exact SupportCharacterSeparation.norm_equiv e x
theorem SupportCharacterSeparation.residueDegree_of_localIso {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (hs : IsSplitCompletionIso (incl h) v w e) : fd h w = 1 := by
  obtain ⟨π, hπ⟩ : ∃ π : (ptV k v).Kˣ, E.F.od π = 1 := E.F.ex_pi (K := k) v
  obtain ⟨y, hy⟩ : ∃ y : (ptV k' w).Kˣ, y.val = e π.val := ⟨Units.mk0 _ ((map_ne_zero e).2 π.ne_zero), rfl⟩
  have a := valuation_localNorm (placeUnder_eq_of_splE hs) y
  have b : LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h y = π := Units.ext (by
    let _ := (incl h).toAlgebra
    exact (congrArg (nmL v w) hy).trans (SupportCharacterSeparation.localNorm_ringEquiv_apply (v := v) (w := w) e hs π.val))
  have c : E.F.od y = 1 := E.F.ord_eq_iff_valued_eq.2 (by rw [hy]; exact (valuation_isSplitCompletionIso hs π.val).trans (E.F.ord_eq_iff_valued_eq.1 hπ))
  rw [b, hπ, c, mul_one] at a
  exact_mod_cast a.symm
theorem i1c (H : SimpleTraceFormula.I1) : I1c := by
  intro k k' _ _ d s σ η C hd tc n hn τ v t l o u sp i
  obtain ⟨T, uT, W, L⟩ := H k k' d s σ η C hd tc n hn τ v t l u sp i
  refine ⟨T, uT, W, fun v w e hs => ?_⟩
  have tp := splE_incl hs (SupportCharacterSeparation.residueDegree_of_localIso hs)
  have a : localComponentClass τ v = pull e.toRingHom (localComponentClass T w) := by
    rw [pull_cl]; exact cl_of_iso (L v w e hs (.inr o))
  rw [isobaricSupport, isobaricSupport, Multiset.singleton_bind, Multiset.singleton_bind]
  show supp (localComponentClass T w) = (supp (localComponentClass τ v)).map _
  rw [← supp_pull tp.symm (by rw [CuspFormLocalComponents₂.rank_localComponent]; exact hn), a, pull_symm]
end BaseChangeAndInduction
