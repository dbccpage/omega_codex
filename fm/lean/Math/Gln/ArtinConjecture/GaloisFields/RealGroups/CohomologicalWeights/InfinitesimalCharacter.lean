import Gln.ArtinConjecture.GaloisFields.RealGroups.CohomologicalWeights.Dominance
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.GammaFactorProducts
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.pipar

theorem sort_eq {N : ℕ} (f g : Fin N → ℤ) (hf : StrictAnti f) (hg : StrictAnti g)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  have h1 : (List.ofFn f).SortedGT := List.sortedGT_ofFn_iff.2 hf
  have h2 : (List.ofFn g).SortedGT := List.sortedGT_ofFn_iff.2 hg
  exact List.ofFn_injective (List.Perm.eq_of_sortedGE h1.sortedGE h2.sortedGE h)

theorem map_rev {N : ℕ} {α : Type} (f : Fin N → α) :
    Finset.univ.val.map (fun a => f (Fin.rev a)) = Finset.univ.val.map f := by
  have := congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm (n := N)))
  rw [Finset.map_val] at this
  have e2 : Multiset.map (fun a => f (Fin.rev a)) Finset.univ.val =
      Multiset.map f (Multiset.map (⇑(Equiv.toEmbedding Fin.revPerm)) Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [e2, this]

theorem inf_emb {K : Type} [Field K] [NumberField K] {N : ℕ} (Pi : AutomorphicRepresentationsGL.Cusp K (Fin N)) (w : AutomorphicRepresentationsGL.CP K) :
    Pi.inf (AutomorphicRepresentationsGL.coE w) = AutomorphicRepresentationsGL.pz (Pi.parC w) := by
  have hm : InfinitePlace.mk (AutomorphicRepresentationsGL.coE w) = w.1 := InfinitePlace.mk_embedding w.1
  have hr : ¬ (InfinitePlace.mk (AutomorphicRepresentationsGL.coE w)).IsReal := by
    rw [hm]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have he : AutomorphicRepresentationsGL.coE w = (InfinitePlace.mk (AutomorphicRepresentationsGL.coE w)).embedding := by rw [hm]; rfl
  unfold AutomorphicRepresentationsGL.Cusp.inf
  rw [dif_neg hr, if_pos he]
  congr 2
  exact Subtype.ext hm

theorem inf_conj {K : Type} [Field K] [NumberField K] {N : ℕ} (Pi : AutomorphicRepresentationsGL.Cusp K (Fin N)) (w : AutomorphicRepresentationsGL.CP K) :
    Pi.inf (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE w)) = AutomorphicRepresentationsGL.antiholomorphicExponents (Pi.parC w) := by
  have hm : InfinitePlace.mk (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE w)) = w.1 := by
    rw [InfinitePlace.mk_conjugate_eq]; exact InfinitePlace.mk_embedding w.1
  have hr : ¬ (InfinitePlace.mk (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE w))).IsReal := by
    rw [hm]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have he : ¬ ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE w) =
      (InfinitePlace.mk (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE w))).embedding := by
    rw [hm]
    intro h
    have hc : ComplexEmbedding.IsReal (AutomorphicRepresentationsGL.coE w) := by
      rw [ComplexEmbedding.isReal_iff]; exact h
    exact (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (by
      rw [← InfinitePlace.mk_embedding w.1]; exact InfinitePlace.isReal_mk_iff.mpr hc)
  unfold AutomorphicRepresentationsGL.Cusp.inf
  rw [dif_neg hr, if_neg he]
  congr 2
  exact Subtype.ext hm

end ArtinGaloisProofs.pipar
