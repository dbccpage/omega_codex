import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdelicCoordinates
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.DedekindDomain.CompletionBaseChange
noncomputable section
open Matrix NumberField IsDedekindDomain HeightOneSpectrum Filter
namespace ArtinAllFields.Cx
open Ch
variable {N : ℕ} {K L M : Type} [Field K] [Field L] [Field M] (i : K →+* L) (j : L →+* M)

abbrev gal (K : Type) [Field K] {G : Type} [Group G] [MulSemiringAction G K] (σ : G) : K →+* K := MulSemiringAction.toRingHom G K σ

@[simp] theorem gal_one {G : Type} [Group G] [MulSemiringAction G K] : gal K (1 : G) = .id K := RingHom.ext (one_smul G)
theorem gal_mul {G : Type} [Group G] [MulSemiringAction G K] (σ τ : G) : gal K (σ * τ) = (gal K σ).comp (gal K τ) := RingHom.ext (mul_smul σ τ)

abbrev generalLinearEmbeddingMap : GeneralLinearOver K N →* GeneralLinearOver L N := GeneralLinearGroup.map i

def subspaceBaseChange : CoordSubspace K N →o CoordSubspace L N := ⟨fun F => .span L ((i ∘ ·) '' F), fun _ _ h => Submodule.span_mono (Set.image_mono h)⟩

def vertexEmbeddingMap : SubspaceFlagVertex K N → SubspaceFlagVertex L N := Vx.map (generalLinearEmbeddingMap i) (subspaceBaseChange i)

def below (w : Pl L) : Pl K := letI := i.toAlgebra; w.under (𝓞 K)

variable [NumberField K] [NumberField L] [NumberField M]

theorem tendsto_below : Tendsto (below i) cofinite cofinite := fun _ h => letI := i.toAlgebra; preimage_comap_finite (𝓞 K) K L (𝓞 L) _ h

def locMap (w : Pl L) : (below i w).adicCompletion K →+* w.adicCompletion L :=
  letI := i.toAlgebra; (Extension.adicCompletionSemialgHom K L (⟨w, rfl⟩ : (below i w).Extension (𝓞 L))).toRingHom

theorem locMap_int (w : Pl L) : Set.MapsTo (locMap i w) ((below i w).adicCompletionIntegers K) (w.adicCompletionIntegers L) :=
  letI := i.toAlgebra
  Set.mapsTo_iff_image_subset.2 (Extension.adicCompletionSemialgHom_image_adicCompletionIntegers K L (⟨w, rfl⟩ : (below i w).Extension (𝓞 L)))

def finiteAdeleEmbeddingMap : Af K →+* Af L :=
  RestrictedProduct.mapAlongRingHom (fun v : Pl K => v.adicCompletion K) (fun w : Pl L => w.adicCompletion L) (below i) (tendsto_below i)
    (locMap i) (.of_forall (locMap_int i))

theorem ev_finiteAdeleEmbeddingMap (w : Pl L) (x : Af K) : ev w (finiteAdeleEmbeddingMap i x) = locMap i w (ev (below i w) x) := rfl

@[fun_prop] theorem continuous_finiteAdeleEmbeddingMap : Continuous (finiteAdeleEmbeddingMap i) :=
  letI := i.toAlgebra
  RestrictedProduct.mapAlong_continuous _ _ _ (tendsto_below i) _ (.of_forall (locMap_int i)) fun w =>
    Extension.adicCompletionSemialgHom_continuous K L (⟨w, rfl⟩ : (below i w).Extension (𝓞 L))

@[simp] theorem finiteAdeleEmbeddingMap_algebraMap (x : K) : finiteAdeleEmbeddingMap i (algebraMap K _ x) = algebraMap L _ (i x) :=
  letI := i.toAlgebra
  Subtype.ext (funext fun w => (Extension.adicCompletionSemialgHom K L (⟨w, rfl⟩ : (below i w).Extension (𝓞 L))).commutes x)

theorem finiteAdeleEmbeddingMap_unique {f : Af K → Af L} (c : Continuous f) (h : ∀ x, f (algebraMap K _ x) = algebraMap L _ (i x)) (x) : finiteAdeleEmbeddingMap i x = f x :=
  congrFun (ArtinSoluble.Z.K.Ad.denseRange_algebraMap.equalizer (continuous_finiteAdeleEmbeddingMap i) c (funext fun x => by simp [h])) x

@[simp] theorem finiteAdeleEmbeddingMap_id : finiteAdeleEmbeddingMap (.id K) = .id _ := RingHom.ext (finiteAdeleEmbeddingMap_unique _ continuous_id fun _ => rfl)

theorem finiteAdeleEmbeddingMap_comp : finiteAdeleEmbeddingMap (j.comp i) = (finiteAdeleEmbeddingMap j).comp (finiteAdeleEmbeddingMap i) :=
  RingHom.ext (finiteAdeleEmbeddingMap_unique _ ((continuous_finiteAdeleEmbeddingMap j).comp (continuous_finiteAdeleEmbeddingMap i)) (by simp))

abbrev adelicGeneralLinearMap : GA K N →* GA L N := GeneralLinearGroup.map (finiteAdeleEmbeddingMap i)

abbrev ideleMap : (Af K)ˣ →* (Af L)ˣ := Units.map (finiteAdeleEmbeddingMap i).toMonoidHom

@[simp] theorem adelicGeneralLinearMap_id (a : GA K N) : adelicGeneralLinearMap (.id K) a = a := by simp [adelicGeneralLinearMap]
theorem adelicGeneralLinearMap_comp (a : GA K N) : adelicGeneralLinearMap (j.comp i) a = adelicGeneralLinearMap j (adelicGeneralLinearMap i a) := by simp [adelicGeneralLinearMap, finiteAdeleEmbeddingMap_comp]

end ArtinAllFields.Cx
