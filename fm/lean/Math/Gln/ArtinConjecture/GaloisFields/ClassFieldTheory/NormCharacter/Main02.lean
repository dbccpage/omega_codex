import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.IdeleModels
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.IdeleNorms
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.AdelicAutomorphisms
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.InvolutionCriterion

open NumberField IsDedekindDomain ArtinGalois.AutZ
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArtinGaloisProofs.CharacterNormComposite

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

variable (k K) in
def NN : (RamanujanSelberg.Ad K)ˣ →* (RamanujanSelberg.Ad k)ˣ := (ofI k).comp ((AutomorphicRepresentationsGL.nmI k).comp (toI K))

theorem toIdeleModel_norm (z : (RamanujanSelberg.Ad K)ˣ) : toI k (NN k K z) = AutomorphicRepresentationsGL.nmI k (toI K z) := toIdeleModel_ofIdeleModel _

def compNormCharacter (μk : HeckeCharacter₂ k) : HeckeCharacter₂ K where
  χ := μk.χ.comp (NN k K)
  cont := μk.cont.comp (continuous_ofIdeleModel.comp (AutomorphicRepresentationsGL.continuous_relativeIdeleNorm.comp continuous_toIdeleModel))
  triv x := by
    show μk.χ (ofI k (AutomorphicRepresentationsGL.nmI k (toI K _))) = 1
    rw [toIdeleModel_algebraMap, AutomorphicRepresentationsGL.relativeIdeleNorm_principal, ← toIdeleModel_algebraMap, ofIdeleModel_toIdeleModel]
    exact μk.triv _

theorem compNormCharacter_algebraic (μk : HeckeCharacter₂ k) (Φ : Set (Emb k)) (h : μk.Alg fun τ => if τ ∈ Φ then 1 else 0) :
    (compNormCharacter (K := K) μk).Alg fun σ => if σ.comp (algebraMap k K) ∈ Φ then 1 else 0 := by
  intro e he u
  have h2 : (AutomorphicRepresentationsGL.nmI k (toI K (ofInf u))).2 = 1 := by
    rw [AutomorphicRepresentationsGL.relativeIdeleNorm_finite, toIdeleModel_ofInfinite_snd, map_one]
  obtain ⟨u', hu'⟩ := exists_ofIdeleModel_eq_ofInfinite _ h2
  have ev : ∀ τ : Emb k, infiniteAdeleEmbedding τ (u' : InfiniteAdeles₂ k) =
      ∏ σ : Emb K, if σ.comp (algebraMap k K) = τ then e σ u else 1 := fun τ => by
    rw [embeddingComponent_ofInfinite infiniteExtension_infiniteAdeleEmbedding, ← hu', toIdeleModel_ofIdeleModel, AutomorphicRepresentationsGL.embeddingComponent_nmI, Units.coe_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [apply_ite Units.val, Units.val_one, embeddingComponent_ofInfinite he]
  show (μk.χ (ofI k (AutomorphicRepresentationsGL.nmI k (toI K (ofInf u)))) : ℂ) = _
  rw [hu', h _ infiniteExtension_infiniteAdeleEmbedding u']
  rw [← Finset.prod_fiberwise Finset.univ (fun σ : Emb K => σ.comp (algebraMap k K))]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [ev, ← Finset.prod_filter, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun σ hσ => ?_
  simp only [(Finset.mem_filter.1 hσ).2]

theorem compNormCharacter_unramified (p : ℕ) (μk : HeckeCharacter₂ k)
    (h : ∀ v : RamanujanSelberg.Pl k, (p : 𝓞 k) ∉ v.asIdeal → ∀ y : (v.adicCompletion k)ˣ, Valued.v y.1 = 1 → μk.χ (locId v y) = 1)
    (w : RamanujanSelberg.Pl K) (hw : (p : 𝓞 K) ∉ w.asIdeal) (y : (w.adicCompletion K)ˣ) (hy : Valued.v y.1 = 1) :
    (compNormCharacter (k := k) μk).χ (locId w y) = 1 := by
  let v : RamanujanSelberg.Pl k := w.under (𝓞 k)
  have hv : w ∈ AutomorphicRepresentationsGL.placesOver₃ K v := AutomorphicRepresentationsGL.mem_placesOver_iff₃.2 rfl
  have hp : (p : 𝓞 k) ∉ v.asIdeal := fun m => hw (by
    have := Ideal.mem_comap.1 (show (p : 𝓞 k) ∈ w.asIdeal.under (𝓞 k) from m)
    rwa [map_natCast] at this)
  show μk.χ (ofI k (AutomorphicRepresentationsGL.nmI k (toI K (locId w y)))) = 1
  rw [toIdeleModel_localIdele, AutomorphicRepresentationsGL.relativeIdeleNorm_localInclusion hv, ← toIdeleModel_localIdele, ofIdeleModel_toIdeleModel]
  refine h v hp _ ?_
  have n1 : ‖(y : w.adicCompletion K)‖ ≤ 1 := WeilDeligneTheory.F.nle.2 hy.le
  have n2 : ‖((y⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K)‖ ≤ 1 := WeilDeligneTheory.F.nle.2 (by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hy, inv_one])
  have a1 := WeilDeligneTheory.F.nle.1 (AutomorphicRepresentationsGL.norm_localNorm_le_one hv n1)
  have a2 := WeilDeligneTheory.F.nle.1 (AutomorphicRepresentationsGL.norm_localNorm_le_one hv n2)
  refine le_antisymm a1 ?_
  have e : Valued.v (AutomorphicRepresentationsGL.nmL v w (y : w.adicCompletion K))
      * Valued.v (AutomorphicRepresentationsGL.nmL v w ((y⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  calc (1 : _) = _ := e.symm
    _ ≤ Valued.v (AutomorphicRepresentationsGL.nmL v w (y : w.adicCompletion K)) * 1 := mul_le_mul' le_rfl a2
    _ = _ := mul_one _

theorem isComplex_of_conjugation_ne_id {K : Type} [Field K] [NumberField K] (σc : K →+* K) (h : ∀ (τ : K →+* ℂ) x, τ (σc x) = starRingEnd ℂ (τ x))
    (hne : ∃ x, σc x ≠ x) (v : InfinitePlace K) : v.IsComplex := by
  refine InfinitePlace.not_isReal_iff_isComplex.1 fun r => ?_
  obtain ⟨x, hx⟩ := hne
  refine hx (v.embedding.injective ?_)
  rw [h]
  exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 r)) x

theorem ad_ne_zero {K : Type} [Field K] [NumberField K] (z : (RamanujanSelberg.Ad K)ˣ) : (z : RamanujanSelberg.Ad K) ≠ 0 := fun e => by
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  exact (Units.map (pI v).toMonoidHom z).ne_zero ((congrArg (pI v) e).trans (map_zero _))

theorem isComplex_of_base_isComplex (hk : ∀ v : InfinitePlace k, v.IsComplex) (v : InfinitePlace K) : v.IsComplex := by
  refine InfinitePlace.not_isReal_iff_isComplex.1 fun r => ?_
  exact InfinitePlace.not_isReal_iff_isComplex.2 (hk _) (InfinitePlace.IsReal.comap (algebraMap k K) r)

end ArtinGaloisProofs.CharacterNormComposite

open ArtinGaloisProofs.CharacterNormComposite

theorem ArtinGalois.UnitaryWeilRepresentation.splittingCharacterNorm_holds : ArtinGalois.UnitaryWeilRepresentation.SplittingCharacterNorm := by
  unfold ArtinGalois.UnitaryWeilRepresentation.SplittingCharacterNorm
  intro p _ K k _ _ _ _ c ck a Φ₀ c2 hck hcomm _ μk hμ
  let _ := a.toAlgebra
  obtain ⟨hAlg, hUnr, hNu⟩ := hμ
  have hk : ∀ v : InfinitePlace k, v.IsComplex := isComplex_of_conjugation_ne_id ck.toRingHom hck.1 hck.2
  have hK : ∀ v : InfinitePlace K, v.IsComplex := isComplex_of_base_isComplex (k := k) hk
  have k2 : ∀ x, ck (ck x) = x := fun x =>
    (Classical.arbitrary (k →+* ℂ)).injective (by rw [hck.1, hck.1, Complex.conj_conj])
  refine ⟨compNormCharacter μk, compNormCharacter_algebraic μk Φ₀ hAlg, fun w hw y hy => compNormCharacter_unramified p μk hUnr w hw y hy, ?_⟩
  intro i hi z hz
  obtain ⟨ik, hik⟩ := adExt_exists hk ck k2
  have hZ : AutomorphicRepresentationsGL.cjI c (toI K z) = toI K z := by
    rw [← toIdeleModel_map_adelicExtension hi z]
    exact congrArg (toI K) (Units.ext hz)
  have hN : AutomorphicRepresentationsGL.cjI ck (toI k (NN k K z)) = toI k (NN k K z) := by
    rw [toIdeleModel_norm, ← ideleNorm_ideleTransport c ck hcomm, hZ]
  have hz' : ik ((NN k K z : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) = (NN k K z : (RamanujanSelberg.Ad k)ˣ) := by
    have : Units.map ik.toRingHom.toMonoidHom (NN k K z) = NN k K z :=
      toIdeleModel_injective ((toIdeleModel_map_adelicExtension hik _).trans hN)
    exact congrArg Units.val this
  show (μk.χ (NN k K z) : ℂ) = _
  rw [hNu ik hik _ hz', nu_abs hk, nu_abs hK, toIdeleModel_norm, ideleAbs_ideleNorm]
  congr 1
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨y, x, hx, e⟩
    have x0 : x ≠ 0 := fun h0 => by
      rw [h0, map_zero, mul_zero] at e
      exact ad_ne_zero (NN k K z) e
    have eu : NN k K z = y * Units.map ik.toRingHom.toMonoidHom y
        * Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom (Units.mk0 x x0) := Units.ext e
    have e' := congrArg (toI k) eu
    rw [map_mul, map_mul, toIdeleModel_norm, toIdeleModel_map_adelicExtension hik, toIdeleModel_algebraMap] at e'
    obtain ⟨w, b, hb, ew⟩ := descend c ck c2 k2 hck.2 hcomm _ hZ _ _ hx e'
    have ez : z = ofI K w * Units.map i.toRingHom.toMonoidHom (ofI K w)
        * Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom b := toIdeleModel_injective (by
      rw [map_mul, map_mul, toIdeleModel_map_adelicExtension hi, toIdeleModel_algebraMap, toIdeleModel_ofIdeleModel]
      exact ew)
    exact ⟨ofI K w, b, hb, congrArg Units.val ez⟩
  · rintro ⟨y, x, hx, e⟩
    have x0 : x ≠ 0 := fun h0 => by
      rw [h0, map_zero, mul_zero] at e
      exact ad_ne_zero z e
    have eu : z = y * Units.map i.toRingHom.toMonoidHom y
        * Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom (Units.mk0 x x0) := Units.ext e
    have hn : ck (Algebra.norm k x) = Algebra.norm k x := by
      conv_lhs => rw [Algebra.norm_eq_of_equiv_equiv ck c (RingHom.ext fun b => (hcomm b).symm) x]
      rw [RingEquiv.apply_symm_apply, hx]
    have en : NN k K z = NN k K y * Units.map ik.toRingHom.toMonoidHom (NN k K y)
        * Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom (Units.map (Algebra.norm k) (Units.mk0 x x0)) :=
      toIdeleModel_injective (by
        rw [map_mul, map_mul, toIdeleModel_map_adelicExtension hik, toIdeleModel_algebraMap, toIdeleModel_norm, toIdeleModel_norm, ← ideleNorm_ideleTransport c ck hcomm, ← toIdeleModel_map_adelicExtension hi,
          ← AutomorphicRepresentationsGL.relativeIdeleNorm_principal, ← toIdeleModel_algebraMap, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
        exact congrArg (fun t => AutomorphicRepresentationsGL.nmI k (toI K t)) eu)
    exact ⟨NN k K y, _, hn, congrArg Units.val en⟩
