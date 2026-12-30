import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)

section bridge
variable {K : Type} [Field K] [NumberField K]

def evR (w : {w : InfinitePlace K // w.IsReal}) : RamanujanSelberg.Ad K →+* ℝ :=
  (InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2).comp
    ((Pi.evalRingHom _ w.1).comp (RingHom.fst _ _))

def evC (w : {w : InfinitePlace K // w.IsComplex}) : RamanujanSelberg.Ad K →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding w.1).comp
    ((Pi.evalRingHom _ w.1).comp (RingHom.fst _ _))

def adeleUnitsToIdele : (RamanujanSelberg.Ad K)ˣ →* WeilDeligneTheory.IdeleGroup₄ K :=
  ((MonoidHom.pi fun w => Units.map (evR w).toMonoidHom).prod
    (MonoidHom.pi fun w => Units.map (evC w).toMonoidHom)).prod
    (Units.map (RingHom.snd _ _).toMonoidHom)

theorem adeleUnitsToIdele_cont : Continuous (adeleUnitsToIdele (K := K)) := by
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)) ?_
  · exact Continuous.units_map _ (((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal w.2).continuous).comp
      ((continuous_apply w.1).comp continuous_fst))
  · exact Continuous.units_map _ (((InfinitePlace.Completion.isometry_extensionEmbedding w.1).continuous).comp
      ((continuous_apply w.1).comp continuous_fst))
  · exact Continuous.units_map _ continuous_snd

theorem adeleUnitsToIdele_rat (x : Kˣ) : adeleUnitsToIdele (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom x) = WeilDeligneTheory.principalIdele₄ K x := by
  refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) (Units.ext ?_)
  · exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe w.2 _
  · exact InfinitePlace.Completion.extensionEmbedding_coe w.1 _
  · rfl

end bridge

variable {K : Fld} [NumberField K] {η : Gal K →* ℂˣ}

omit [NumberField K] in
theorem eta_cont (hη : IsOpen (η.ker : Set (Gal K))) : Continuous η := by
  refine continuous_of_continuousAt_one η ?_
  rw [ContinuousAt, map_one]
  exact fun s hs => Filter.mem_map.2 (Filter.mem_of_superset (hη.mem_nhds η.ker.one_mem)
    fun g hg => by rw [Set.mem_preimage, MonoidHom.mem_ker.1 hg]; exact mem_of_mem_nhds hs)

def ideleCharacterOfGalois (η : Gal K →* ℂˣ) : (RamanujanSelberg.Ad K)ˣ →* ℂˣ := (WeilDeligneTheory.hecke K η).comp adeleUnitsToIdele

def frm (η : Gal K →* ℂˣ) : RamanujanSelberg.G K 1 → ℂ := fun g => (ideleCharacterOfGalois η (GeneralLinearGroup.det g) : ℂ)

theorem ideleChar_continuous_and_trivial (hη : IsOpen (η.ker : Set (Gal K))) :
    Continuous (ideleCharacterOfGalois η) ∧ ∀ x : (K : Fld)ˣ, ideleCharacterOfGalois η (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom x) = 1 := by
  obtain ⟨F, hF, hF', he⟩ := WeilDeligneTheory.F.hecke_lift (eta_cont hη)
  refine ⟨?_, fun x => ?_⟩
  · exact (((hF.comp (WeilDeligneTheory.F.globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr K).1).inv).congr fun a => (he a).symm).comp adeleUnitsToIdele_cont
  · show WeilDeligneTheory.hecke K η (adeleUnitsToIdele _) = 1
    rw [adeleUnitsToIdele_rat]
    refine (WeilDeligneTheory.F.hecke_spec (eta_cont hη) _ 1 (((ClassFieldsTheory.classFieldTheory_of_reciprocity.gr) K).2.1 x)).trans ?_
    show (η (1 : Gal K))⁻¹ = 1
    rw [map_one, inv_one]

theorem norm_ideleCharacterOfGalois (hη : IsOpen (η.ker : Set (Gal K))) (x : (RamanujanSelberg.Ad K)ˣ) : ‖(ideleCharacterOfGalois η x : ℂ)‖ = 1 := by
  obtain ⟨g, e⟩ : ∃ g : Gal K, WeilDeligneTheory.globalArtinMap₂ K (adeleUnitsToIdele x) = WeilDeligneTheory.toAb g := WeilDeligneTheory.F.toAb_surj (WeilDeligneTheory.globalArtinMap₂ K (adeleUnitsToIdele x))
  have : (ideleCharacterOfGalois η x : ℂ) = ((η g)⁻¹ : ℂˣ) := congrArg Units.val (WeilDeligneTheory.F.hecke_spec (eta_cont hη) _ g e)
  rw [this]
  haveI : CompactSpace (Gal K) := isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed _).isCompact
  haveI : Finite (Gal K ⧸ η.ker) := Subgroup.quotient_finite_of_isOpen _ hη
  have hm := Subgroup.pow_index_mem (H := η.ker) g
  rw [MonoidHom.mem_ker, map_pow] at hm
  have h1 : ‖((η g : ℂˣ) : ℂ)‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Subgroup.index_ne_zero_of_finite (H := η.ker))).1 ?_
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, hm, Units.val_one, norm_one]
  rw [Units.val_inv_eq_inv_val, norm_inv, h1, inv_one]

theorem det_cont {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {n : ℕ} :
    Continuous fun g : GL (Fin n) A => GeneralLinearGroup.det g :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, by
    refine (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) A)).matrix_det.congr fun g => ?_
    rw [← map_inv]; rfl⟩

theorem frm_cusp (hη : IsOpen (η.ker : Set (Gal K))) : RamanujanSelberg.IsCuspForm (frm η) where
  cont := Units.continuous_val.comp ((ideleChar_continuous_and_trivial hη).1.comp det_cont)
  inv γ g := by
    simp only [frm, map_mul, ArtinGaloisProofs.e_tw.det_map', (ideleChar_continuous_and_trivial hη).2, one_mul]
  cen z := ⟨(ideleCharacterOfGalois η (GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal (n := 1) 1 z)) : ℂ), fun g => by
    simp only [frm, map_mul, Units.val_mul]⟩
  bdd := ⟨1, fun g => (norm_ideleCharacterOfGalois hη _).le⟩
  cusp i h0 h1 := absurd h1 (by omega)
  ne h := Units.ne_zero _ (congrFun h 1)

theorem chr_frm (hη : IsOpen (η.ker : Set (Gal K))) (d : (RamanujanSelberg.Ad K)ˣ) :
    ArtinGaloisProofs.e_tw.chr (frm_cusp hη) d = (ideleCharacterOfGalois η d : ℂ) := by
  show frm η (RamanujanSelberg.blockScalarDiagonal 1 d) / frm η 1 = _
  simp only [frm, ArtinGaloisProofs.e_tw.det_diagonal_embedding, map_one, Units.val_one, div_one]

def idv (η : Gal K →* ℂˣ) (v : RamanujanSelberg.Pl K) : (v.adicCompletion K)ˣ →* ℂˣ :=
  (ideleCharacterOfGalois η).comp (GeneralLinearGroup.det.comp ((RamanujanSelberg.finitePlaceEmbedding (n := 1) v).comp
    (Units.map (Matrix.scalar (Fin 1)).toMonoidHom)))

theorem ideleCharacterOfGalois_det_localEmbedding {n : ℕ} (v : RamanujanSelberg.Pl K) (g : GL (Fin n) (v.adicCompletion K)) :
    ideleCharacterOfGalois η (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v g)) = idv η v (GeneralLinearGroup.det g) := by
  rw [ArtinGaloisProofs.e_tw.det_jFin]
  refine congrArg (fun t => ideleCharacterOfGalois η (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding (n := 1) v t))) (Units.ext ?_)
  ext a b
  fin_cases a; fin_cases b
  simp [RamanujanSelberg.blockScalarDiagonal]

theorem continuous_coe_localIdeleCharacter (hη : IsOpen (η.ker : Set (Gal K))) (v : RamanujanSelberg.Pl K) :
    Continuous fun x => (idv η v x : ℂ) := by
  refine Units.continuous_val.comp ((ideleChar_continuous_and_trivial hη).1.comp (det_cont.comp (RamanujanSelberg.GlobalConverseIntegrability.jc.comp
    (Continuous.units_map _ ?_))))
  exact continuous_matrix fun a b => by
    by_cases h : a = b
    · subst h; simpa [Matrix.scalar] using continuous_id'
    · simpa [Matrix.scalar, h] using continuous_const

theorem localIdeleCharacter_reciprocity (hη : IsOpen (η.ker : Set (Gal K))) {v : RamanujanSelberg.Pl K} {P : Ideal Zb} (hP : P.IsMaximal)
    (ho : P.under (𝓞 K) = v.asIdeal) (w : WeilDeligneTheory.WW K P) (g : Gal K) (e : (g : AbsGaloisRat) = w) :
    idv η v (WeilDeligneTheory.weilReciprocityMap ⟨K, inferInstance, v, P, hP, ho⟩ w) = η g := by
  refine WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity (eta_cont hη) v P hP ho w g _ e ?_
  generalize WeilDeligneTheory.weilReciprocityMap ⟨K, inferInstance, v, P, hP, ho⟩ w = b
  have h00 : ((GeneralLinearGroup.det.comp ((RamanujanSelberg.finitePlaceEmbedding (n := 1) v).comp
      (Units.map (Matrix.scalar (Fin 1)).toMonoidHom)) b : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K) = (1, 1 + RestrictedProduct.single
        (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) v ((b : v.adicCompletion K) - 1)) := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
    refine Prod.ext ?_ ?_
    · exact add_zero _
    · rfl
  refine ⟨Prod.ext (funext fun x => Units.ext ?_) (funext fun x => Units.ext ?_), ?_, fun u hu => ?_⟩
  · show evR x _ = 1
    rw [h00]; exact map_one (InfinitePlace.Completion.extensionEmbeddingOfIsReal x.2)
  · show evC x _ = 1
    rw [h00]; exact map_one (InfinitePlace.Completion.extensionEmbedding x.1)
  · show ((RingHom.snd _ _ : RamanujanSelberg.Ad K →+* _) _) v = _
    rw [h00]
    show (1 : v.adicCompletion K) + RestrictedProduct.single
        (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) v ((b : v.adicCompletion K) - 1) v = b
    rw [RestrictedProduct.single_eq_same, add_sub_cancel]
  · show ((RingHom.snd _ _ : RamanujanSelberg.Ad K →+* _) _) u = _
    rw [h00]
    show (1 : u.adicCompletion K) + RestrictedProduct.single
        (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) v ((b : v.adicCompletion K) - 1) u = 1
    rw [RestrictedProduct.single_eq_of_ne _ _ hu, add_zero]

end ArtinGaloisProofs.F8B_tw
