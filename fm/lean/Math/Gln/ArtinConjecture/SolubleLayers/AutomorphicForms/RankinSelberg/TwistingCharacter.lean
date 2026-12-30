import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.NoLocalPole
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.UnramifiedCharacterCounts
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrescribedInfinityComponent
noncomputable section
namespace ArtinSoluble.X.A12.TwistingCharacter
open NumberField Filter Z.Form.FC
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem unramifiedCM_of_baseField (h : ArtinGalois.FieldTowers.BaseField k) : AutomorphicTensorProduct.IsUnramifiedCMField k := (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le k).2 fun P hP s ⟨i, m⟩ => by_contra fun n => by
  let v : RamanujanSelberg.Pl k := (AutomorphicRepresentationsGL.ptk k P hP).v
  obtain ⟨x, y, e, ne⟩ := h v
  refine ne (show algebraMap (𝓞 k) _ (y - x) ∈ P from ?_)
  rw [map_sub]
  convert (show _ ∈ P from i (algebraMap (𝓞 k) _ x)) using 2
  exact Subtype.ext ((congrArg Subtype.val e).trans (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq k m n x).symm)

theorem exists_char (h : ArtinGalois.FieldTowers.BaseField k) : ∃ (ξ : AutomorphicRepresentationsGL.Hecke k) (z : (k →+* ℂ) → ℂ) (u : RamanujanSelberg.Pl k → Circle),
    ξ.cusp.Unitary ∧ (∀ τ, ξ.cusp.inf τ = {z τ}) ∧ ∑ τ, z τ = 0 ∧ (∀ w, (ξ.loc w (SymplecticTransfer.unif w) : ℂ) = u w) ∧
    ∀ᶠ w in cofinite, ξ.Unr w ∧ ξ.Unr (AutomorphicTensorProduct.cv w) ∧ (AutomorphicTensorProduct.cv w = w → (u w : ℂ) = -1) ∧ (u w : ℂ) * u (AutomorphicTensorProduct.cv w) = 1 := by
  obtain ⟨ξ, un, H⟩ := CyclicBaseChange.chiT SolubleTowers.Sh.extC k (unramifiedCM_of_baseField h)
  choose z hz _ using exists_shift ξ
  let u (w : RamanujanSelberg.Pl k) : Circle := ⟨ξ.loc w (SymplecticTransfer.unif w), mem_sphere_zero_iff_norm.2 (by rw [AutomorphicRepresentationsGL.Hecke.loc_apply]; exact un _)⟩
  have key : ∀ᶠ w in cofinite, ξ.Unr w ∧ ξ.Unr (AutomorphicTensorProduct.cv w) ∧ (AutomorphicTensorProduct.cv w = w → (u w : ℂ) = -1) ∧ (u w : ℂ) * u (AutomorphicTensorProduct.cv w) = 1 := by
    filter_upwards [BaseChangeAndInduction.eta_unr_ae ξ, (Function.Involutive.injective (AutomorphicTensorProduct.conjPlace_conjPlace₂ (k := k))).tendsto_cofinite.eventually (BaseChangeAndInduction.eta_unr_ae ξ)] with w a b
    refine ⟨a, b, (H w a b).1, (em (AutomorphicTensorProduct.cv w = w)).elim (fun e => ?_) (H w a b).2⟩
    rw [e, show (u w : ℂ) = -1 from (H w a b).1 e]; simp
  refine ⟨ξ, z, u, (AutomorphicRepresentationsGL.Hecke.unitary_iff _).2 un, hz, ?_, fun _ => rfl, key⟩
  let c := (IsCMField.complexConj k).toRingEquiv
  have e : ξ.hmul (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ξ c) = .one k := AutomorphicRepresentationsGL.Hecke.ext' fun x => congrArg Units.val <| (mul_one _).symm.trans <|
    TotallyRealModularity.PrescribedInfinityComponent.glob (le_refl k) (η := ξ) (ω := .one k) (key.mono fun w a => by
      rw [show (AutomorphicRepresentationsGL.Hecke.one k).loc _ _ = 1 from AutomorphicRepresentationsGL.Hecke.loc_apply .., one_pow, mul_one]; exact Units.ext a.2.2.2) x
  have W := fun P => (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) k 1 P).1
  have s (τ : k →+* ℂ) : z (τ.comp c.toRingHom) = -z τ := by
    have := inf_tw ξ.cusp (η := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ξ c) (σ := τ.comp c.toRingHom) (z := z τ) (by
      rw [← LocalCoefficients.Lift.cusp_conj_eq_hcj_cusp, (W _ _).1, (W _ _).2.2.2.2.2, ← (W _ _).1, hz])
    rw [AutomorphicRepresentationsGL.Hecke.cusp_tw, e, one_inf, hz] at this
    exact eq_neg_of_add_eq_zero_left (Multiset.singleton_inj.1 this).symm
  have := (show Function.Involutive fun τ : k →+* ℂ => τ.comp c.toRingHom from
    fun τ => RingHom.ext fun x => congrArg τ (IsCMField.complexConj_apply_apply k x)).bijective.sum_comp z
  simp only [s, Finset.sum_neg_distrib] at this
  linear_combination -this / 2

end ArtinSoluble.X.A12.TwistingCharacter
