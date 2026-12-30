import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEulerProduct.Lemmas
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.AdelicRingHomUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EulerProductReduction
open ArtinGalois.Z ArtinGalois.HeckeEigenStandardLevel

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem localInclusion_entry (w : RamanujanSelberg.Pl K) (h : GL (Fin N) (w.adicCompletion K)) (i j : Fin N) :
    (finitePlaceInclusion₂ w h).val i j = (1 : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K)) i j + ArtinGaloisProofs.FactorPermutationIntertwines.singleTerm₂ w ((h.val - 1) i j) := by
  apply FiniteAdeleRing.ext
  intro v
  show (cpt v (finitePlaceInclusion₂ w h)).val i j = _
  rw [component_localInclusion_val, ArtinGaloisProofs.FactorPermutationIntertwines.finiteAdele_add_apply₂, ArtinGaloisProofs.FactorPermutationIntertwines.adeleSingle_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; rfl
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]; rfl

theorem continuous_jF_val (w : RamanujanSelberg.Pl K) :
    Continuous fun h : GL (Fin N) (w.adicCompletion K) => (finitePlaceInclusion₂ w h).val := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [localInclusion_entry]
  exact continuous_const.add ((ArtinGaloisProofs.FactorPermutationIntertwines.continuous_adeleSingle w).comp
    (((Units.continuous_val.sub continuous_const).matrix_elem i j)))

theorem localInclusion_inv (w : RamanujanSelberg.Pl K) (h : GL (Fin N) (w.adicCompletion K)) : finitePlaceInclusion₂ w h⁻¹ = (finitePlaceInclusion₂ w h)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← localInclusion_mul, inv_mul_cancel]
  have h1 : finitePlaceInclusion₂ w (1 : GL (Fin N) (w.adicCompletion K)) * finitePlaceInclusion₂ w 1 = finitePlaceInclusion₂ w 1 := by rw [← localInclusion_mul, mul_one]
  exact mul_eq_left.1 h1

theorem continuous_localInclusion₃ (w : RamanujanSelberg.Pl K) : Continuous (finitePlaceInclusion₂ w : GL (Fin N) (w.adicCompletion K) → FiniteAdelicGeneralLinear₂ K N) := by
  refine Units.continuous_iff.2 ⟨continuous_jF_val w, ?_⟩
  simp only [← localInclusion_inv]
  exact (continuous_jF_val w).comp continuous_inv

theorem lvl : LvlFacts := by
  intro K _ _ N X Λ
  have hmem : ∀ w (h : GL (Fin N) (w.adicCompletion K)), finitePlaceInclusion₂ w h ∈ X.U → h ∈ Λ.J w := fun w h hh => by
    have := (Λ.mem _).1 hh w
    rwa [component_localInclusion_same] at this
  have hmem' : ∀ w (h : GL (Fin N) (w.adicCompletion K)), h ∈ Λ.J w → finitePlaceInclusion₂ w h ∈ X.U := fun w h hh =>
    (Λ.mem _).2 fun w' => by
      by_cases hw : w' = w
      · subst hw; rw [component_localInclusion_same]; exact hh
      · rw [component_localInclusion_ne hw]; exact one_mem _
  have ho : ∀ w, IsOpen (Λ.J w : Set (GL (Fin N) (w.adicCompletion K))) := fun w => by
    have e : (Λ.J w : Set (GL (Fin N) (w.adicCompletion K))) = finitePlaceInclusion₂ w ⁻¹' (X.U : Set (FiniteAdelicGeneralLinear₂ K N)) :=
      Set.ext fun h => ⟨hmem' w h, hmem w h⟩
    rw [e]
    exact X.opn.preimage (continuous_localInclusion₃ w)
  refine ⟨ho, fun w => ?_⟩
  have hc : IsCompact (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion K))) := by
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact
  have : CompactSpace (RamanujanSelberg.KO w N) := isCompact_iff_compactSpace.1 hc
  have hq := Subgroup.quotient_finite_of_isOpen ((Λ.J w).subgroupOf (RamanujanSelberg.KO w N))
    ((ho w).preimage continuous_subtype_val)
  have hi : (Λ.J w).relIndex (RamanujanSelberg.KO w N) ≠ 0 := Subgroup.finiteIndex_iff.1 Subgroup.finiteIndex_of_finite_quotient
  exact fun h0 => hi (Subgroup.relIndex_eq_zero_of_le_right (Λ.le w).2 h0)

end ArtinGaloisProofs.EulerProductReduction
