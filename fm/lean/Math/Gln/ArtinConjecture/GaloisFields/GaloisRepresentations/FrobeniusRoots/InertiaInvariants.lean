import Gln.ArtinConjecture.GaloisFields.Statements.LocalParameters.RootsAtPoint
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.NearlyEquivalentFormsData
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.SatakeReciprocity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Uniqueness
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.NonzeroEntireFunctions
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.UnramifiedParameters
set_option autoImplicit false
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FrobeniusRootsInertiaInvariants
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.a12_b41 (InertiaInvariantFrobeniusRoots RF_eq_of_iso frobenius_RF_eq_of_deg_eq_neg_one RF_eq_charpoly_roots_of_unramified)

theorem detOn_one_sub_frobenius_eq_prod_roots {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (Φ : x.W) (c : ℂ) :
    LocalCorrespondence.detOn (1 - c • V.ρ Φ) V.inertiaInvariantsKerMonodromy = ((InertiaInvariantFrobeniusRoots V Φ).map fun α => 1 - α * c).prod := by
  have hS := ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN V Φ
  let B : V.inertiaInvariantsKerMonodromy →ₗ[ℂ] V.inertiaInvariantsKerMonodromy := (V.ρ Φ).mulVecLin.restrict hS
  let b := Module.finBasis ℂ V.inertiaInvariantsKerMonodromy
  have h : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (1 - c • V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy := fun a ha => by
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact V.inertiaInvariantsKerMonodromy.sub_mem ha (V.inertiaInvariantsKerMonodromy.smul_mem c (hS a ha))
  have e : (1 - c • V.ρ Φ).mulVecLin.restrict h = 1 - c • B := by
    ext ⟨a, ha⟩ i
    simp [B, LinearMap.restrict_apply]
    left; rfl
  have e2 : LocalCorrespondence.detOn (1 - c • V.ρ Φ) V.inertiaInvariantsKerMonodromy = (LinearMap.toMatrix b b B).charpolyRev.eval c := by
    unfold LocalCorrespondence.detOn
    rw [dif_pos h, e, ArtinGaloisProofs.LocalFactorComparisonTwist.eval_charpolyRev_at, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, LinearMap.toMatrix_apply, Matrix.one_apply]
    simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  have e3 : InertiaInvariantFrobeniusRoots V Φ = (LinearMap.charpoly B).roots := rfl
  rw [e2, ArtinGaloisProofs.UnramifiedParameterAlgebra.charpolyRev_roots, LinearMap.charpoly_toMatrix, eval_multiset_prod, Multiset.map_map, e3]
  congr 1
  refine Multiset.map_congr rfl fun r _ => ?_
  simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X]

theorem iso_refl' {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : V.Iso V := ⟨1, by simp, fun _ => by simp⟩

theorem roots_rec (X2 : ArtinGalois.TopN2.X2) (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {k : DworkFamily.St.Fld} [NumberField k] (f : RamanujanSelberg.Form k)
    (hs : ArtinGalois.Aut.Sph f.φ) (w : RamanujanSelberg.Pl k) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε rr)
    {σ : LocalCorrespondence.Irr (lf w) f.n} (hLoc : ArtinGalois.Aut.Loc w f.φ σ) {Φ : (lf w).W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    ArtinGalois.PW.roots f w = InertiaInvariantFrobeniusRoots (rr _ _ σ) Φ := by
  have hSR : ArtinGalois.TopN.SatRec := ArtinGalois.TopN3.nSatRec2_holds X2 L2
  unfold ArtinGalois.PW.roots
  split_ifs with h1 h2
  · obtain ⟨hU, hroots⟩ := hSR k f.n f.φ w h1.choose f.cusp hs h1.choose_spec a ε rr hr (rr _ _ σ)
      ⟨σ, hLoc, iso_refl' _⟩
    rw [RF_eq_charpoly_roots_of_unramified hU, hroots Φ hΦ]
  · obtain ⟨hΦ', ⟨a', ε', r', hr', σ', hLoc', hIso'⟩, -⟩ := h2.choose_spec.choose_spec
    show InertiaInvariantFrobeniusRoots h2.choose h2.choose_spec.choose = _
    rw [← RF_eq_of_iso hIso', ← RF_eq_of_iso (X2.1.2.2.2.2.2.1 a ε rr a' ε' r' hr hr' _ _ σ'), frobenius_RF_eq_of_deg_eq_neg_one _ hΦ' hΦ]
    exact RF_eq_of_iso ((hr.2.2.inj _ _ σ' σ).1 (ArtinGaloisProofs.FormLocalComponentsFinite.loc_uniq f.pos hLoc' hLoc)) Φ
  · exfalso
    exact h2 ⟨rr _ _ σ, Φ, hΦ, ⟨a, ε, rr, hr, σ, hLoc, iso_refl' _⟩, ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN _ Φ⟩

end ArtinGaloisProofs.FrobeniusRootsInertiaInvariants
