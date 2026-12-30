import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.CentralCharacterLocalLaws
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacter.Norm
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalCentralLaw
open ArtinGaloisProofs.F8B_cen

variable {k : DworkFamily.St.Fld} [NumberField k]

theorem finiteUnitIdele_eq_loc (w : RamanujanSelberg.Pl k) (x : (w.adicCompletion k)ˣ) : ArtinGalois.AutomorphicHeckeAnalysis.Cen2.finitePlaceIdele w x = loc w x := Units.ext rfl

theorem ideleComponent_val_eq_evF (w : RamanujanSelberg.Pl k) (z : (RamanujanSelberg.Ad k)ˣ) : ((ArtinGalois.AutomorphicHeckeAnalysis.Cen2.zc w z : (w.adicCompletion k)ˣ) : w.adicCompletion k) =
    evF w (z : RamanujanSelberg.Ad k) := rfl

theorem evF_prod_loc_of_not_mem (A : Finset (RamanujanSelberg.Pl k)) (a : ∀ w : RamanujanSelberg.Pl k, (w.adicCompletion k)ˣ) {w : RamanujanSelberg.Pl k} (hw : w ∉ A) :
    evF w ((∏ x ∈ A, loc x (a x) : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) = 1 := by
  rw [Units.coe_prod, map_prod]
  refine Finset.prod_eq_one fun x hx => ?_
  show evF w (localToAdele x (a x : x.adicCompletion k)) = 1
  rw [evalFinite_localToAdele, RestrictedProduct.mulSingle_eq_of_ne]
  rintro rfl
  exact hw hx

theorem evF_prod_loc_of_mem (A : Finset (RamanujanSelberg.Pl k)) (a : ∀ w : RamanujanSelberg.Pl k, (w.adicCompletion k)ˣ) {w : RamanujanSelberg.Pl k} (hw : w ∈ A) :
    evF w ((∏ x ∈ A, loc x (a x) : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) = a w := by
  rw [← Finset.mul_prod_erase A _ hw, Units.val_mul, map_mul, evF_prod_loc_of_not_mem _ a (Finset.notMem_erase w A), mul_one]
  show evF w (localToAdele w (a w : w.adicCompletion k)) = a w
  rw [evalFinite_localToAdele, RestrictedProduct.mulSingle_eq_same]

theorem evI_prod_loc_eq_one (A : Finset (RamanujanSelberg.Pl k)) (a : ∀ w : RamanujanSelberg.Pl k, (w.adicCompletion k)ˣ) (v : InfinitePlace k) :
    evI v ((∏ x ∈ A, loc x (a x) : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) = 1 := by
  rw [Units.coe_prod, map_prod]
  exact Finset.prod_eq_one fun x _ => rfl

end ArtinGaloisProofs.GlobalCentralLaw

namespace ArtinGaloisProofs.GlobalCentralLaw
open ArtinGaloisProofs.F8B_cen
variable {k : DworkFamily.St.Fld} [NumberField k]

theorem val_one_of {w : RamanujanSelberg.Pl k} (x : (w.adicCompletion k)ˣ) (h1 : (x : w.adicCompletion k) ∈ w.adicCompletionIntegers k)
    (h2 : ((x⁻¹ : (w.adicCompletion k)ˣ) : w.adicCompletion k) ∈ w.adicCompletionIntegers k) :
    Valued.v (x : w.adicCompletion k) = 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h1 h2
  refine le_antisymm h1 ?_
  have e : Valued.v (x : w.adicCompletion k) * Valued.v ((x⁻¹ : (w.adicCompletion k)ˣ) : w.adicCompletion k) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  by_contra hlt
  push Not at hlt
  have := mul_lt_one_of_lt_of_le hlt h2
  rw [e] at this
  exact lt_irrefl _ this

theorem ideleCharacter_eq_finprod_local (M : (RamanujanSelberg.Ad k)ˣ →* ℂ) (hM : Continuous M) (S : Finset (RamanujanSelberg.Pl k))
    (hS : ∀ w, w ∉ S → ∀ x : (w.adicCompletion k)ˣ, Valued.v (x : w.adicCompletion k) = 1 → M (loc w x) = 1)
    (y : (RamanujanSelberg.Ad k)ˣ) (hy : (y : RamanujanSelberg.Ad k).1 = 1) :
    M y = ∏ᶠ w, M (loc w (ArtinGalois.AutomorphicHeckeAnalysis.Cen2.zc w y)) := by
  set a : ∀ w : RamanujanSelberg.Pl k, (w.adicCompletion k)ˣ := fun w => ArtinGalois.AutomorphicHeckeAnalysis.Cen2.zc w y with ha
  have hB1 : {w : RamanujanSelberg.Pl k | ¬ ((y : RamanujanSelberg.Ad k).2 w ∈ w.adicCompletionIntegers k)}.Finite :=
    Filter.eventually_cofinite.1 (y : RamanujanSelberg.Ad k).2.2
  have hB2 : {w : RamanujanSelberg.Pl k | ¬ (((y⁻¹ : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k).2 w ∈ w.adicCompletionIntegers k)}.Finite :=
    Filter.eventually_cofinite.1 ((y⁻¹ : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k).2.2
  set T : Finset (RamanujanSelberg.Pl k) := S ∪ hB1.toFinset ∪ hB2.toFinset with hT
  have hint : ∀ w, w ∉ T → evF w (y : RamanujanSelberg.Ad k) ∈ w.adicCompletionIntegers k ∧
      evF w ((y⁻¹ : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) ∈ w.adicCompletionIntegers k := by
    intro w hw
    simp only [hT, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hw
    exact ⟨hw.1.2, hw.2⟩
  have hone : ∀ w, w ∉ T → M (loc w (a w)) = 1 := by
    intro w hw
    refine hS w (fun h => hw (by simp [hT, h])) _ (val_one_of _ (hint w hw).1 ?_)
    have : ((a w)⁻¹ : w.adicCompletion k) = evF w ((y⁻¹ : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) := by
      rw [evalFinite_inv]; rfl
    rw [Units.val_inv_eq_inv_val, this]
    exact (hint w hw).2
  have hsupp : Function.mulSupport (fun w => M (loc w (a w))) ⊆ (T : Set (RamanujanSelberg.Pl k)) := by
    intro w hw
    by_contra h
    exact hw (hone w h)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
  set u : Finset (RamanujanSelberg.Pl k) → (RamanujanSelberg.Ad k)ˣ := fun A => ∏ x ∈ A, loc x (a x) with hu
  have hev : ∀ A w, evF w ((u A : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) = if w ∈ A then (a w : w.adicCompletion k) else 1 := by
    intro A w
    split_ifs with h
    · exact evF_prod_loc_of_mem A a h
    · exact evF_prod_loc_of_not_mem A a h
  have ht : Tendsto u atTop (𝓝 y) := by
    refine tendsto_idele (T := (T : Set (RamanujanSelberg.Pl k))) T.finite_toSet (Eventually.of_forall fun A w hw => ?_)
      (fun w hw => hint w hw) (fun w => ?_) (fun v => ?_)
    · rw [evalFinite_inv, hev]
      split_ifs
      · refine ⟨(hint w hw).1, ?_⟩
        have := (hint w hw).2
        rwa [evalFinite_inv] at this
      · simp only [inv_one]
        exact ⟨one_mem _, one_mem _⟩
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop {w}).mono fun A hA => ?_)
      show evF w (y : RamanujanSelberg.Ad k) = evF w ((u A : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k)
      rw [hev, if_pos (hA (Finset.mem_singleton_self w))]
      rfl
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun A => ?_)
      show evI v (y : RamanujanSelberg.Ad k) = evI v ((∏ x ∈ A, loc x (a x) : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k)
      rw [evI_prod_loc_eq_one]
      show (y : RamanujanSelberg.Ad k).1 v = (1 : InfiniteAdeleRing k) v
      rw [hy]
  have h1 : Tendsto (fun A => M (u A)) atTop (𝓝 (M y)) := (hM.tendsto y).comp ht
  have h2 : Tendsto (fun A => M (u A)) atTop (𝓝 (∏ w ∈ T, M (loc w (a w)))) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop T).mono fun A hA => ?_)
    simp only [hu, map_prod]
    exact Finset.prod_subset hA fun w _ hw => hone w hw
  exact tendsto_nhds_unique h1 h2

end ArtinGaloisProofs.GlobalCentralLaw
