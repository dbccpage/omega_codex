import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.PermutationResolutions.Defs
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.PermutationDirectSum

open CategoryTheory Limits

variable {k Γ : Type} [CommRing k] [Group Γ] {ι : Type} (F : ι → Rep.{0} k Γ)

noncomputable def proj (m : ι) : (∐ F) ⟶ F m := by
  classical
  exact Sigma.desc fun i => if h : i = m then eqToHom (congrArg F h) else 0

lemma iota_proj_self (m : ι) : Sigma.ι F m ≫ proj F m = 𝟙 (F m) := by
  simp [proj]

lemma iota_proj_ne {i m : ι} (h : i ≠ m) : Sigma.ι F i ≫ proj F m = 0 := by
  simp [proj, h]

noncomputable def part (m : ι) (a : (∐ F : Rep k Γ)) : (∐ F : Rep k Γ) :=
  (proj F m ≫ Sigma.ι F m).hom a

lemma exists_finite_sum (a : (∐ F : Rep k Γ)) :
    ∃ S : Finset ι, ∀ T : Finset ι, S ⊆ T → ∑ m ∈ T, part F m a = a := by
  classical
  let W : Submodule k (∐ F : Rep k Γ) :=
    { carrier := {a : (∐ F : Rep k Γ) | ∃ S : Finset ι, ∀ T : Finset ι, S ⊆ T → ∑ m ∈ T, part F m a = a}
      zero_mem' := ⟨∅, fun T _ => by simp [part]⟩
      add_mem' := by
        rintro a b ⟨S, hS⟩ ⟨S', hS'⟩
        refine ⟨S ∪ S', fun T hT => ?_⟩
        simp only [part, map_add, Finset.sum_add_distrib] at hS hS' ⊢
        rw [hS T (Finset.union_subset_left hT), hS' T (Finset.union_subset_right hT)]
      smul_mem' := by
        rintro c a ⟨S, hS⟩
        refine ⟨S, fun T hT => ?_⟩
        simp only [part, map_smul, ← Finset.smul_sum] at hS ⊢
        rw [hS T hT] }
  have hgen : ∀ (i : ι) (b : F i), (Sigma.ι F i).hom b ∈ W := by
    intro i b
    refine ⟨{i}, fun T hT => ?_⟩
    rw [Finset.sum_eq_single i]
    · change ((Sigma.ι F i ≫ proj F i) ≫ Sigma.ι F i).hom b = _
      rw [iota_proj_self, Category.id_comp]
    · intro m _ hm
      change ((Sigma.ι F i ≫ proj F m) ≫ Sigma.ι F m).hom b = _
      rw [iota_proj_ne F (Ne.symm hm), zero_comp]
      rfl
    · intro hi
      exact absurd (hT (Finset.mem_singleton_self i)) hi
  let M : ModuleCat k := (forget₂ (Rep.{0} k Γ) (ModuleCat k)).obj (∐ F)
  let q : M ⟶ ModuleCat.of k (_ ⧸ W) := ModuleCat.ofHom W.mkQ
  have hq : q = 0 := by
    refine (isColimitOfPreserves (forget₂ (Rep.{0} k Γ) (ModuleCat k))
      (coproductIsCoproduct F)).hom_ext fun j => ?_
    ext b
    exact (Submodule.Quotient.mk_eq_zero W).2 (hgen j.as b)
  have h : W.mkQ a = 0 := congrArg (fun f : M ⟶ ModuleCat.of k (_ ⧸ W) => f.hom a) hq
  exact (Submodule.Quotient.mk_eq_zero W).1 h

lemma chain_finite_sum {n : ℕ} (x : (groupHomology.inhomogeneousChains (∐ F)).X n) :
    ∃ S : Finset ι, ∀ T : Finset ι, S ⊆ T → ∑ m ∈ T,
      (groupHomology.chainsMap (MonoidHom.id Γ) (proj F m ≫ Sigma.ι F m)).f n x = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨∅, fun T _ => Finset.sum_eq_zero fun m _ => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨S', hS'⟩ := hy
    refine ⟨S ∪ S', fun T hT => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hS T (Finset.union_subset_left hT), hS' T (Finset.union_subset_right hT)]
  | single g a =>
    obtain ⟨S, hS⟩ := exists_finite_sum F a
    refine ⟨S, fun T hT => ?_⟩
    refine (Finset.sum_congr rfl fun m _ => groupHomology.chainsMap_f_single _ _ n g a).trans ?_
    exact (Finsupp.single_finsetSum T _ _).symm.trans (congrArg _ (hS T hT))

lemma isZero_coprod (j : ℕ) (h : ∀ m : ι, IsZero (groupHomology (F m) j)) :
    IsZero (groupHomology (∐ F) j) := by
  classical
  have : Subsingleton (groupHomology (∐ F) j) := by
    refine subsingleton_of_forall_eq 0 fun c => ?_
    induction c using groupHomology_induction_on with
    | h z =>
      obtain ⟨S, hS⟩ := chain_finite_sum F ((groupHomology.iCycles (∐ F) j) z)
      have hz : z = ∑ m ∈ S,
          groupHomology.cyclesMap (MonoidHom.id Γ) (proj F m ≫ Sigma.ι F m) j z := by
        apply (ModuleCat.mono_iff_injective (groupHomology.iCycles (∐ F) j)).1 inferInstance
        rw [map_sum]
        refine (hS S subset_rfl).symm.trans (Finset.sum_congr rfl fun m _ => ?_)
        exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
          (groupHomology.chainsMap (MonoidHom.id Γ) (proj F m ≫ Sigma.ι F m)) j) z).symm
      rw [hz, map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hm : groupHomology.map (MonoidHom.id Γ) (proj F m ≫ Sigma.ι F m) j = 0 := by
        have e : (groupHomology.functor k Γ j).map (proj F m ≫ Sigma.ι F m) = 0 := by
          have e' : (groupHomology.functor k Γ j).map (proj F m) = 0 := (h m).eq_of_tgt _ _
          rw [Functor.map_comp, e', zero_comp]
        exact e
      rw [← groupHomology.π_map_apply, hm]
      rfl
  exact ModuleCat.isZero_of_subsingleton _

end ArtinAllFieldsLemmas.PermutationDirectSum

theorem ArtinAllFieldsProofs.Dim.actSum_holds : ArtinAllFieldsProofs.Dim.ActSum := by
  unfold ArtinAllFieldsProofs.Dim.ActSum
  intro Γ _ ι F b hF j hj
  exact ArtinAllFieldsLemmas.PermutationDirectSum.isZero_coprod F j fun m => hF m j hj
