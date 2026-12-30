import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.ConstituentFamily
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Polynomial NumberField
noncomputable section
namespace ArtinGaloisProofs.ArtinFamilyOperations
open DworkFamily.St (Qb AbsGaloisRat Fld Gal)
open LocalCorrespondence (lf WD)

theorem multiset_card_finset_sum₂ {α ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

theorem multiset_map_finset_sum₁₅ {α β ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

theorem multiset_sum_finset_sum₂ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Multiset ℂ) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih]

theorem clause4 (F : Fld) [NumberField F] (n : ℕ) (ρ : AbsGaloisRat → GL (Fin n) ℂ) (A : ArtinGalois.Par.Fam F)
    (hρ : ArtinGalois.Aut.ArtinRep F ρ) (hA : ArtinGalois.Par.OfArtin F ρ A) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (σ : ∀ i, AbsGaloisRat → GL (Fin (d i)) ℂ) (B : Fin k → ArtinGalois.Par.Fam F),
      (∀ i, ArtinGalois.Aut.ArtinRep F (σ i) ∧ ArtinGalois.Aut.ArtinIrr F (σ i) ∧ ArtinGalois.Par.OfArtin F (σ i) (B i)) ∧
      ArtinGalois.Par.SumEq (fun _ : Unit => A) B ∧ ∀ g ∈ Gal F, (ρ g).val.trace = ∑ i, (σ i g).val.trace := by
  classical
  obtain ⟨L, hL, htr⟩ := exists_irreducible_artin_decomposition hρ
  have hB : ∀ p ∈ L, ∃ B : ArtinGalois.Par.Fam F, ArtinGalois.Par.OfArtin F p.2 B := fun p hp =>
    mkFam hρ A hA p.2 (hL p hp).1 (hL p hp).2.2
  haveI : Nonempty (ArtinGalois.Par.Fam F) := ⟨A⟩
  choose! Bf hBf using hB
  have htr' : ∀ g ∈ Gal F, (ρ g).val.trace = ∑ i : Fin L.length, (L[i.1].2 g).val.trace := fun g hg => by
    rw [htr g hg, Fin.sum_univ_fun_getElem L (fun p => (p.2 g).val.trace)]
  have hdim : n = ∑ i : Fin L.length, L[i.1].1 := by
    have := htr' 1 (one_mem _)
    rw [rho_one hρ] at this
    simp only [Units.val_one, Matrix.trace_one, Fintype.card_fin] at this
    have e : ∀ i : Fin L.length, (L[i.1].2 1).val.trace = (L[i.1].1 : ℂ) := fun i => by
      rw [rho_one (hL _ (List.getElem_mem _)).1, Units.val_one, Matrix.trace_one, Fintype.card_fin]
    simp only [e] at this
    exact_mod_cast this
  refine ⟨L.length, fun i => L[i.1].1, fun i => L[i.1].2, fun i => Bf L[i.1],
    fun i => ⟨(hL _ (List.getElem_mem _)).1, (hL _ (List.getElem_mem _)).2.1, hBf _ (List.getElem_mem _)⟩,
    ⟨?_, ?_, ?_⟩, htr'⟩
  · intro v
    funext w
    obtain ⟨i0, hi0⟩ := exists_over v
    obtain ⟨g, hg⟩ := exists_img v i0 w
    have hgF := img_gal hi0 hg
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.sum_apply]
    rw [(hA.2.1 v i0 hi0).2 w g hg, htr' g hgF]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (((hBf _ (List.getElem_mem _)).2.1 v i0 hi0).2 w g hg).symm
  · intro w hw
    obtain ⟨c, j, hc, hcj, hwj⟩ := exists_cc F w hw
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [hA.2.2.1 w hw c j hc hcj hwj]
    have e : ∀ i : Fin L.length, (Bf L[i.1]).re w hw = (L[i.1].2 c).val.charpoly.roots.map f0 := fun i =>
      (hBf _ (List.getElem_mem _)).2.2.1 w hw c j hc hcj hwj
    simp only [e]
    rw [← multiset_map_finset_sum₁₅]
    show Multiset.map f0 _ = Multiset.map f0 _
    congr 1
    refine multiset_sign_eq_of_card_of_sum _ _ (charpoly_root_eq_one_or_neg_one _ (rho_inv hρ hc hcj)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hz
      exact charpoly_root_eq_one_or_neg_one _ (rho_inv (hL _ (List.getElem_mem _)).1 hc hcj) z hi
    · rw [roots_card, multiset_card_finset_sum₂]
      simp only [roots_card]
      exact hdim
    · rw [roots_sum, multiset_sum_finset_sum₂]
      simp only [roots_sum]
      exact htr' c hc
  · intro w hw
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [hA.2.2.2 w hw]
    have e : ∀ i : Fin L.length, (Bf L[i.1]).co w hw = Multiset.replicate L[i.1].1 ((0 : ℤ), (0 : ℂ)) := fun i =>
      (hBf _ (List.getElem_mem _)).2.2.2 w hw
    simp only [e]
    symm
    refine Multiset.eq_replicate.2 ⟨?_, fun b hb => ?_⟩
    · rw [multiset_card_finset_sum₂]
      simp only [Multiset.card_replicate]
      exact hdim.symm
    · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hb
      exact Multiset.eq_of_mem_replicate hi
end ArtinGaloisProofs.ArtinFamilyOperations
