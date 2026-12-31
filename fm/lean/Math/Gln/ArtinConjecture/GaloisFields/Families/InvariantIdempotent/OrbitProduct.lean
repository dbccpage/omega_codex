import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.OrbitRepresentatives
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.IdempotentChainMapExistence
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

section tone
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {R : Type} [CommRing R] {σ : bS D c →+* R}
  {C : Cx D c H} {r : ℕ → ℕ}

theorem tOne_split (hLG : GaloisActsOnHeckeAlgebra) (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (hyp : C.FamilyComplexHypotheses) (t0 : List (bT D c × R)) :
    ∃ Y : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R, IsChain (C.baseChangedDifferential σ r) Y ∧
      ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (tOne hLG t0)) (fun i => C.opE σ r t0 i * Y i) := by
  classical
  have hκ0 : ActRel (D := D) (c := c) 1 ∈ galoisActionClasses hLG D c := mem_galoisActionClasses hLG (galK_one D)
  have hperm : ((galoisActionClasses hLG D c).toList).Perm (ActRel 1 :: ((galoisActionClasses hLG D c).toList).erase (ActRel 1)) :=
    List.perm_cons_erase (Finset.mem_toList.2 hκ0)
  have h1 := prodL_perm hP hpat (C := C) (hperm.map (lK t0))
  refine ⟨C.opE σ r (prodL ((((galoisActionClasses hLG D c).toList).erase (ActRel 1)).map (lK t0))), isChain_opE hP hpat _, ?_⟩
  refine chainHomotopic_of_homotopic_of_homotopic _ h1 ?_
  rw [List.map_cons, prodL]
  refine chainHomotopic_of_homotopic_of_homotopic _ (opE_mulL_homotopic_mul hP hpat _ _) (chainHomotopic_mul_right _ _ (isChain_opE hP hpat _) ?_)
  have hrel : IsConjugateList 1 t0 (lK t0 (ActRel 1)) := isConjugateList_of_actRel_eq (actionClassRepresentative_spec hLG hκ0).2 (isConjugateList_actionClassRepresentative hLG t0 hκ0)
  have e1 := gR_mul_opE_homotopic_of_isConjugateList hP hpat hyp (galK_one D) (C := C) hrel
  have hg1 := gR_homotopic_one_of_mem_gal hP hpat hyp (C := C) (g := 1) (DworkFamily.St.Gal D.K).one_mem
  have hX := isChain_opE hP hpat (C := C) t0
  have e2 : ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.gR σ r 1 i * C.opE σ r t0 i) (fun i => C.opE σ r t0 i * C.gR σ r 1 i) := by
    have a1 := chainHomotopic_mul_right _ (C.opE σ r t0) hX hg1
    have a2 := chainHomotopic_mul_left _ (C.opE σ r t0) hX hg1
    exact chainHomotopic_of_homotopic_of_homotopic _ a1 (chainHomotopic_of_homotopic_of_homotopic _ (chainHomotopic_of_eq _ (by funext i; simp)) (chainHomotopic_comm_imp _ a2))
  exact conj_unique hP hpat hyp (galK_one D) (isChain_opE hP hpat _) hX e1 e2

theorem yE_tOne_eq_pow (hLG : GaloisActsOnHeckeAlgebra) {K : Type} [Field K] (ρ : R →+* K) (y : bT D c →+* K)
    (hinv : ∀ γ, GalK D γ → InvAt γ y) (t0 : List (bT D c × R)) :
    yE ρ y (tOne hLG t0) = yE ρ y t0 ^ (galoisActionClasses hLG D c).toList.length := by
  unfold tOne
  rw [yE_prodL_eq_prod]
  have key : ∀ L : List (bT D c → bT D c → Prop), (∀ κ ∈ L, κ ∈ galoisActionClasses hLG D c) →
      ((L.map (lK t0)).map (yE ρ y)).prod = yE ρ y t0 ^ L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons κ L ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, ih (fun κ' h => hL κ' (List.mem_cons_of_mem _ h)),
        List.length_cons, pow_succ']
      have hk := hL κ (List.mem_cons.2 (Or.inl rfl))
      rw [yE_eq_of_relL ρ y (hinv _ (actionClassRepresentative_spec hLG hk).1) (isConjugateList_actionClassRepresentative hLG t0 hk)]
  exact key _ fun κ h => Finset.mem_toList.1 h

theorem tOne_inv (hLG : GaloisActsOnHeckeAlgebra) (hP : PatternMatrixRingHom) (hpat : C.HasRankPattern σ r) (hyp : C.FamilyComplexHypotheses) (t0 : List (bT D c × R))
    {γ : AbsGaloisRat} (hγ : GalK D γ) :
    ChainHomotopic (C.baseChangedDifferential σ r) (fun i => C.gR σ r γ i * C.opE σ r (tOne hLG t0) i)
      (fun i => C.opE σ r (tOne hLG t0) i * C.gR σ r γ i) := by
  classical
  unfold tOne
  set L := (galoisActionClasses hLG D c).toList with hL
  let f : (bT D c → bT D c → Prop) → (bT D c → bT D c → Prop) := fun κ => ActRel (γ * actionClassRepresentative κ)
  have hex : ∀ t : bT D c, ∃ t', ActRel γ t t' := fun t => (hLG B D c).2.1 γ t hγ
  have ha : IsConjugateList γ (prodL (L.map (lK t0))) (prodL (L.map fun κ => conjugateList γ (lK t0 κ))) := by
    apply isConjugateList_prodL
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun κ _ => isConjugateList_conjugateList hex _
  have h1 := gR_mul_opE_homotopic_of_isConjugateList hP hpat hyp hγ (C := C) ha
  have hmemf : ∀ κ ∈ galoisActionClasses hLG D c, f κ ∈ galoisActionClasses hLG D c := fun κ hκ =>
    mem_galoisActionClasses hLG (galK_mul hγ (actionClassRepresentative_spec hLG hκ).1)
  have hinj : ∀ κ ∈ galoisActionClasses hLG D c, ∀ κ' ∈ galoisActionClasses hLG D c, f κ = f κ' → κ = κ' := by
    intro κ hκ κ' hκ' he
    have hs := actionClassRepresentative_spec hLG hκ
    have hs' := actionClassRepresentative_spec hLG hκ'
    have e : ActRel (D := D) (c := c) (γ⁻¹ * (γ * actionClassRepresentative κ)) = ActRel (γ⁻¹ * (γ * actionClassRepresentative κ')) := by
      funext t t''
      apply propext
      rw [(hLG B D c).1 _ _ (galK_inv hγ) (galK_mul hγ hs.1), (hLG B D c).1 _ _ (galK_inv hγ) (galK_mul hγ hs'.1)]
      have he' : ActRel (D := D) (c := c) (γ * actionClassRepresentative κ) = ActRel (γ * actionClassRepresentative κ') := he
      rw [he']
    simp only [inv_mul_cancel_left] at e
    exact hs.2.symm.trans (e.trans hs'.2)
  have hstep : ∀ κ ∈ galoisActionClasses hLG D c,
      ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (conjugateList γ (lK t0 κ))) (C.opE σ r (lK t0 (f κ))) := by
    intro κ hκ
    have hs := actionClassRepresentative_spec hLG hκ
    have hg := galK_mul hγ hs.1
    have r1 : IsConjugateList (γ * actionClassRepresentative κ) t0 (conjugateList γ (lK t0 κ)) :=
      isConjugateList_trans hLG hγ hs.1 (isConjugateList_actionClassRepresentative hLG t0 hκ) (isConjugateList_conjugateList hex _)
    have hfκ := actionClassRepresentative_spec hLG (hmemf κ hκ)
    have r2 : IsConjugateList (γ * actionClassRepresentative κ) t0 (lK t0 (f κ)) := isConjugateList_of_actRel_eq hfκ.2 (isConjugateList_actionClassRepresentative hLG t0 (hmemf κ hκ))
    exact conj_unique hP hpat hyp hg (isChain_opE hP hpat _) (isChain_opE hP hpat _)
      (gR_mul_opE_homotopic_of_isConjugateList hP hpat hyp hg r1) (gR_mul_opE_homotopic_of_isConjugateList hP hpat hyp hg r2)
  have hperm : (L.map f).Perm L := by
    have hnd : L.Nodup := Finset.nodup_toList _
    have hnd' : (L.map f).Nodup := hnd.map_on (fun κ hκ κ' hκ' he =>
      hinj κ (Finset.mem_toList.1 hκ) κ' (Finset.mem_toList.1 hκ') he)
    refine (List.perm_ext_iff_of_nodup hnd' hnd).2 fun κ => ?_
    constructor
    · intro h
      obtain ⟨κ1, h1, rfl⟩ := List.mem_map.1 h
      exact Finset.mem_toList.2 (hmemf _ (Finset.mem_toList.1 h1))
    · intro h
      have himg : (galoisActionClasses hLG D c).image f = galoisActionClasses hLG D c := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨κ1, h1, rfl⟩ := Finset.mem_image.1 hx
          exact hmemf _ h1
        · exact (Finset.card_image_of_injOn (by intro a ha b hb he; exact hinj a ha b hb he)).ge
      have : κ ∈ (galoisActionClasses hLG D c).image f := by rw [himg]; exact Finset.mem_toList.1 h
      obtain ⟨κ1, h1, rfl⟩ := Finset.mem_image.1 this
      exact List.mem_map.2 ⟨κ1, Finset.mem_toList.2 h1, rfl⟩
  have hc : ChainHomotopic (C.baseChangedDifferential σ r) (C.opE σ r (prodL (L.map fun κ => conjugateList γ (lK t0 κ))))
      (C.opE σ r (prodL ((L.map f).map (lK t0)))) := by
    apply prodL_congr hP hpat
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun κ hκ => hstep κ (Finset.mem_toList.1 hκ)
  have hd := prodL_perm hP hpat (C := C) (hperm.map (lK t0))
  exact chainHomotopic_of_homotopic_of_homotopic _ h1 (chainHomotopic_mul_right _ _ (isChain_gR hP hpat γ) (chainHomotopic_of_homotopic_of_homotopic _ hc hd))

end tone
end ArtinGaloisProofs.IdempotentChainMapExistence
