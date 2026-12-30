import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedQuotientOnComponent
open Matrix

section CB
variable {R : Type} [CommRing R]

theorem det_mul_rect {m N : ℕ} (A : Matrix (Fin m) (Fin N) R) (B : Matrix (Fin N) (Fin m) R) :
    (A * B).det = ∑ J : Fin m → Fin N, (∏ i, A i (J i)) * (B.submatrix J id).det := by
  have h : A * B = Matrix.of fun i => ∑ j, A i j • B j := by
    ext i k; simp [Matrix.mul_apply, Finset.sum_apply]
  rw [h, Matrix.det]
  have := (detRowAlternating (R := R) (n := Fin m)).toMultilinearMap.map_sum (fun i j => A i j • B j)
  simp only [AlternatingMap.coe_multilinearMap] at this
  erw [this]
  refine Finset.sum_congr rfl fun J _ => ?_
  erw [(detRowAlternating (R := R) (n := Fin m)).toMultilinearMap.map_smul_univ]
  rfl

theorem det_sub_noninj {m N : ℕ} (B : Matrix (Fin N) (Fin m) R) (J : Fin m → Fin N)
    (hJ : ¬ Function.Injective J) : (B.submatrix J id).det = 0 := by
  simp only [Function.Injective, not_forall] at hJ
  obtain ⟨a, b, h1, h2⟩ := hJ
  exact Matrix.det_zero_of_row_eq h2 (by funext k; simp [h1])

theorem cb {m N : ℕ} (A : Matrix (Fin m) (Fin N) R) (B : Matrix (Fin N) (Fin m) R) :
    (A * B).det = ∑ S : {S : Finset (Fin N) // S.card = m},
      (A.submatrix id (S.1.orderEmbOfFin S.2)).det * (B.submatrix (S.1.orderEmbOfFin S.2) id).det := by
  classical
  set F : (Fin m → Fin N) → R := fun J => (∏ i, A i (J i)) * (B.submatrix J id).det with hFdef
  have hF : ∀ J, ¬ Function.Injective J → F J = 0 := fun J hJ => by
    simp only [hFdef, det_sub_noninj B J hJ, mul_zero]
  have hS : ∀ S : {S : Finset (Fin N) // S.card = m},
      (A.submatrix id (S.1.orderEmbOfFin S.2)).det * (B.submatrix (S.1.orderEmbOfFin S.2) id).det =
      ∑ σ : Equiv.Perm (Fin m), F (S.1.orderEmbOfFin S.2 ∘ σ) := by
    intro S
    rw [← Matrix.det_mul, det_mul_rect]
    symm
    refine Finset.sum_of_injOn (fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m)) ?_ ?_ ?_ ?_
    · intro a _ b _ h; exact DFunLike.coe_injective h
    · intro _ _; simp
    · intro K _ hK
      have hK' : ¬ Function.Injective K := by
        intro hinj
        apply hK
        exact ⟨Equiv.ofBijective K (Finite.injective_iff_bijective.1 hinj), by simp, rfl⟩
      have : ¬ Function.Injective (S.1.orderEmbOfFin S.2 ∘ K) := fun h => hK' h.of_comp
      rw [Matrix.submatrix_submatrix, Function.id_comp, det_sub_noninj B _ this, mul_zero]
    · intro σ _
      simp only [hFdef, Matrix.submatrix_submatrix, Matrix.submatrix_apply, id, Function.comp_apply]
      rfl
  rw [det_mul_rect, Finset.sum_congr rfl fun S _ => hS S, ← Fintype.sum_prod_type']
  show ∑ J, F J = _
  symm
  refine Finset.sum_of_injOn (fun x => x.1.1.orderEmbOfFin x.1.2 ∘ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨S, σ⟩ _ ⟨S', σ'⟩ _ h
    simp only at h
    have hr : (S.1 : Set (Fin N)) = S'.1 := by
      have e1 := congrArg Set.range h
      rwa [σ.surjective.range_comp, σ'.surjective.range_comp, Finset.range_orderEmbOfFin,
        Finset.range_orderEmbOfFin] at e1
    have hSS : S = S' := Subtype.ext (Finset.coe_inj.1 hr)
    subst hSS
    have : σ = σ' := Equiv.ext fun a => (S.1.orderEmbOfFin S.2).injective (congrFun h a)
    rw [this]
  · intro _ _; simp
  · intro J _ hJ
    by_contra hne
    have hinj : Function.Injective J := by
      by_contra h; exact hne (hF J h)
    apply hJ
    let S : {S : Finset (Fin N) // S.card = m} :=
      ⟨Finset.univ.image J, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
    let τ : Fin m → Fin m := fun a => (S.1.orderIsoOfFin S.2).symm ⟨J a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    have hτ : Function.Injective τ := by
      intro a b h
      have := congrArg (fun x => ((S.1.orderIsoOfFin S.2) x : Fin N)) h
      simp only [τ, OrderIso.apply_symm_apply] at this
      exact hinj this
    refine ⟨(S, Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)), by simp, ?_⟩
    funext a
    simp only [Function.comp_apply, Equiv.ofBijective_apply, τ]
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  · intro x _; rfl

theorem compound_exteriorPowerMatrix_mul {n : ℕ} (i : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    ArtinGalois.Data.exteriorPowerMatrix₂ i (A * B) = ArtinGalois.Data.exteriorPowerMatrix₂ i A * ArtinGalois.Data.exteriorPowerMatrix₂ i B := by
  ext I J
  simp only [ArtinGalois.Data.exteriorPowerMatrix₂, Matrix.mul_apply]
  rw [show (A * B).submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2) =
      A.submatrix (I.1.orderEmbOfFin I.2) id * B.submatrix id (J.1.orderEmbOfFin J.2) from by
    ext a b; simp [Matrix.mul_apply], cb]
  rfl

theorem compound_exteriorPowerMatrix_one {n : ℕ} (i : ℕ) : ArtinGalois.Data.exteriorPowerMatrix₂ i (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [ArtinGalois.Data.exteriorPowerMatrix₂]
  by_cases h : I = J
  · subst h
    rw [Matrix.one_apply_eq, Matrix.submatrix_one _ (I.1.orderEmbOfFin I.2).injective, Matrix.det_one]
  · rw [Matrix.one_apply_ne h]
    have hne : I.1 ≠ J.1 := fun e => h (Subtype.ext e)
    have hnsub : ¬ I.1 ⊆ J.1 := fun hs => hne (Finset.eq_of_subset_of_card_le hs (by rw [I.2, J.2]))
    obtain ⟨a, ha, haJ⟩ := Finset.not_subset.1 hnsub
    have : a ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact ha
    obtain ⟨r, hr⟩ := this
    refine Matrix.det_eq_zero_of_row_eq_zero r fun c => ?_
    rw [Matrix.submatrix_apply, hr, Matrix.one_apply_ne]
    intro e; apply haJ; rw [e]; exact Finset.orderEmbOfFin_mem _ _ _
end CB

section lam
variable {R : Type} [CommRing R] {n : ℕ}

theorem lam_mul (i : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    ArtinGalois.AutomorphyLiftingGlobalData.lam i (A * B) = ArtinGalois.AutomorphyLiftingGlobalData.lam i A * ArtinGalois.AutomorphyLiftingGlobalData.lam i B := by
  simp only [ArtinGalois.AutomorphyLiftingGlobalData.lam, compound_exteriorPowerMatrix_mul, Matrix.submatrix_mul_equiv]

theorem lam_one (i : ℕ) : ArtinGalois.AutomorphyLiftingGlobalData.lam i (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  simp only [ArtinGalois.AutomorphyLiftingGlobalData.lam, compound_exteriorPowerMatrix_one, Matrix.submatrix_one_equiv]

theorem lam_isUnit (i : ℕ) (M : GL (Fin n) R) : IsUnit (ArtinGalois.AutomorphyLiftingGlobalData.lam i M.val) :=
  ⟨⟨ArtinGalois.AutomorphyLiftingGlobalData.lam i M.val, ArtinGalois.AutomorphyLiftingGlobalData.lam i (M⁻¹).val, by rw [← lam_mul, Units.mul_inv, lam_one],
    by rw [← lam_mul, Units.inv_mul, lam_one]⟩, rfl⟩

theorem lam_map {S : Type} [CommRing S] (f : R →+* S) (i : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    ArtinGalois.AutomorphyLiftingGlobalData.lam i (f.mapMatrix A) = f.mapMatrix (ArtinGalois.AutomorphyLiftingGlobalData.lam i A) := by
  ext a b
  simp only [ArtinGalois.AutomorphyLiftingGlobalData.lam, ArtinGalois.Data.exteriorPowerMatrix₂, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    RingHom.map_det]
  rfl
end lam

end ArtinGaloisProofs.UnramifiedQuotientOnComponent
