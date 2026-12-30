import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount
open scoped TensorProduct
namespace ArtinAllFieldsProofs.UnipotentResidualBasis.Flag
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def conjugateRep₄ {G : Type*} {R : Type*} [CommRing R] (A : GL (Fin n) R) (f : G → GL (Fin n) R) : G → GL (Fin n) R :=
  fun g => A * f g * A⁻¹

theorem det_sub_mul {R : Type*} [CommRing R] {i : ℕ} (A B : Matrix (Fin n) (Fin n) R) (a b : Fin i → Fin n) :
    ((A * B).submatrix a b).det = ∑ K : { K : Finset (Fin n) // K.card = i },
      (A.submatrix a (K.1.orderEmbOfFin K.2)).det * (B.submatrix (K.1.orderEmbOfFin K.2) b).det := by
  classical
  have e : ((A * B).submatrix a b).det = ∑ g : Fin i → Fin n, (A.submatrix a g).det * ∏ j, B (g j) (b j) := by
    have e' : ((A * B).submatrix a b)ᵀ = (fun j => ∑ k, B k (b j) • fun l => A (a l) k : Fin i → Fin i → R) := by
      ext j l; simp [mul_apply, mul_comm]
    rw [← det_transpose, e']
    have := (detRowAlternating (n := Fin i) (R := R)).toMultilinearMap.map_sum (fun j k => B k (b j) • fun l => A (a l) k)
    refine this.trans (Finset.sum_congr rfl fun g _ => ?_)
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm, ← det_transpose (A.submatrix a g)]
    rfl
  rw [e, ← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective]
  have z : ∑ g ∈ Finset.univ.filter (fun g : Fin i → Fin n => ¬ Function.Injective g),
      (A.submatrix a g).det * ∏ j, B (g j) (b j) = 0 := by
    refine Finset.sum_eq_zero fun g hg => ?_
    obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.1 (Finset.mem_filter.1 hg).2
    rw [det_zero_of_column_eq hne (fun l => by simp [hxy]), zero_mul]
  rw [z, add_zero]
  have s : ∀ K : { K : Finset (Fin n) // K.card = i },
      (A.submatrix a (K.1.orderEmbOfFin K.2)).det * (B.submatrix (K.1.orderEmbOfFin K.2) b).det =
        ∑ σ : Equiv.Perm (Fin i), (A.submatrix a (K.1.orderEmbOfFin K.2 ∘ σ)).det *
          ∏ j, B (K.1.orderEmbOfFin K.2 (σ j)) (b j) := by
    intro K
    rw [det_apply' (B.submatrix (K.1.orderEmbOfFin K.2) b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show A.submatrix a (K.1.orderEmbOfFin K.2 ∘ σ) = (A.submatrix a (K.1.orderEmbOfFin K.2)).submatrix id σ from rfl,
      det_permute']
    simp only [submatrix_apply]
    ring
  simp only [s]
  rw [← Fintype.sum_prod_type (f := fun x : { K : Finset (Fin n) // K.card = i } × Equiv.Perm (Fin i) =>
    (A.submatrix a (x.1.1.orderEmbOfFin x.1.2 ∘ x.2)).det * ∏ j, B (x.1.1.orderEmbOfFin x.1.2 (x.2 j)) (b j))]
  symm
  refine Finset.sum_bij (fun x _ => x.1.1.orderEmbOfFin x.1.2 ∘ x.2) ?_ ?_ ?_ ?_
  · exact fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (x.1.1.orderEmbOfFin x.1.2).injective.comp x.2.injective⟩
  · rintro ⟨K, σ⟩ - ⟨K', σ'⟩ - h
    have hK : K = K' := by
      refine Subtype.ext (Finset.coe_injective ?_)
      have := congrArg Set.range h
      rwa [σ.surjective.range_comp, σ'.surjective.range_comp, Finset.range_orderEmbOfFin,
        Finset.range_orderEmbOfFin] at this
    subst hK
    exact Prod.ext rfl (Equiv.ext fun j => (K.1.orderEmbOfFin K.2).injective (congrFun h j))
  · intro g hg
    have hi := (Finset.mem_filter.1 hg).2
    let K : { K : Finset (Fin n) // K.card = i } := ⟨Finset.univ.image g, by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]⟩
    have m : ∀ j, ∃ l, K.1.orderEmbOfFin K.2 l = g j := fun j => by
      have : g j ∈ Set.range (K.1.orderEmbOfFin K.2) := by
        rw [Finset.range_orderEmbOfFin]; simp [K]
      exact this
    choose l hl using m
    have li : Function.Injective l := fun x y h => hi (by rw [← hl x, ← hl y, h])
    exact ⟨(K, Equiv.ofBijective l (Finite.injective_iff_bijective.1 li)), Finset.mem_univ _, funext hl⟩
  · exact fun x _ => rfl

theorem exteriorPowerMatrix_mul₂ {R : Type} [CommRing R] (i : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    ArtinGalois.Data.exteriorPowerMatrix₂ i (A * B) = ArtinGalois.Data.exteriorPowerMatrix₂ i A * ArtinGalois.Data.exteriorPowerMatrix₂ i B := by
  ext I J
  simp only [Matrix.mul_apply, ArtinGalois.Data.exteriorPowerMatrix₂]
  exact det_sub_mul A B _ _

theorem exteriorPowerMatrix_one₂ {R : Type} [CommRing R] (i : ℕ) : ArtinGalois.Data.exteriorPowerMatrix₂ i (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext I J
  simp only [ArtinGalois.Data.exteriorPowerMatrix₂]
  by_cases h : I = J
  · subst h
    rw [submatrix_one _ (I.1.orderEmbOfFin _).injective, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    obtain ⟨x, xI, xJ⟩ : ∃ x ∈ I.1, x ∉ J.1 := Finset.not_subset.1 fun s =>
      h (Subtype.ext (Finset.eq_of_subset_of_card_le s (by rw [I.2, J.2])))
    have : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact xI
    obtain ⟨l, rfl⟩ := this
    refine det_eq_zero_of_row_eq_zero l fun j => ?_
    rw [submatrix_apply, one_apply_ne]
    exact fun e => xJ (e ▸ J.1.orderEmbOfFin_mem J.2 j)

theorem isUnit_exteriorPowerMatrix_val {R : Type} [CommRing R] (i : ℕ) (A : GL (Fin n) R) : IsUnit (ArtinGalois.Data.exteriorPowerMatrix₂ i A.val) :=
  IsUnit.of_mul_eq_one (ArtinGalois.Data.exteriorPowerMatrix₂ i A⁻¹.val) (by rw [← exteriorPowerMatrix_mul₂, ← Units.val_mul, mul_inv_cancel, Units.val_one, exteriorPowerMatrix_one₂])

section
variable {K T : Type} [Field K] [CommRing T] [Algebra K T]

def baseChangeUnit (A : GL (Fin n) K) : GL (Fin n) T :=
  Units.map (RingHom.mapMatrix (algebraMap K T)).toMonoidHom A

theorem baseChangeUnit_mul_val (A : GL (Fin n) K) (W : GL (Fin n) T) :
    (baseChangeUnit A * W).val = A.val.map (algebraMap K T) * W.val := rfl

theorem map_fix (φ : T →ₐ[K] T) (A : Matrix (Fin n) (Fin n) K) : (A.map (algebraMap K T)).map φ = A.map (algebraMap K T) := by
  ext i j; exact φ.commutes _

theorem act_conj (φ : T →ₐ[K] T) (A r : GL (Fin n) K) (W : Matrix (Fin n) (Fin n) T) :
    (A * r * A⁻¹).val.map (algebraMap K T) * (A.val.map (algebraMap K T) * W).map φ =
      A.val.map (algebraMap K T) * (r.val.map (algebraMap K T) * W.map φ) := by
  rw [Matrix.map_mul, map_fix, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul]
  have : A⁻¹.val.map (algebraMap K T) * A.val.map (algebraMap K T) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [mul_assoc]
  rw [← mul_assoc (A⁻¹.val.map _), this, one_mul]

def lmap (A : GL (Fin n) K) : (Fin n → T) ≃ₗ[K] (Fin n → T) where
  toFun x := A.val.map (algebraMap K T) *ᵥ x
  invFun x := A⁻¹.val.map (algebraMap K T) *ᵥ x
  map_add' x y := mulVec_add _ x y
  map_smul' a x := mulVec_smul _ a x
  left_inv x := by
    beta_reduce
    rw [mulVec_mulVec, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  right_inv x := by
    beta_reduce
    rw [mulVec_mulVec, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

theorem vec_conj (φ : T →ₐ[K] T) (A r : GL (Fin n) K) (c : K) (x : Fin n → T) :
    (c • (A * r * A⁻¹).val.map (algebraMap K T) *ᵥ fun l => φ (lmap A x l)) =
      lmap A (c • r.val.map (algebraMap K T) *ᵥ fun l => φ (x l)) := by
  have e : (fun l => φ (lmap A x l)) = A.val.map (algebraMap K T) *ᵥ fun l => φ (x l) := by
    ext l
    show φ (∑ k, algebraMap K T (A.val l k) * x k) = ∑ k, algebraMap K T (A.val l k) * φ (x k)
    simp [map_sum]
  have e2 : A.val * r.val = (A * r * A⁻¹).val * A.val := by rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  rw [e, map_smul]
  show _ = c • (A.val.map (algebraMap K T) *ᵥ (r.val.map (algebraMap K T) *ᵥ _))
  rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, e2]

theorem sc_conj (A : GL (Fin n) K) (a : K) (u : T) (x : Fin n → T) (h : ∀ l, a • x l = u * x l) (l : Fin n) :
    a • lmap A x l = u * lmap A x l := by
  show a • ∑ k, algebraMap K T (A.val l k) * x k = u * ∑ k, algebraMap K T (A.val l k) * x k
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_smul_comm, h k, mul_left_comm]

theorem pow_conj (φ : T →ₐ[K] T) (m : ℕ) (A : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin n) (Fin n) T) :
    (A.map (algebraMap K T) * X).map (⇑φ)^[m] = A.map (algebraMap K T) * X.map (⇑φ)^[m] := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ∀ Y : Matrix (Fin n) (Fin n) T, Y.map (⇑φ)^[m + 1] = (Y.map (⇑φ)^[m]).map φ := fun Y => by
      ext i j; simp only [Matrix.map_apply, Function.iterate_succ_apply']
    rw [e, e, ih, Matrix.map_mul, map_fix]

theorem lin_conj (L : T →ₗ[K] T) (A : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin n) (Fin n) T) :
    (A.map (algebraMap K T) * X).map L = A.map (algebraMap K T) * X.map L := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, ← Algebra.smul_def, map_smul]
end

theorem isRepL_conj {H : Subgroup (DworkFamily.St.Γ p)} {ρ : DworkFamily.St.LocalGaloisMatrixFunction p n} (A) (h : DworkFamily.St.IsContinuousRepOnOpenSubgroup H ρ) :
    DworkFamily.St.IsContinuousRepOnOpenSubgroup H (conjugateRep₄ A ρ) := by
  refine ⟨h.1, fun a ha b hb => ?_, ?_⟩
  · simp only [conjugateRep₄, h.2.1 a ha b hb]; simp [mul_assoc]
  · simp only [conjugateRep₄, Units.val_mul]
    exact (continuousOn_const.mul h.2.2).mul continuousOn_const

theorem crys_conj {H : Subgroup (DworkFamily.St.Γ p)} {ρ : DworkFamily.St.LocalGaloisMatrixFunction p n} (A : GL (Fin n) (DworkFamily.St.PadicAlgClosure p)) (h : DworkFamily.St.IsCrystallineRep H ρ) :
    DworkFamily.St.IsCrystallineRep H (conjugateRep₄ A ρ) := by
  obtain ⟨hρ, W, hW⟩ := h
  refine ⟨isRepL_conj A hρ, baseChangeUnit A * W, fun g hg => ?_⟩
  have h := hW g hg
  unfold DworkFamily.St.act at h ⊢
  rw [baseChangeUnit_mul_val, conjugateRep₄, act_conj (DworkFamily.St.baseChangeAlgHom (DworkFamily.St.σB g)) A (ρ g) W.val, h]

theorem ht_conj {H : Subgroup (DworkFamily.St.Γ p)} {ρ : DworkFamily.St.LocalGaloisMatrixFunction p n} {γ : DworkFamily.St.Γ p} {M : Multiset ℤ}
    (A : GL (Fin n) (DworkFamily.St.PadicAlgClosure p)) (h : DworkFamily.St.HasHodgeTateWeightMultiset H ρ γ M) : DworkFamily.St.HasHodgeTateWeightMultiset H (conjugateRep₄ A ρ) γ M := by
  intro i
  have st : ∀ (B : GL (Fin n) (DworkFamily.St.PadicAlgClosure p)) (ρ : DworkFamily.St.LocalGaloisMatrixFunction p n), ∀ x ∈ DworkFamily.St.HodgeTateSpace H ρ γ i,
      lmap B x ∈ DworkFamily.St.HodgeTateSpace H (conjugateRep₄ B ρ) γ i := by
    rintro B ρ x ⟨h1, h2⟩
    exact ⟨fun g hg => (vec_conj (DworkFamily.St.baseChangeAlgHom (DworkFamily.St.σCa g)) B (ρ g) _ x).trans (congrArg _ (h1 g hg)),
      fun a ha l => sc_conj B _ _ x (h2 a ha) l⟩
  have hm : (DworkFamily.St.HodgeTateSpace H ρ γ i).map (lmap A).toLinearMap = DworkFamily.St.HodgeTateSpace H (conjugateRep₄ A ρ) γ i := by
    refine le_antisymm ?_ fun x hx => ⟨(lmap A).symm x, ?_, (lmap A).apply_symm_apply x⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact st A ρ x hx
    · have e : conjugateRep₄ A⁻¹ (conjugateRep₄ A ρ) = ρ := funext fun g => by simp [conjugateRep₄, mul_assoc]
      have h' := st A⁻¹ _ x hx
      rw [e] at h'
      exact h'
  rw [h i, ← hm]
  exact LinearEquiv.finrank_eq ((lmap A).submoduleMap _)

theorem isRepL_conj' {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} (A) (h : PadicHodge.IsRepL H ρ) :
    PadicHodge.IsRepL H (conjugateRep₄ A ρ) := by
  refine ⟨h.1, fun a ha b hb => ?_, ?_⟩
  · simp only [conjugateRep₄, h.2.1 a ha b hb]; simp [mul_assoc]
  · simp only [conjugateRep₄, Units.val_mul]
    exact (continuousOn_const.mul h.2.2).mul continuousOn_const

theorem crys_conj' {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} (A : GL (Fin n) (PadicHodge.Qp p)) (h : PadicHodge.Crys H ρ) :
    PadicHodge.Crys H (conjugateRep₄ A ρ) := by
  obtain ⟨hρ, W, hW⟩ := h
  refine ⟨isRepL_conj' A hρ, baseChangeUnit A * W, fun g hg => ?_⟩
  have h := hW g hg
  unfold PadicHodge.act at h ⊢
  rw [baseChangeUnit_mul_val, conjugateRep₄, act_conj (PadicHodge.algClosureTensorMap (PadicHodge.σB g)) A (ρ g) W.val, h]

theorem ht_conj' {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {γ : PadicHodge.Γ p} {M : Multiset ℤ}
    (A : GL (Fin n) (PadicHodge.Qp p)) (h : PadicHodge.HasHT H ρ γ M) : PadicHodge.HasHT H (conjugateRep₄ A ρ) γ M := by
  intro i
  have st : ∀ (B : GL (Fin n) (PadicHodge.Qp p)) (ρ : PadicHodge.LRep p n), ∀ x ∈ PadicHodge.HodgeTateSpace H ρ γ i,
      lmap B x ∈ PadicHodge.HodgeTateSpace H (conjugateRep₄ B ρ) γ i := by
    rintro B ρ x ⟨h1, h2⟩
    exact ⟨fun g hg => (vec_conj (PadicHodge.algClosureTensorMap (PadicHodge.σCa g)) B (ρ g) _ x).trans (congrArg _ (h1 g hg)),
      fun a ha l => sc_conj B _ _ x (h2 a ha) l⟩
  have hm : (PadicHodge.HodgeTateSpace H ρ γ i).map (lmap A).toLinearMap = PadicHodge.HodgeTateSpace H (conjugateRep₄ A ρ) γ i := by
    refine le_antisymm ?_ fun x hx => ⟨(lmap A).symm x, ?_, (lmap A).apply_symm_apply x⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact st A ρ x hx
    · have e : conjugateRep₄ A⁻¹ (conjugateRep₄ A ρ) = ρ := funext fun g => by simp [conjugateRep₄, mul_assoc]
      have h' := st A⁻¹ _ x hx
      rw [e] at h'
      exact h'
  rw [h i, ← hm]
  exact LinearEquiv.finrank_eq ((lmap A).submoduleMap _)

theorem wd_conj {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    {N : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} (A : GL (Fin n) (PadicHodge.Qp p)) (h : PadicHodge.IsWeilDeligneRepOf H ρ r N) : PadicHodge.IsWeilDeligneRepOf H (conjugateRep₄ A ρ) r N := by
  obtain ⟨hρ, H', W, ho, hle, h1, h2, h3⟩ := h
  refine ⟨isRepL_conj' A hρ, H', baseChangeUnit A * W, ho, hle, fun g hg => ?_, ?_, fun g hg a b hab => ?_⟩
  · have h := h1 g hg
    unfold PadicHodge.act at h ⊢
    rw [baseChangeUnit_mul_val, conjugateRep₄, act_conj (PadicHodge.algClosureTensorMap (PadicHodge.σS g)) A (ρ g) W.val, h]
  · rw [baseChangeUnit_mul_val, lin_conj, h2, mul_assoc]
  · have h := h3 g hg a b hab
    unfold PadicHodge.act at h ⊢
    rw [baseChangeUnit_mul_val, conjugateRep₄, act_conj (PadicHodge.algClosureTensorMap (PadicHodge.σS g)) A (ρ g) W.val, pow_conj (PadicHodge.algClosureTensorMap PadicHodge.φS) b A.val, pow_conj (PadicHodge.algClosureTensorMap PadicHodge.φS) a A.val, h, mul_assoc]

theorem break_conj {H : Subgroup (DworkFamily.St.Γ p)} {U : DworkFamily.St.LocalGaloisMatrixFunction p n} {κ i : ℕ} (A : GL (Fin n) (DworkFamily.St.PadicAlgClosure p))
    (h : ArtinGalois.Data.Break H U κ i) : ArtinGalois.Data.Break H (conjugateRep₄ A U) κ i := by
  obtain ⟨h1, h2, s, ⟨r, N, hw, hs⟩, h0⟩ := h
  let e := (Fintype.equivFin { I : Finset (Fin n) // I.card = i }).symm
  let C : GL (Fin (Fintype.card { I : Finset (Fin n) // I.card = i })) (DworkFamily.St.PadicAlgClosure p) :=
    ⟨(ArtinGalois.Data.exteriorPowerMatrix₂ i A.val).submatrix e e, (ArtinGalois.Data.exteriorPowerMatrix₂ i A⁻¹.val).submatrix e e,
      by rw [submatrix_mul_equiv, ← exteriorPowerMatrix_mul₂, ← Units.val_mul, mul_inv_cancel, Units.val_one, exteriorPowerMatrix_one₂, submatrix_one_equiv],
      by rw [submatrix_mul_equiv, ← exteriorPowerMatrix_mul₂, ← Units.val_mul, inv_mul_cancel, Units.val_one, exteriorPowerMatrix_one₂, submatrix_one_equiv]⟩
  have k : ArtinGalois.Data.TwistedExteriorPower κ i (conjugateRep₄ A U) = conjugateRep₄ C (ArtinGalois.Data.TwistedExteriorPower κ i U) := by
    funext g
    have u : ∀ u : GL (Fin n) (DworkFamily.St.PadicAlgClosure p),
        IsUnit ((DworkFamily.St.localCyclotomicCharacter g : DworkFamily.St.PadicAlgClosure p) ^ (κ * i * (n - i) / 2) • (ArtinGalois.Data.exteriorPowerMatrix₂ i u.val).submatrix e e) := by
      intro u
      have hu : IsUnit ((ArtinGalois.Data.exteriorPowerMatrix₂ i u.val).submatrix e e) := by
        rw [isUnit_submatrix_equiv]; exact isUnit_exteriorPowerMatrix_val i u
      exact (IsUnit.smul ((DworkFamily.St.localCyclotomicCharacter g) ^ (κ * i * (n - i) / 2)) hu)
    apply Units.ext
    show (ArtinGalois.Data.TwistedExteriorPower κ i (conjugateRep₄ A U) g).val = (C * ArtinGalois.Data.TwistedExteriorPower κ i U g * C⁻¹).val
    rw [ArtinGalois.Data.TwistedExteriorPower, dif_pos (u (conjugateRep₄ A U g)), ArtinGalois.Data.TwistedExteriorPower, dif_pos (u (U g))]
    simp only [conjugateRep₄]
    simp only [Units.val_mul, IsUnit.unit_spec]
    show _ = (ArtinGalois.Data.exteriorPowerMatrix₂ i A.val).submatrix e e * (_ • (ArtinGalois.Data.exteriorPowerMatrix₂ i (U g).val).submatrix e e) *
      (ArtinGalois.Data.exteriorPowerMatrix₂ i A⁻¹.val).submatrix e e
    rw [Matrix.mul_smul, Matrix.smul_mul, submatrix_mul_equiv, submatrix_mul_equiv, exteriorPowerMatrix_mul₂, exteriorPowerMatrix_mul₂]
  refine ⟨h1, h2, s, ⟨r, N, ?_, hs⟩, h0⟩
  rw [k]
  exact wd_conj C hw

variable {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ}

theorem twisted_conj {r r₁ : DworkFamily.St.Rep p C.N} (A : GL (Fin C.N) (PadicAlgCl p)) (h : Twisted C k w r r₁) :
    Twisted C k w r (conjugateRep₄ A r₁) where
  rep := ⟨fun a ha b hb => by simp only [conjugateRep₄, h.rep.1 a ha b hb]; simp [mul_assoc], by
    simp only [conjugateRep₄, Units.val_mul]
    exact (continuousOn_const.mul h.rep.2).mul continuousOn_const⟩
  unr := fun P hP hp g hg => by simp [conjugateRep₄, h.unr P hP hp g hg]
  dual := by
    obtain ⟨γ, hγ, e⟩ := h.dual
    refine ⟨A.val * γ * A.val.transpose, (A.isUnit.mul hγ).mul
      ((isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).1 A.isUnit)), fun g => ?_⟩
    simp only [conjugateRep₄, Units.val_mul, transpose_mul, mul_assoc]
    have e := e g
    simp only [mul_assoc] at e
    rw [← mul_assoc A⁻¹.val A.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      ← mul_assoc A.val.transpose A⁻¹.val.transpose, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      transpose_one, one_mul, ← mul_assoc _ γ, e]
    simp only [mul_assoc]
  red := fun g hg i => by
    have e : (conjugateRep₄ A r₁ g).val.charpoly = (r₁ g).val.charpoly := by
      rw [conjugateRep₄, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, charpoly_units_conj]
    rw [e]; exact h.red g hg i
  ord := fun g hg hs => by
    obtain ⟨h1, h2, h3⟩ := h.ord g hg hs
    exact ⟨crys_conj A h1, fun τ => ht_conj A (h2 τ), fun i a b => break_conj A (h3 i a b)⟩
  v1 := by
    obtain ⟨g, hg, hm, ⟨⟨𝒦, hK, hc, hh⟩, rW, hw, hirr⟩, rD, hD, hdet⟩ := h.v1
    exact ⟨g, hg, hm, ⟨⟨𝒦, hK, crys_conj' A hc, fun γ => ht_conj' A (hh γ)⟩, rW, wd_conj A hw, hirr⟩,
      rD, wd_conj A hD, hdet⟩
  tw := by
    obtain ⟨χ, B, m, hm, hrest⟩ := h.tw
    refine ⟨χ, A * B, m, hm, hrest.1, fun g hg => ?_⟩
    simp only [conjugateRep₄, _root_.mul_inv_rev, Units.val_mul, hrest.2 g hg, mul_assoc]

theorem span_conj {ι : Type*} {N : ℕ} {f : ι → GL (Fin N) (PadicAlgCl p)} (A : GL (Fin N) (PadicAlgCl p))
    (h : Submodule.span (PadicAlgCl p) (Set.range fun g => (f g).val) = ⊤) :
    Submodule.span (PadicAlgCl p) (Set.range fun g => (A * f g * A⁻¹).val) = ⊤ := by
  let L : Matrix (Fin N) (Fin N) (PadicAlgCl p) →ₗ[PadicAlgCl p] Matrix (Fin N) (Fin N) (PadicAlgCl p) :=
    (LinearMap.mulLeft _ A.val).comp (LinearMap.mulRight _ A⁻¹.val)
  have e : (Set.range fun g => (A * f g * A⁻¹).val) = L '' Set.range fun g => (f g).val := by
    rw [← Set.range_comp]; congr 1; funext g; simp [L, mul_assoc]
  have hs : Function.Surjective L := fun X => ⟨A⁻¹.val * X * A.val, by
    simp [L, ← mul_assoc]⟩
  rw [e, Submodule.span_image, h, Submodule.map_top, LinearMap.range_eq_top.2 hs]

end ArtinAllFieldsProofs.UnipotentResidualBasis.Flag
