import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerNonvanishing.ColumnVectors
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.WhittakerNonvanishing
open ArtinGalois.GlobalWhittakerIntegral

section an
variable {K : Type} [Field K] [NumberField K]

theorem Iq_const_zero (ι : Type) [Fintype ι] : AdelicQuotientIntegral₂ K (fun _ : ι → RamanujanSelberg.Ad K => (0 : ℂ)) = 0 := by
  simp [AdelicQuotientIntegral₂]

theorem Iq_mul_const_eq {ι : Type} [Fintype ι] (f : (ι → RamanujanSelberg.Ad K) → ℂ) (c : ℂ) :
    AdelicQuotientIntegral₂ K (fun x => f x * c) = AdelicQuotientIntegral₂ K f * c := by
  unfold AdelicQuotientIntegral₂; exact integral_mul_const c _

theorem Iq_const_of_empty (c : ℂ) : AdelicQuotientIntegral₂ K (fun _ : Empty → RamanujanSelberg.Ad K => c) = c := by
  unfold AdelicQuotientIntegral₂ AdelicFundamentalBox
  rw [setIntegral_const, Measure.real, Measure.pi_pi]
  simp

theorem Iq_comp_equiv (hI : AdelicQuotientIntegralBasics) {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : (κ → RamanujanSelberg.Ad K) → ℂ)
    (hf : Continuous f) : AdelicQuotientIntegral₂ K f = AdelicQuotientIntegral₂ K (fun x : ι → RamanujanSelberg.Ad K => f (fun k => x (e.symm k))) := by
  rw [(hI K).2.2.1 κ ι Empty (e.symm.trans (Equiv.sumEmpty ι Empty).symm) f hf]
  congr 1; funext x
  simp only [Equiv.trans_apply, Equiv.sumEmpty_symm_apply, Sum.elim_inl]
  exact Iq_const_of_empty _

variable {n : ℕ}

theorem continuous_columnUnipotent₂ (j : Fin n) : Continuous (fun x : {i : Fin n // i < j} → RamanujanSelberg.Ad K => columnUnipotent j x) := by
  have hX : Continuous (fun x : {i : Fin n // i < j} → RamanujanSelberg.Ad K => strictUpperColumn j x) := by
    refine continuous_matrix fun a b => ?_
    simp only [strictUpperColumn, Matrix.of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_const.add hX
  · exact continuous_const.sub hX

theorem continuous_blockUnipotent {i k : ℕ} : Continuous (fun x : E n i k → RamanujanSelberg.Ad K => uE x) := by
  have hX : Continuous (fun x : E n i k → RamanujanSelberg.Ad K => bE x) := by
    refine continuous_matrix fun a b => ?_
    simp only [bE, Matrix.of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_const.add hX
  · exact continuous_const.sub hX

variable (Ψ : AddChar (RamanujanSelberg.Ad K) Circle)

theorem continuous_columnCharacter (hΨ : ArtinGalois.F3G.IsAdeleClassAddChar Ψ) (j : Fin n) : Continuous (fun x : {i : Fin n // i < j} → RamanujanSelberg.Ad K => chC Ψ j x) := by
  unfold chC
  split_ifs
  · exact (continuous_subtype_val.comp hΨ.1).comp (continuous_apply _).neg
  · exact continuous_const

theorem columnCharacter_algebraMap_add (hΨ : ArtinGalois.F3G.IsAdeleClassAddChar Ψ) (j : Fin n) (q : {i : Fin n // i < j} → K) (x : {i : Fin n // i < j} → RamanujanSelberg.Ad K) :
    chC Ψ j ((fun i => algebraMap K (RamanujanSelberg.Ad K) (q i)) + x) = chC Ψ j x := by
  unfold chC
  split_ifs
  · simp only [Pi.add_apply, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
    rw [← map_neg, hΨ.2]; simp
  · rfl

theorem columnCharacter_rational_mulVec (j : Fin n) (γ : GL (Fin n) K) (hγ : R (j.val - 1) γ) (x : {i : Fin n // i < j} → RamanujanSelberg.Ad K) :
    chC Ψ j (fun a => ∑ b : {i : Fin n // i < j}, algebraMap K (RamanujanSelberg.Ad K) (γ.val a b) * x b) = chC Ψ j x := by
  unfold chC
  split_ifs with h0
  · congr 3
    dsimp only
    rw [Finset.sum_eq_single (⟨⟨j.val - 1, by omega⟩, Fin.lt_def.2 (by simp; omega)⟩ : {i : Fin n // i < j})]
    · rw [hγ _ _ (le_refl _)]; simp
    · intro b _ hb
      rw [hγ _ _ (le_refl _), Matrix.one_apply_ne]
      · simp
      · intro e; apply hb; exact Subtype.ext e.symm
    · simp
  · rfl

theorem det_sub (j : Fin n) (γ : GL (Fin n) K) (hγ : R j.val γ) :
    IsUnit (Matrix.of fun a b : {i : Fin n // i < j} => γ.val a b).det := by
  have h := Matrix.twoBlockTriangular_det γ.val (fun a => a < j) (fun a ha b hb => by
    rw [hγ a b (by rw [not_lt, Fin.le_def] at ha; exact ha)]
    exact Matrix.one_apply_ne (fun e => by rw [e] at ha; exact ha hb))
  have hu : IsUnit γ.val.det := (Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit
  rw [h] at hu
  exact isUnit_of_mul_isUnit_left hu

variable (φ : RamanujanSelberg.G K n → ℂ)

theorem partialWhittaker_succ (m : ℕ) (h : m + 1 < n) (g : RamanujanSelberg.G K n) : PartialWhittakerIntegral Ψ φ (m + 1) g =
    AdelicQuotientIntegral₂ K (fun x => PartialWhittakerIntegral Ψ φ m (columnUnipotent (cj n m h) x * g) * chC Ψ (cj n m h) x) := by
  simp only [PartialWhittakerIntegral, dif_pos h]

theorem Wc_succ_of_not_lt₂ (m : ℕ) (h : ¬ m + 1 < n) (g : RamanujanSelberg.G K n) : PartialWhittakerIntegral Ψ φ (m + 1) g = PartialWhittakerIntegral Ψ φ m g := by
  simp only [PartialWhittakerIntegral, dif_neg h]

theorem continuous_partialWhittaker (hΨ : ArtinGalois.F3G.IsAdeleClassAddChar Ψ) (hφ : Continuous φ) (hI : AdelicQuotientIntegralBasics) (m : ℕ) : Continuous (PartialWhittakerIntegral Ψ φ m) := by
  induction m with
  | zero => exact hφ
  | succ m ih =>
    by_cases h : m + 1 < n
    · have e : PartialWhittakerIntegral Ψ φ (m + 1) = fun g => AdelicQuotientIntegral₂ K (fun x => PartialWhittakerIntegral Ψ φ m (columnUnipotent (cj n m h) x * g) * chC Ψ (cj n m h) x) :=
        funext fun g => partialWhittaker_succ Ψ φ m h g
      rw [e]
      refine (hI K).1 _ _ (fun x g => PartialWhittakerIntegral Ψ φ m (columnUnipotent (cj n m h) x * g) * chC Ψ (cj n m h) x) ?_
      exact (ih.comp (((continuous_columnUnipotent₂ _).comp continuous_fst).mul continuous_snd)).mul
        ((continuous_columnCharacter Ψ hΨ _).comp continuous_fst)
    · have e : PartialWhittakerIntegral Ψ φ (m + 1) = PartialWhittakerIntegral Ψ φ m := funext fun g => Wc_succ_of_not_lt₂ Ψ φ m h g
      rw [e]; exact ih

theorem per_col (hΨ : ArtinGalois.F3G.IsAdeleClassAddChar Ψ) (W : RamanujanSelberg.G K n → ℂ) (j : Fin n)
    (hR : ∀ γ : GL (Fin n) K, R j.val γ → ∀ h, W (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * h) = W h)
    (h : RamanujanSelberg.G K n) : Per (fun y : {i : Fin n // i < j} → RamanujanSelberg.Ad K => W (columnUnipotent j y * h) * chC Ψ j y) := by
  intro q x
  simp only
  rw [columnUnipotent_add₂, ← map_columnUnipotent (algebraMap K (RamanujanSelberg.Ad K)) j q, mul_assoc, hR _ (colM_R j q), columnCharacter_algebraMap_add Ψ hΨ]

theorem periodic_blockUnipotent_mul (W : RamanujanSelberg.G K n → ℂ) {i k k' : ℕ} (hik : i ≤ k')
    (hR : ∀ γ : GL (Fin n) K, R k' γ → ∀ h, W (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * h) = W h)
    (h : RamanujanSelberg.G K n) (c : ℂ) : Per (fun w : E n i k → RamanujanSelberg.Ad K => W (uE w * h) * c) := by
  intro q x
  simp only
  rw [uE_add_eq_mul, ← map_blockUnipotent₂ (algebraMap K (RamanujanSelberg.Ad K)) q, mul_assoc, hR _ (R_uE_of_le hik q)]

theorem partialWhittaker_rational_mul (hΨ : ArtinGalois.F3G.IsAdeleClassAddChar Ψ) (hφ : Continuous φ)
    (hφi : ∀ (γ : GL (Fin n) K) g, φ (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * g) = φ g)
    (hL : AdelicIntegralLinearInvariance₂) (hI : AdelicQuotientIntegralBasics) (m : ℕ) : ∀ γ : GL (Fin n) K, R (n - 1 - m) γ → ∀ h,
      PartialWhittakerIntegral Ψ φ m (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * h) = PartialWhittakerIntegral Ψ φ m h := by
  induction m with
  | zero => intro γ _ h; exact hφi γ h
  | succ m ih =>
    intro γ hγ h
    by_cases hm : m + 1 < n
    · rw [partialWhittaker_succ Ψ φ m hm, partialWhittaker_succ Ψ φ m hm]
      have hj : (cj n m hm).val = n - 1 - m := rfl
      have hγj : R (cj n m hm).val γ := R_mono (by omega) hγ
      have hγ1 : R ((cj n m hm).val - 1) γ := R_mono (by omega) hγ
      set j := cj n m hm
      let F : ({i : Fin n // i < j} → RamanujanSelberg.Ad K) → ℂ := fun y =>
        PartialWhittakerIntegral Ψ φ m (columnUnipotent j y * (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * h)) * chC Ψ j y
      have hF : Continuous F := ((continuous_partialWhittaker Ψ φ hΨ hφ hI m).comp ((continuous_columnUnipotent₂ j).mul continuous_const)).mul (continuous_columnCharacter Ψ hΨ j)
      have hP : Per F := per_col Ψ hΨ _ j (fun γ' h' => ih γ' (by rw [← hj]; exact h')) _
      have hlin := hL K {i : Fin n // i < j} (Matrix.of fun a b : {i : Fin n // i < j} => γ.val a b) (det_sub j γ hγj) F hF hP
      rw [← hlin]
      congr 1; funext x
      simp only [F, Matrix.of_apply]
      rw [← mul_assoc, key_comm (algebraMap K (RamanujanSelberg.Ad K)) j γ hγj x, mul_assoc,
        ih γ (by rw [← hj]; exact hγj), columnCharacter_rational_mulVec Ψ j γ hγ1 x]
    · rw [Wc_succ_of_not_lt₂ Ψ φ m hm, Wc_succ_of_not_lt₂ Ψ φ m hm]
      exact ih γ (R_mono (by omega) hγ) h

end an
end ArtinGaloisProofs.WhittakerNonvanishing
