import Gln.AutomorphicForms.GeneralLinear.Proofs.QuadraticCharacters.SatakeUnderIsomorphism

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticConjugateForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.AsaiPeriod

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {n : ℕ}

theorem j_eq (hM : St_mat) (X : Ext k k') (g : G k n) : X.j le_rfl g = GeneralLinearGroup.map X.ι g :=
  (hM _ n).reductionTheoryField1.1 _

theorem j_uni (hM : St_mat) (X : Ext k k') {i : ℕ} (x : Blk n i → Ad k) :
    X.j le_rfl (uni x : G k n) = uni fun p => X.ι (x p) := by
  rw [j_eq hM]
  refine Units.ext (Matrix.ext fun a b => ?_)
  show X.ι ((1 + blk x : Matrix (Fin n) (Fin n) (Ad k)) a b) = (1 + blk fun p => X.ι (x p) : Matrix (Fin n) (Fin n) (Ad k')) a b
  rw [Matrix.add_apply, Matrix.add_apply, map_add]
  congr 1
  · by_cases h : a = b
    · subst h; simp
    · simp [h]
  · by_cases h : a.val < i ∧ i ≤ b.val <;> simp [blk, h]

variable [Algebra k' k]

theorem j_j (hM : St_mat) (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (Y : Ext k' k)
    (h1 : ∀ x : k, algebraMap k' k (algebraMap k k' x) = x) (g : G k n) : Y.j le_rfl (X.j le_rfl g) = g := by
  rw [j_eq hM, j_eq hM]
  exact Units.ext (Matrix.ext fun a b => i_inv hb hb' X Y h1 _)

theorem fd_tr (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (Y : Ext k' k)
    (h1 : ∀ x : k, algebraMap k' k (algebraMap k k' x) = x) (h2 : ∀ x : k', algebraMap k k' (algebraMap k' k x) = x)
    (i : ℕ) (μ : Measure (Blk n i → Ad k)) [μ.IsAddHaarMeasure] (D : Set (Blk n i → Ad k))
    (hD : IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 k) k) D μ) :
    ∃ (μ' : Measure (Blk n i → Ad k')) (D' : Set (Blk n i → Ad k')), μ'.IsAddHaarMeasure ∧
      IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 k') k') D' μ' ∧
      ∀ F : (Blk n i → Ad k') → ℂ, ∫ y in D', F y ∂μ' = ∫ x in D, F (fun p => X.ι (x p)) ∂μ := by
  have : BorelSpace (Blk n i → Ad k) := ⟨rfl⟩
  have : BorelSpace (Blk n i → Ad k') := ⟨rfl⟩
  let E : (Blk n i → Ad k) ≃+ (Blk n i → Ad k') :=
    { toFun := fun x p => X.ι (x p)
      invFun := fun y p => Y.ι (y p)
      left_inv := fun x => funext fun p => i_inv hb hb' X Y h1 _
      right_inv := fun x => funext fun p => i_inv hb' hb Y X h2 _
      map_add' := fun x y => funext fun p => map_add _ _ _ }
  have hEc : Continuous E := continuous_pi fun p => X.cont.comp (continuous_apply p)
  have hEc' : Continuous E.symm := continuous_pi fun p => Y.cont.comp (continuous_apply p)
  have hme : MeasurableEmbedding E := (Homeomorph.mk E.toEquiv hEc hEc').measurableEmbedding
  refine ⟨μ.map E, E '' D, E.isAddHaarMeasure_map μ hEc hEc', ?_, fun F => ?_⟩
  · let ee : (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 k') k') ≃
        (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 k) k) :=
      { toFun := fun y => ⟨E.symm y.1, fun p hp => by
          obtain ⟨ξ, hξ⟩ := y.2 p hp
          exact ⟨algebraMap k' k ξ, by rw [← Y.alg, hξ]; rfl⟩⟩
        invFun := fun x => ⟨E x.1, fun p hp => by
          obtain ⟨ξ, hξ⟩ := x.2 p hp
          exact ⟨algebraMap k k' ξ, by rw [← X.alg, hξ]; rfl⟩⟩
        left_inv := fun y => Subtype.ext (E.apply_symm_apply _)
        right_inv := fun x => Subtype.ext (E.symm_apply_apply _) }
    refine hD.image_of_equiv E.toEquiv ?_ ee ?_
    · refine MeasurePreserving.quasiMeasurePreserving ⟨hEc'.measurable, ?_⟩
      show Measure.map E.symm (Measure.map E μ) = μ
      rw [Measure.map_map hEc'.measurable hEc.measurable]
      have : (E.symm ∘ E : (Blk n i → Ad k) → _) = id := funext E.symm_apply_apply
      rw [this, Measure.map_id]
    · intro y x
      show E (E.symm y.1 + x) = y.1 + E x
      rw [map_add, E.apply_symm_apply]
  · rw [hme.setIntegral_map, E.injective.preimage_image]
    rfl

theorem cusp_tr (hM : St_mat) (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (Y : Ext k' k)
    (hE : ExtensionEmbeddingProperties X (le_refl n)) (h1 : ∀ x : k, algebraMap k' k (algebraMap k k' x) = x)
    (h2 : ∀ x : k', algebraMap k k' (algebraMap k' k x) = x) (φ : G k' n → ℂ) (hφ : IsCuspForm φ) :
    IsCuspForm (fun g => φ (X.j le_rfl g)) where
  cont := hφ.cont.comp hE.cont
  inv γ g := by
    show φ (X.j le_rfl (rat γ * g)) = φ (X.j le_rfl g)
    rw [map_mul, hE.rat]
    exact hφ.inv _ _
  cen z := by
    obtain ⟨c, hc⟩ := hφ.cen (X.ιu z)
    refine ⟨c, fun g => ?_⟩
    show φ (X.j le_rfl (blockScalarDiagonal n z * g)) = c * φ (X.j le_rfl g)
    rw [map_mul, j_eq hM X (blockScalarDiagonal n z), map_blockScalar₂]
    exact hc _
  bdd := by
    obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => hC _⟩
  cusp i hi hi' μ _ D hD g := by
    obtain ⟨μ', D', hμ', hD', hint⟩ := fd_tr hb hb' X Y h1 h2 i μ D hD
    have := hφ.cusp i hi hi' μ' D' hD' (X.j le_rfl g)
    rw [hint] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show φ (X.j le_rfl (uni x * g)) = φ (uni (fun p => X.ι (x p)) * X.j le_rfl g)
    rw [map_mul, j_uni hM]
  ne h := by
    apply hφ.ne
    funext g
    have := congrFun h (Y.j le_rfl g)
    simp only [j_j hM hb' hb Y X h2] at this
    exact this
end

end GeneralLinearForms.Proofs₂.QuadraticConjugateForms
