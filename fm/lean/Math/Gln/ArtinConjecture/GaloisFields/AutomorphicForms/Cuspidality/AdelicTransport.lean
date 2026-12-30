import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.SatakeUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.InverseTranspose
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.RightTranslates
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix MeasureTheory
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.CuspFormAdelicTransport

variable {A : Type} [CommRing A] {n : ℕ}

def reversalMatrix₃ (n : ℕ) (A : Type) [CommRing A] : GL (Fin n) A :=
  ⟨(1 : Matrix (Fin n) (Fin n) A).submatrix Fin.rev id, (1 : Matrix (Fin n) (Fin n) A).submatrix id Fin.rev,
    by ext i j; simp [Matrix.mul_apply, Matrix.one_apply],
    by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun b _ hb => by
        simp [Matrix.one_apply, show ¬ i = b.rev from fun h => hb (by rw [h, Fin.rev_rev])]) (by simp)]
      simp [Matrix.one_apply]⟩

theorem star_eq (g : GL (Fin n) A) : SymplecticTransfer.starGL g = reversalMatrix₃ n A * ArtinGalois.Fam.inverseTransposeHom₄ g * (reversalMatrix₃ n A)⁻¹ := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp [SymplecticTransfer.starGL_val, reversalMatrix₃, ArtinGalois.Fam.inverseTransposeHom₄, Matrix.mul_apply, Matrix.one_apply]

theorem rev_map {B : Type} [CommRing B] (f : A →+* B) :
    GeneralLinearGroup.map f (reversalMatrix₃ n A) = reversalMatrix₃ n B := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show f ((1 : Matrix (Fin n) (Fin n) A) i.rev j) = (1 : Matrix (Fin n) (Fin n) B) i.rev j
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

variable {F : Type} [Field F] [NumberField F]

theorem th_cusp {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) :
    RamanujanSelberg.IsCuspForm (fun x => φ (ArtinGalois.Fam.inverseTransposeHom₄ x)) := by
  have hc := ArtinGaloisProofs.F8B_tw.isCuspForm_dualForm (ArtinGaloisProofs.EllipticFormTranslates.cusp_tr h (reversalMatrix₃ n (RamanujanSelberg.Ad F)))
  have e : (fun x => φ (ArtinGalois.Fam.inverseTransposeHom₄ x)) = ArtinGaloisProofs.F8B_tw.du (fun y => φ (y * reversalMatrix₃ n (RamanujanSelberg.Ad F))) := funext fun x => by
    rw [ArtinGaloisProofs.F8B_tw.dualForm_apply, ArtinGaloisProofs.F8B_tw.th_apply, star_eq]
    simp only [inv_mul_cancel_right]
    rw [← rev_map (algebraMap F (RamanujanSelberg.Ad F)), h.inv]
  rw [e]
  exact hc

theorem map_cusp (a : RamanujanSelberg.Ad F ≃+* RamanujanSelberg.Ad F) (ha : Continuous a) (ha' : Continuous a.symm) (σ : F →+* F)
    (hσ : ∀ x, a (algebraMap F _ x) = algebraMap F _ (σ x)) {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) :
    RamanujanSelberg.IsCuspForm (fun x => φ (GeneralLinearGroup.map (a : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F) x)) where
  cont := h.cont.comp (Continuous.units_map _ ((continuous_id (X := Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad F))).matrix_map ha))
  inv γ g := by
    have e : GeneralLinearGroup.map (a : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F) (GeneralLinearGroup.map (algebraMap F (RamanujanSelberg.Ad F)) γ) =
        GeneralLinearGroup.map (algebraMap F (RamanujanSelberg.Ad F)) (GeneralLinearGroup.map σ γ) :=
      Units.ext (Matrix.ext fun i j => hσ _)
    rw [map_mul, e, h.inv]
  cen z := by
    obtain ⟨c, hc⟩ := h.cen (Units.map (a : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F).toMonoidHom z)
    refine ⟨c, fun g => ?_⟩
    have e : GeneralLinearGroup.map (a : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F) (RamanujanSelberg.blockScalarDiagonal (n := n) n z) =
        RamanujanSelberg.blockScalarDiagonal n (Units.map (a : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F).toMonoidHom z) := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      show a (Matrix.diagonal _ i j) = Matrix.diagonal _ i j
      rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [map_mul, e, hc]
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun g => hC _⟩
  cusp i h0 h1 μ _ D hD g := by
    have hs : Function.Surjective σ :=
      LinearMap.injective_iff_surjective.1 (show Function.Injective σ.toRatAlgHom.toLinearMap from σ.injective)
    let L : (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) ≃ₜ+ (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) :=
      { toFun := fun x p => a (x p)
        invFun := fun y p => a.symm (y p)
        left_inv := fun x => funext fun p => a.symm_apply_apply _
        right_inv := fun x => funext fun p => a.apply_symm_apply _
        map_add' := fun x y => funext fun p => map_add a _ _
        continuous_toFun := continuous_pi fun p => ha.comp (continuous_apply _)
        continuous_invFun := continuous_pi fun p => ha'.comp (continuous_apply _) }
    haveI : BorelSpace (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) := ⟨rfl⟩
    let M : (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) ≃ᵐ (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) := L.toHomeomorph.toMeasurableEquiv
    haveI : (μ.map M).IsAddHaarMeasure := ContinuousAddEquiv.isAddHaarMeasure_map μ L
    let Γ := AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk n i => AdeleRing.principalSubgroup (𝓞 F) F
    have h1' : ∀ x ∈ AdeleRing.principalSubgroup (𝓞 F) F, a.symm x ∈ AdeleRing.principalSubgroup (𝓞 F) F := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hs y
      exact ⟨z, by rw [← hσ, RingEquiv.symm_apply_apply]⟩
    have h2' : ∀ x ∈ AdeleRing.principalSubgroup (𝓞 F) F, a x ∈ AdeleRing.principalSubgroup (𝓞 F) F := by
      rintro _ ⟨y, rfl⟩
      exact ⟨σ y, (hσ y).symm⟩
    let e : Γ ≃ Γ :=
      { toFun := fun y => ⟨L.symm y.1, fun p _ => h1' _ (y.2 p trivial)⟩
        invFun := fun x => ⟨L x.1, fun p _ => h2' _ (x.2 p trivial)⟩
        left_inv := fun y => Subtype.ext (L.apply_symm_apply _)
        right_inv := fun x => Subtype.ext (L.symm_apply_apply _) }
    have hD' := hD.image_of_equiv (ν := μ.map M) M.toEquiv
      (MeasurePreserving.quasiMeasurePreserving ⟨M.symm.measurable, M.map_symm_map⟩) e
      (fun y x => show L (L.symm y.1 + x) = y.1 + L x by rw [map_add, L.apply_symm_apply])
    have := h.cusp i h0 h1 (μ.map M) _ hD' (GeneralLinearGroup.map (a : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F) g)
    rw [setIntegral_map_equiv] at this
    rw [show M ⁻¹' (M.toEquiv '' D) = D from M.toEquiv.preimage_image D] at this
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) this
    show φ (GeneralLinearGroup.map (a : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F) (RamanujanSelberg.uni x * g)) =
      φ (RamanujanSelberg.uni (L x) * GeneralLinearGroup.map (a : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F) g)
    rw [map_mul]
    congr 2
    refine Units.ext (Matrix.ext fun r s => ?_)
    show a (((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad F)) + RamanujanSelberg.blk x) r s) =
      ((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad F)) + RamanujanSelberg.blk (L x)) r s
    rw [Matrix.add_apply, Matrix.add_apply, map_add, Matrix.one_apply]
    congr 1
    · split_ifs <;> simp
    · simp only [RamanujanSelberg.blk, Matrix.of_apply]
      split_ifs
      · rfl
      · exact map_zero a
  ne e := h.ne (funext fun g => by
    have k : GeneralLinearGroup.map (a : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F)
        (GeneralLinearGroup.map (a.symm : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F) g) = g :=
      Units.ext (Matrix.ext fun i j => a.apply_symm_apply _)
    have := congrFun e (GeneralLinearGroup.map (a.symm : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad F) g)
    simpa only [k, Pi.zero_apply] using this)

end ArtinGaloisProofs.CuspFormAdelicTransport

theorem ArtinGalois.HarmonicFormComparison.cuspMv_holds : ArtinGalois.HarmonicFormComparison.CuspMv := by
  unfold ArtinGalois.HarmonicFormComparison.CuspMv
  intro B D g gK Ah a _ hA ha' χ hχ
  obtain ⟨-, ha, hK, -⟩ := hA
  unfold ArtinGalois.HarmonicFormComparison.AhA
  split_ifs
  · exact ArtinGaloisProofs.CuspFormAdelicTransport.map_cusp a ha ha' gK hK hχ
  · exact ArtinGaloisProofs.CuspFormAdelicTransport.map_cusp a ha ha' gK hK (ArtinGaloisProofs.CuspFormAdelicTransport.th_cusp hχ)
