import Gln.ArtinConjecture.GaloisFields.Families.HidaUniqueness.TensorQuotient
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PointUniqueness
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointUniqueness
open DworkFamily.St (Ql)

section pts
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {b : FiniteOrderDiamondBase D c}

theorem appr_good (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (h73 : FiniteOrderSimplePointStructure) (χ : Arith D) (Y : bT D c →+* Ql B.p) (hY : C.Good Y)
    (hfin : IsOfFinOrder χ.μ) (hO : LiesOverCharacter χ Y) (g : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p)
    (hg : ∀ᶠ n in NatHyperfilter₂, EvS χ n ((g n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧ C.OccursInDegree D.β ((g n).comp (prT D c n)))
    (hlim : IsLim Y g) : ∀ᶠ n in NatHyperfilter₂, C.Good ((g n).comp (prT D c n)) := by
  have h := h73 B D c H C hC χ Y hfin hO (ArtinGaloisProofs.AnchorFamilyExistence.occurs_of_good hY)
  obtain ⟨Fs0, ⟨g0, hg0, hlim0⟩, hev⟩ := h.2 hY
  have hgood0 : ∀ᶠ n in NatHyperfilter₂, C.Good ((g0 n).comp (prT D c n)) := by
    filter_upwards [hg0, hev] with n h1 h2 using h2.2.2 _ h1.2
  have heq := h.1 hY.2.1.1 g g0 hg
    (by filter_upwards [hg0, hgood0] with n h1 h2 using ⟨h1.2.1, ArtinGaloisProofs.AnchorFamilyExistence.occurs_of_good h2⟩) hlim hlim0
  filter_upwards [heq, hgood0] with n h1 h2
  rw [h1]
  exact h2

theorem occurs_of_hidaFamily_point (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (h61 : OccurringPointsClosed) (h64 : SimplePointIdealCorollary) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hf : b.IsTo f)
    {n : ℕ} (Z₁ : Over b (AbstractLevelHeckeAlgebra D c n)) (h₁ : IsHida C.loci n Z₁) (yn : Z₁.bar →+* Ql B.p) :
    C.OccursInDegree D.β ((yn.comp Z₁.bT).comp (prT D c n)) := by
  have hρ := h₁.2.2.1 f hf
  obtain ⟨Φ, ha, hi, -⟩ := exists_Phi (sN Z₁ f hρ) f hf h₁.1 h₁.2.1 (indexedMap_apply Z₁ f hρ) Z₁ hρ
  have hmin := ArtinGaloisProofs.AnchorFamilyExistence.min_of_good (C := C) hC h64 _ Φ
    (fun u v h => Z₁.inj ((ha u).symm.trans (h.trans (ha v)))) (by
      have he : ((algebraMap Z₁.Z (FractionRing Z₁.Z)).comp Φ).comp
          (bN (sN Z₁ f hρ) f hf h₁.1 h₁.2.1 (indexedMap_apply Z₁ f hρ)).incl =
          (algebraMap Z₁.Z (FractionRing Z₁.Z)).comp (Z₁.ρ.comp (prT D c n)) := RingHom.ext fun t => by
        simp only [RingHom.comp_apply, hi]
      rw [he]
      exact h₁.2.2.2)
  have hle : (bN (sN Z₁ f hρ) f hf h₁.1 h₁.2.1 (indexedMap_apply Z₁ f hρ)).OccurringPointsIdeal C ≤
      RingHom.ker ((yn.comp (algebraMap Z₁.Z Z₁.bar)).comp Φ) := fun w hw => by
    have := hmin.1.2 hw
    rw [RingHom.mem_ker] at this ⊢
    simp [this]
  have ho := ArtinGaloisProofs.f6_63u.occurs_of_ideal_le_ker C h61 hC _ _ hle
  convert ho using 1
  ext t
  simp only [RingHom.comp_apply, hi]
  rfl
end pts

section iso
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {b : FiniteOrderDiamondBase D c}

theorem iso_core (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (h64 : SimplePointIdealCorollary) (bb : Bse D c) (κ : bb.A →+* WeightIwasawaAlgebra D b.c')
    (hκ : Function.Surjective κ) {n : ℕ} (Z₁ Z₂ : Over b (AbstractLevelHeckeAlgebra D c n)) (Φ₁ : bb.T →+* Z₁.Z) (Φ₂ : bb.T →+* Z₂.Z)
    (ha₁ : ∀ a, Φ₁ (algebraMap bb.A bb.T a) = algebraMap (WeightIwasawaAlgebra D b.c') Z₁.Z (κ a))
    (ha₂ : ∀ a, Φ₂ (algebraMap bb.A bb.T a) = algebraMap (WeightIwasawaAlgebra D b.c') Z₂.Z (κ a))
    (hi₁ : ∀ t, Φ₁ (bb.incl t) = Z₁.ρ (prT D c n t)) (hi₂ : ∀ t, Φ₂ (bb.incl t) = Z₂.ρ (prT D c n t))
    (hs₁ : Function.Surjective Φ₁) (hs₂ : Function.Surjective Φ₂)
    (hmin₁ : RingHom.ker Φ₁ ∈ (bb.OccurringPointsIdeal C).minimalPrimes) (hmin₂ : RingHom.ker Φ₂ ∈ (bb.OccurringPointsIdeal C).minimalPrimes)
    (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) (yn₁ : Z₁.bar →+* Ql B.p) (yn₂ : Z₂.bar →+* Ql B.p)
    (hx₁ : yn₁.comp Z₁.bB = x) (hx₂ : yn₂.comp Z₂.bB = x) (hsame : yn₁.comp Z₁.bT = yn₂.comp Z₂.bT)
    (hgood : C.Good ((yn₁.comp Z₁.bT).comp (prT D c n))) :
    ∃ e : Z₁.Z ≃+* Z₂.Z, (∀ t, e (Z₁.ρ t) = Z₂.ρ t) ∧
      ∀ a : WeightIwasawaAlgebra D b.c', e (algebraMap _ Z₁.Z a) = algebraMap _ Z₂.Z a := by
  let z₁ := (yn₁.comp (algebraMap Z₁.Z Z₁.bar)).comp Φ₁
  let z₂ := (yn₂.comp (algebraMap Z₂.Z Z₂.bar)).comp Φ₂
  have hA : ∀ a, z₁ (algebraMap bb.A bb.T a) = z₂ (algebraMap bb.A bb.T a) := fun a => by
    have e1 := RingHom.congr_fun hx₁ (κ a)
    have e2 := RingHom.congr_fun hx₂ (κ a)
    simp only [RingHom.comp_apply, Over.bB] at e1 e2
    simp only [z₁, z₂, RingHom.comp_apply, ha₁, ha₂]
    exact e1.trans e2.symm
  have hT : ∀ t, z₁ (bb.incl t) = z₂ (bb.incl t) := fun t => by
    have e1 := RingHom.congr_fun hsame (prT D c n t)
    simp only [RingHom.comp_apply, Over.bT] at e1
    simp only [z₁, z₂, RingHom.comp_apply, hi₁, hi₂]
    exact e1
  have hz : z₁ = z₂ := by
    refine RingHom.ext fun w => ?_
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a t =>
      have : (a ⊗ₜ[bS D c] t : bb.T) = algebraMap bb.A bb.T a * bb.incl t := by
        simp [Bse.incl, Algebra.TensorProduct.algebraMap_apply]
      rw [this, map_mul, map_mul, hA, hT]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  have hzi : z₁.comp bb.incl = (yn₁.comp Z₁.bT).comp (prT D c n) := RingHom.ext fun t => by
    simp only [z₁, RingHom.comp_apply, hi₁]
    rfl
  have hGJ : C.IsUnobstructedOutside ⊤ (z₁.comp bb.incl) := by
    rw [hzi]
    exact ⟨hgood.1, hgood.2.1, 1, Submodule.mem_top, by simp⟩
  obtain ⟨Q, -, hQu⟩ := (h64 B D c H C hC ⊤ bb).1 _ z₁ hGJ
  have hle₁ : RingHom.ker Φ₁ ≤ RingHom.ker z₁ := fun w hw => by
    rw [RingHom.mem_ker] at hw ⊢
    simp [z₁, hw]
  have hle₂ : RingHom.ker Φ₂ ≤ RingHom.ker z₁ := fun w hw => by
    rw [hz, RingHom.mem_ker] at *
    simp [z₂, hw]
  have hk : RingHom.ker Φ₁ = RingHom.ker Φ₂ := (hQu _ ⟨hmin₁, hle₁⟩).trans (hQu _ ⟨hmin₂, hle₂⟩).symm
  let e : Z₁.Z ≃+* Z₂.Z := (RingHom.quotientKerEquivOfSurjective hs₁).symm.trans
    ((Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective hs₂))
  have he : ∀ w, e (Φ₁ w) = Φ₂ w := fun w => by
    have h1 : (RingHom.quotientKerEquivOfSurjective hs₁).symm (Φ₁ w) = Ideal.Quotient.mk _ w := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    simp only [e, RingEquiv.trans_apply, h1, Ideal.quotEquivOfEq_mk]
    rfl
  refine ⟨e, fun t => ?_, fun a => ?_⟩
  · let tt : bT D c := show ∀ j, AbstractLevelHeckeAlgebra D c j from fun j => if h : j = n then h ▸ t else 0
    have htt : prT D c n tt = t := by
      show (if h : n = n then h ▸ t else 0) = t
      rw [dif_pos rfl]
    calc e (Z₁.ρ t) = e (Z₁.ρ (prT D c n tt)) := by rw [htt]
      _ = e (Φ₁ (bb.incl tt)) := by rw [hi₁]
      _ = Φ₂ (bb.incl tt) := he _
      _ = Z₂.ρ t := by rw [hi₂, htt]
  · obtain ⟨a', rfl⟩ := hκ a
    rw [← ha₁, he, ha₂]

theorem iso_n (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (h64 : SimplePointIdealCorollary) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hf : b.IsTo f)
    {n : ℕ} (Z₁ Z₂ : Over b (AbstractLevelHeckeAlgebra D c n)) (h₁ : IsHida C.loci n Z₁) (h₂ : IsHida C.loci n Z₂)
    (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) (yn₁ : Z₁.bar →+* Ql B.p) (yn₂ : Z₂.bar →+* Ql B.p)
    (hx₁ : yn₁.comp Z₁.bB = x) (hx₂ : yn₂.comp Z₂.bB = x) (hsame : yn₁.comp Z₁.bT = yn₂.comp Z₂.bT)
    (hgood : C.Good ((yn₁.comp Z₁.bT).comp (prT D c n))) :
    ∃ e : Z₁.Z ≃+* Z₂.Z, (∀ t, e (Z₁.ρ t) = Z₂.ρ t) ∧
      ∀ a : WeightIwasawaAlgebra D b.c', e (algebraMap _ Z₁.Z a) = algebraMap _ Z₂.Z a := by
  have hρ := h₁.2.2.1 f hf
  have hρ₂ : ∀ s, Z₂.ρ (algebraMap _ _ s) = algebraMap _ Z₂.Z (sN Z₁ f hρ s) := h₂.2.2.1 f hf
  obtain ⟨Φ₁, ha₁, hi₁, hs₁⟩ := exists_Phi (sN Z₁ f hρ) f hf h₁.1 h₁.2.1 (indexedMap_apply Z₁ f hρ) Z₁ hρ
  obtain ⟨Φ₂, ha₂, hi₂, hs₂⟩ := exists_Phi (sN Z₁ f hρ) f hf h₁.1 h₁.2.1 (indexedMap_apply Z₁ f hρ) Z₂ hρ₂
  have hmin₁ := ArtinGaloisProofs.AnchorFamilyExistence.min_of_good (C := C) hC h64 _ Φ₁
    (fun u v h => Z₁.inj ((ha₁ u).symm.trans (h.trans (ha₁ v)))) (by
      have he : ((algebraMap Z₁.Z (FractionRing Z₁.Z)).comp Φ₁).comp
          (bN (sN Z₁ f hρ) f hf h₁.1 h₁.2.1 (indexedMap_apply Z₁ f hρ)).incl =
          (algebraMap Z₁.Z (FractionRing Z₁.Z)).comp (Z₁.ρ.comp (prT D c n)) := RingHom.ext fun t => by
        simp only [RingHom.comp_apply, hi₁]
      rw [he]
      exact h₁.2.2.2)
  have hmin₂ := ArtinGaloisProofs.AnchorFamilyExistence.min_of_good (C := C) hC h64 _ Φ₂
    (fun u v h => Z₂.inj ((ha₂ u).symm.trans (h.trans (ha₂ v)))) (by
      have he : ((algebraMap Z₂.Z (FractionRing Z₂.Z)).comp Φ₂).comp
          (bN (sN Z₁ f hρ) f hf h₁.1 h₁.2.1 (indexedMap_apply Z₁ f hρ)).incl =
          (algebraMap Z₂.Z (FractionRing Z₂.Z)).comp (Z₂.ρ.comp (prT D c n)) := RingHom.ext fun t => by
        simp only [RingHom.comp_apply, hi₂]
      rw [he]
      exact h₂.2.2.2)
  exact iso_core C hC h64 _ (RingHom.id _) Function.surjective_id Z₁ Z₂ Φ₁ Φ₂ ha₁ ha₂ hi₁ hi₂ hs₁ hs₂
    hmin₁ hmin₂ x yn₁ yn₂ hx₁ hx₂ hsame hgood
end iso

end ArtinGaloisProofs.PointUniqueness
