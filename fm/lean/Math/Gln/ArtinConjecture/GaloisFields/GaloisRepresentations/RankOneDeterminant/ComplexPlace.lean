import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.RealPlace
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms lf)
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs
open NumberField.InfinitePlace.Completion

theorem complexDet_finset_sum {ι' : Type} (s : Finset ι') (P : ι' → ComplexParameter₅) : detComplex (∑ i ∈ s, P i) = ∑ i ∈ s, detComplex (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [detComplex]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [detComplex, Multiset.sum_add]

theorem card_finsum {ι' : Type} (s : Finset ι') (P : ι' → ComplexParameter₅) :
    Multiset.card (∑ i ∈ s, P i) = ∑ i ∈ s, Multiset.card (P i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem orient_single (v : InfinitePlace F) (w : InfinitePlace K) (k : ℤ) (u : ℂ) :
    orient v w {(k, u)} = {((if w.embedding.comp (algebraMap F K) = v.embedding then 1 else -1) * k, u)} := by
  unfold orient; split_ifs <;> simp

theorem complex_place {χ' : (RamanujanSelberg.Ad K)ˣ →* Circle} {ι : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K} (hS : LocalCorrespondence.LocalDataNonempty) (hι : AdeleInclusionCompatible ι)
    (ω' φ1' φ0' : Fam K) (θ φ1 φ0 φ2 : Fam F) (hθ : Ind ω' θ) (h1 : Ind φ1' φ1) (h0 : Ind φ0' φ0)
    (h1C : ∀ w hw, φ1'.co w hw = Multiset.replicate 1 ((0 : ℤ), (0 : ℂ)))
    (h0C : ∀ w hw, φ0'.co w hw = Multiset.replicate 0 ((0 : ℤ), (0 : ℂ)))
    (x : ℝ) (kC : ∀ w : InfinitePlace K, w.IsComplex → ℤ) (tC : ∀ w : InfinitePlace K, w.IsComplex → ℝ)
    (hωC : ∀ w h, ω'.co w h = {(kC w h, (tC w h : ℂ) * I + x)})
    (hχC : ∀ w h (z : ℂˣ), (χ' (complexPlaceIdele w (ringEquivComplexOfIsComplex h) z) : ℂ) = ArchimedeanLanglandsParameter.complexQuasiCharacter (kC w h) (tC w h * I) z)
    (v : InfinitePlace F) (hv : v.IsComplex) (k2 : ℤ) (t2 : ℝ)
    (hχ2 : ∀ z : ℂˣ, (χ' (Units.map ι.toMonoidHom (complexPlaceIdele v (ringEquivComplexOfIsComplex hv) z)) : ℂ) =
      ArchimedeanLanglandsParameter.complexQuasiCharacter k2 (t2 * I) z)
    (hφ2 : φ2.co v hv = {(k2, (t2 : ℂ) * I + (((θ.n : ℝ) * x : ℝ) : ℂ))}) :
    detComplex (θ.co v hv + φ0.co v hv) = detComplex (φ1.co v hv + φ2.co v hv) := by
  have hc : ∀ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, w.1.IsComplex := fun w =>
    comap_complex w.1 v w.2 hv
  let sg : {w : InfinitePlace K // w.comap (algebraMap F K) = v} → ℤ := fun w =>
    if w.1.embedding.comp (algebraMap F K) = v.embedding then 1 else -1
  have hprod : ∀ z : ℂˣ, ArchimedeanLanglandsParameter.complexQuasiCharacter k2 (t2 * I) z =
      ∏ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
        ArchimedeanLanglandsParameter.complexQuasiCharacter (kC w.1 (hc w)) (tC w.1 (hc w) * I) (gz w.1 (by rw [w.2]; exact hv) (hc w) z) := by
    intro z
    rw [← hχ2, map_complexIdele_eq_prod hS hι v hv z, map_prod]
    exact (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun w _ => hχC _ _ _)
  have hgz : ∀ (w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}) (hc' : (w.1.comap (algebraMap F K)).IsComplex),
      gz w.1 hc' (hc w) = if w.1.embedding.comp (algebraMap F K) = v.embedding then RingHom.id ℂ else starRingEnd ℂ := by
    intro w hc'
    rw [gz_eq_id_or_conj]
    obtain ⟨w, hw⟩ := w
    subst hw
    rfl
  have hk2 : k2 = ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, sg w * kC w.1 (hc w) := by
    apply int_param
    intro s
    have := hprod (Units.mk0 (exp (↑s * I)) (Complex.exp_ne_zero _))
    simp only [Units.val_mk0, complexCharacter_exp_mul_I₂] at this
    rw [this, Int.cast_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [hgz]
    by_cases ho : w.1.embedding.comp (algebraMap F K) = v.embedding
    · simp only [sg, if_pos ho, RingHom.id_apply, complexCharacter_exp_mul_I₂]; push_cast; ring_nf
    · simp only [sg, if_neg ho, conj_exp_ofReal_mul_I, complexCharacter_exp_mul_I₂]; push_cast; ring_nf
  have ht2 : t2 = ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, tC w.1 (hc w) := by
    have key : 2 * t2 = ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, 2 * tC w.1 (hc w) := by
      apply exp_param
      intro s
      have := hprod (Units.mk0 ((Real.exp s : ℝ) : ℂ) (by exact_mod_cast (Real.exp_pos s).ne'))
      simp only [Units.val_mk0, complexCharacter_exp₃] at this
      rw [this, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [hgz]
      split_ifs
      · rw [RingHom.id_apply, complexCharacter_exp₃]
      · rw [Complex.conj_ofReal, complexCharacter_exp₃]
    rw [← Finset.mul_sum] at key
    linarith
  have h0z : (∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, if h : w.1.IsComplex then
      orient v w.1 (φ0'.co w.1 h) else 0) = 0 :=
    Finset.sum_eq_zero fun w _ => by split_ifs <;> simp [h0C, orient]
  have hdim := θ.dimC v hv
  rw [hθ.2.2 v hv, card_finsum] at hdim
  rw [hθ.2.2 v hv, h0.2.2 v hv, h0z, add_zero, h1.2.2 v hv, hφ2, detComplex, detComplex, Multiset.sum_add]
  rw [← detComplex, ← detComplex, complexDet_finset_sum, complexDet_finset_sum]
  have e1 : ∀ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
      detComplex (if h : w.1.IsComplex then orient v w.1 (φ1'.co w.1 h) else 0) = 0 := fun w => by
    rw [dif_pos (hc w), h1C, Multiset.replicate_one, orient_single]; simp [detComplex]
  have e2 : ∀ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
      detComplex (if h : w.1.IsComplex then orient v w.1 (ω'.co w.1 h) else 0) =
        (sg w * kC w.1 (hc w), (tC w.1 (hc w) : ℂ) * I + x) := fun w => by
    rw [dif_pos (hc w), hωC, orient_single]; simp [detComplex, sg]
  have e3 : ∀ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
      Multiset.card (if h : w.1.IsComplex then orient v w.1 (ω'.co w.1 h) else 0) = 1 := fun w => by
    rw [dif_pos (hc w), hωC, orient_single]; simp
  rw [Finset.sum_eq_zero fun w _ => e1 w, zero_add, Finset.sum_congr rfl fun w _ => e2 w]
  simp only [Finset.sum_congr rfl fun w _ => e3 w] at hdim
  simp only [Multiset.sum_singleton]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum, hk2]
  · rw [Prod.snd_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ht2, ← hdim]
    simp

end ArtinGaloisProofs.DeterminantRankOneFamily
