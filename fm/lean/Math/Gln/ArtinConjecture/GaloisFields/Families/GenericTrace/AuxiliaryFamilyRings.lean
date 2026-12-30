import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.GeneralDomain
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8t_gen
open ArtinGalois.Fam ArtinGalois.Fam.F8_trace ArtinGalois.Fam.F8t_gen
set_option maxHeartbeats 800000

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

theorem tens (𝓕 : FamilyThroughAnchor 𝔊 φ0) (r : WeightDiamondIwasawaAlgebra D c) :
    𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT r) = 𝓕.sW (algebraMap (WeightDiamondIwasawaAlgebra D c) (SrW D c) r) := by
  unfold FamilyThroughAnchor.toW FamilyThroughAnchor.sW
  simp [Algebra.TensorProduct.tmul_one_eq_one_tmul]

theorem toBr_map_zero (D : Datum B) (c : Coef B) (n : ℕ) : toBreveLevelRing D c n 0 = 0 := by
  have hl : liftLevelToIwasawa D c (0 : LevelWeightDiamondAlgebra D c n) = 0 := by
    unfold liftLevelToIwasawa
    refine Finset.sum_eq_zero fun e _ => ?_
    have h : MonoidAlgebra.coeff (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from (0 : LevelWeightDiamondAlgebra D c n)) e = 0 := rfl
    rw [h, map_zero, zero_mul]
  unfold toBreveLevelRing
  rw [hl, map_zero]

theorem algebraMap_heckeRing_injective (𝓕 : FamilyThroughAnchor 𝔊 φ0) : Function.Injective (algebraMap 𝓕.A 𝓕.TT) := by
  intro a b h
  have h' : ((algebraMap 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A)) a : integralClosure 𝓕.A (FractionRing 𝓕.A)) :
      FractionRing 𝓕.A) = (algebraMap 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A)) b :
      integralClosure 𝓕.A (FractionRing 𝓕.A)) := congrArg Subtype.val h
  exact IsFractionRing.injective 𝓕.A (FractionRing 𝓕.A) h'

theorem πT_null (𝓕 : FamilyThroughAnchor 𝔊 φ0) (hnull : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → 𝓕.π t = 0) (t : bT D c)
    (ht : ∀ᶠ n in NatHyperfilter₂, t.at n = 0) : 𝓕.πT t = 0 := by
  show algebraMap 𝓕.A 𝓕.TT (𝓕.π t) = 0
  rw [hnull t ht, map_zero]

theorem toW_injective₂ (𝓕 : FamilyThroughAnchor 𝔊 φ0) (hdense : ∀ h : 𝓕.TT, h ≠ 0 → ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x h ≠ 0)
    (hext : ∀ χ x, 𝓕.Cl χ x → ∃! X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p, 𝓕.Ext x X) : Function.Injective 𝓕.toW := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  by_contra hne
  obtain ⟨χ, x, Fs, hA, hx⟩ := hdense t hne
  obtain ⟨X, hX, -⟩ := hext χ x hA.1
  have e := hX.1 t
  rw [ht, map_zero] at e
  exact hx ((cstQ B.p).injective (by rw [← e, map_zero]))

theorem limitMap_agree_at_point {H : Type} {C : Cx D c H} (𝓕 : FamilyThroughAnchor C.loci φ0) (Λ : PB D c →+* SrW D c) (hΛ : IsLimitMapExtension Λ)
    (lS : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hlS : ∀ s, IsLimS D c s (lS s)) {L : Type} [Field L] (Z : 𝓕.HeckeRingScalarExtension →+* L)
    (s : bS D c) : (Z.comp (𝓕.sW.comp Λ)) (fun n => toBreveLevelRing D c n ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) =
      (Z.comp (𝓕.toW.comp 𝓕.πT)) (levelwiseAlgebraMap D c s) := by
  simp only [RingHom.comp_apply]
  rw [hΛ.2 s (lS s) (hlS s), ← tens]
  congr 2
  show _ = algebraMap 𝓕.A 𝓕.TT (𝓕.π (levelwiseAlgebraMap D c s))
  rw [𝓕.compat s (lS s) (hlS s)]
  rfl

theorem chainAt_wittPoint {H : Type} (C : Cx D c H) (𝓕 : FamilyThroughAnchor C.loci φ0)
    (hnull : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → 𝓕.π t = 0) (Λ : PB D c →+* SrW D c) (hΛ : IsLimitMapExtension Λ)
    (lS : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hlS : ∀ s, IsLimS D c s (lS s)) (m : ℕ)
    (U : ∀ n, Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (Sbr D c n)) (hU : Scalar C.loci m U)
    {L : Type} [Field L] (Z : 𝓕.HeckeRingScalarExtension →+* L) (y : bT D c →+* L) (hy : ∀ t, y t = Z (𝓕.toW (𝓕.πT t))) :
    ChainAt C (m + 1) y (matrixFamilyImage (Z.comp (𝓕.sW.comp Λ)) _ _ U) := by
  apply chainAt_of_read C (m + 1) _ _ (fun n => toBreveLevelRing D c n) (toBr_map_zero D c) (Z.comp (𝓕.sW.comp Λ)) _
    (fun s => by rw [limitMap_agree_at_point 𝓕 Λ hΛ lS hlS Z, hy]; rfl) U
  · filter_upwards [hU] with n hn
    exact hn.1.2
  · intro t ht
    rw [hy, πT_null 𝓕 hnull t ht, map_zero, map_zero]
  · intro s hs
    simp only [RingHom.comp_apply]
    rw [hΛ.1 s hs, map_zero, map_zero]

theorem mulVec_mem_boundaries_wittPoint {H : Type} (C : Cx D c H) (𝓕 : FamilyThroughAnchor C.loci φ0)
    (hnull : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → 𝓕.π t = 0) (Λ : PB D c →+* SrW D c) (hΛ : IsLimitMapExtension Λ)
    (lS : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hlS : ∀ s, IsLimS D c s (lS s)) (m : ℕ)
    (U : ∀ n, Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (Sbr D c n)) (hU : Scalar C.loci m U)
    {L : Type} [Field L] (Z : 𝓕.HeckeRingScalarExtension →+* L) (y : bT D c →+* L) (hy : ∀ t, y t = Z (𝓕.toW (𝓕.πT t))) :
    ∀ x ∈ C.Bc y (m + 1), matrixFamilyImage (Z.comp (𝓕.sW.comp Λ)) _ _ U *ᵥ x ∈ C.Bc y (m + 1) := by
  apply bdAt_of_read C m _ _ (fun n => toBreveLevelRing D c n) (toBr_map_zero D c) (Z.comp (𝓕.sW.comp Λ)) _
    (fun s => by rw [limitMap_agree_at_point 𝓕 Λ hΛ lS hlS Z, hy]; rfl) U
  · filter_upwards [hU] with n hn
    exact hn.1.1
  · intro t ht
    rw [hy, πT_null 𝓕 hnull t ht, map_zero, map_zero]
  · intro s hs
    simp only [RingHom.comp_apply]
    rw [hΛ.1 s hs, map_zero, map_zero]

theorem matrixFamilyImage_lim_eq_comp {H : Type} {C : Cx D c H} (𝓕 : FamilyThroughAnchor C.loci φ0) (Λ : PB D c →+* SrW D c) (hΛ : IsLimitMapExtension Λ)
    (lS : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hlS : ∀ s, IsLimS D c s (lS s)) (m : ℕ)
    (U : ∀ n, Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (Sbr D c n))
    (u0 : ∀ n, Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (LevelWeightDiamondAlgebra D c n))
    (hu0 : ∀ᶠ n in NatHyperfilter₂, U n = (u0 n).map (toBreveLevelRing D c n)) {L : Type} [Field L] (Z : 𝓕.HeckeRingScalarExtension →+* L)
    (l1 : (∀ n, LevelWeightDiamondAlgebra D c n) →+* L) (hl1 : ∀ s : ∀ n, LevelWeightDiamondAlgebra D c n, l1 s = Z (𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (lS s))))
    (a b : ℕ) : matrixFamilyImage l1 a b u0 = matrixFamilyImage (Z.comp (𝓕.sW.comp Λ)) a b U := by
  ext p q
  simp only [matrixFamilyImage, RingHom.comp_apply, hl1]
  let s : bS D c := show ∀ n, LevelWeightDiamondAlgebra D c n from fun n =>
    if h : p.val < C.rk n (m + 1) ∧ q.val < C.rk n (m + 1) then u0 n ⟨p, h.1⟩ ⟨q, h.2⟩ else 0
  have h1 : Λ (fun n => if h : p.val < C.rk n (m + 1) ∧ q.val < C.rk n (m + 1) then U n ⟨p, h.1⟩ ⟨q, h.2⟩ else 0) =
      Λ (fun n => toBreveLevelRing D c n ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) := by
    rw [← sub_eq_zero, ← map_sub]
    apply hΛ.1
    filter_upwards [hu0] with n hn
    simp only [Pi.sub_apply, s, hn]
    split_ifs <;> simp [toBr_map_zero]
  rw [h1, hΛ.2 s (lS s) (hlS s), ← tens]

theorem chainAt_and_boundaries_of_wittPoint {H : Type} (C : Cx D c H) (𝓕 : FamilyThroughAnchor C.loci φ0)
    (hnull : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → 𝓕.π t = 0) (Λ : PB D c →+* SrW D c) (hΛ : IsLimitMapExtension Λ)
    (lS : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hlS : ∀ s, IsLimS D c s (lS s)) (m : ℕ)
    (U : ∀ n, Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (Sbr D c n)) (hU : Scalar C.loci m U)
    (u0 : ∀ n, Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (LevelWeightDiamondAlgebra D c n))
    (hu0 : ∀ᶠ n in NatHyperfilter₂, U n = (u0 n).map (toBreveLevelRing D c n)) {L : Type} [Field L] (Z : 𝓕.HeckeRingScalarExtension →+* L)
    (y : bT D c →+* L) (hy : ∀ t, y t = Z (𝓕.toW (𝓕.πT t)))
    (l1 : (∀ n, LevelWeightDiamondAlgebra D c n) →+* L) (hl1 : ∀ s : ∀ n, LevelWeightDiamondAlgebra D c n, l1 s = Z (𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (lS s)))) :
    ChainAt C (m + 1) y (matrixFamilyImage l1 _ _ u0) ∧ ∀ x ∈ C.Bc y (m + 1), matrixFamilyImage l1 _ _ u0 *ᵥ x ∈ C.Bc y (m + 1) := by
  rw [matrixFamilyImage_lim_eq_comp 𝓕 Λ hΛ lS hlS m U u0 hu0 Z l1 hl1]
  exact ⟨chainAt_wittPoint C 𝓕 hnull Λ hΛ lS hlS m U hU Z y hy, mulVec_mem_boundaries_wittPoint C 𝓕 hnull Λ hΛ lS hlS m U hU Z y hy⟩

theorem gen_transfer (hBc : UnobstructedFieldExtensionCharZero) {H : Type} (C : Cx D c H) (i : ℕ) {T W : Type} [CommRing T] [IsDomain T]
    [CommRing W] (hW : IsDomain W) (f : T →+* W) (hf : Function.Injective f) (τ : bT D c →+* T)
    {R : ℕ → Type} [∀ n, CommRing (R n)] (lT : (∀ n, R n) →+* T) (u0 : ∀ n, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (R n))
    (hchW : ∀ (L : Type) [Field L] (Z : W →+* L),
      ChainAt C i ((Z.comp f).comp τ) (matrixFamilyImage ((Z.comp f).comp lT) _ _ u0) ∧
      ∀ x ∈ C.Bc ((Z.comp f).comp τ) i, matrixFamilyImage ((Z.comp f).comp lT) _ _ u0 *ᵥ x ∈ C.Bc ((Z.comp f).comp τ) i)
    [CharZero (⊥ : Ideal T).ResidueField] (L : Type) [Field L] (ι : (⊥ : Ideal T).ResidueField →+* L) :
    ChainAt C i ((ι.comp (algebraMap T _)).comp τ) (matrixFamilyImage ((ι.comp (algebraMap T _)).comp lT) _ _ u0) ∧
    ∀ x ∈ C.Bc ((ι.comp (algebraMap T _)).comp τ) i,
      matrixFamilyImage ((ι.comp (algebraMap T _)).comp lT) _ _ u0 *ᵥ x ∈ C.Bc ((ι.comp (algebraMap T _)).comp τ) i := by
  let Zw := algebraMap W (⊥ : Ideal W).ResidueField
  have hgi : Function.Injective (Zw.comp f) := (IsFractionRing.injective W _).comp hf
  let κ : (⊥ : Ideal T).ResidueField →+* (⊥ : Ideal W).ResidueField := IsFractionRing.lift hgi
  have eκ : κ.comp (algebraMap T _) = Zw.comp f := RingHom.ext fun t => by
    rw [RingHom.comp_apply]
    exact IsFractionRing.lift_algebraMap hgi t
  have hg := (hBc B D c H C _ _ κ ((algebraMap T _).comp τ) i).2 R ((algebraMap T _).comp lT) u0
  rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, eκ] at hg
  obtain ⟨hc0, hb0⟩ := hchW _ Zw
  have c0 := hg.1.1 hc0
  have b0 := hg.2.1 hb0
  have hg2 := (hBc B D c H C _ L ι ((algebraMap T _).comp τ) i).2 R ((algebraMap T _).comp lT) u0
  rw [RingHom.comp_assoc, RingHom.comp_assoc]
  exact ⟨hg2.1.2 c0, hg2.2.2 b0⟩

theorem gen_fact (hBc : UnobstructedFieldExtensionCharZero) {H : Type} (C : Cx D c H) (𝓕 : FamilyThroughAnchor C.loci φ0) (A' : Type) [CommRing A'] [IsDomain A']
    (f : 𝓕.TT →+* A') (hf : Function.Injective f) (m : ℕ) (hβ : D.β = m + 1) :
    CharZero (⊥ : Ideal A').ResidueField ∧
      C.IsUnobstructed₂ (m + 1) ((algebraMap A' (⊥ : Ideal A').ResidueField).comp (f.comp 𝓕.πT)) := by
  have hgood : C.Good 𝓕.toCmp.gen := 𝓕.good
  let g : 𝓕.A →+* (⊥ : Ideal A').ResidueField := (algebraMap A' _).comp (f.comp (algebraMap 𝓕.A 𝓕.TT))
  have hg : Function.Injective g := (IsFractionRing.injective A' _).comp (hf.comp (algebraMap_heckeRing_injective 𝓕))
  let ι : FractionRing 𝓕.A →+* (⊥ : Ideal A').ResidueField := IsFractionRing.lift hg
  haveI := hgood.1
  have hcz : CharZero (⊥ : Ideal A').ResidueField := (RingHom.charZero_iff ι.injective).1 inferInstance
  refine ⟨hcz, ?_⟩
  have h1 := (hBc B D c H C (FractionRing 𝓕.A) _ ι 𝓕.toCmp.gen D.β).1.2 hgood.2.1
  have e : ι.comp 𝓕.toCmp.gen = (algebraMap A' _).comp (f.comp 𝓕.πT) := by
    refine RingHom.ext fun t => ?_
    show ι (algebraMap 𝓕.A (FractionRing 𝓕.A) (𝓕.π t)) = _
    rw [IsFractionRing.lift_algebraMap]
    rfl
  rw [e, hβ] at h1
  exact h1

end ArtinGaloisProofs.F8t_gen
