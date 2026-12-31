module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Forms
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.TransversalProductsRadical
public import Gln.AbcConjecture.NumberFields.Preliminaries.SpreadingOut.IntegralChart
public import Gln.AbcConjecture.NumberFields.Preliminaries.Fibre.EtaleNormal

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

abbrev frameElement (M : ℕ) (f : Frame g M) : modularRing g M :=
  ⟨frameForm M f, frameForm_mem_modularRing M f⟩

abbrev thetaElement (M : ℕ) (a : Characteristic g M) : modularRing g M :=
  ⟨thetaNull M a, thetaNull_mem_modularRing M a⟩

private def toField (g M : ℕ) : modularRing g M →ₐ[ℚ] BaseField g :=
  (IsScalarTower.toAlgHom ℚ (BaseRing g) (BaseField g)).comp (modularRing g M).val

private theorem toField_apply (r : modularRing g M) :
    toField g M r = algebraMap (BaseRing g) (BaseField g) r.1 := rfl

private theorem toField_injective (g M : ℕ) : Function.Injective (toField g M) :=
  (IsFractionRing.injective (BaseRing g) (BaseField g)).comp Subtype.val_injective

private theorem toField_mem (r : modularRing g M) : toField g M r ∈ modularSub g M :=
  ⟨r.1, r.2, rfl⟩

private theorem etale_ringEquiv_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} (hf : f.Etale) (e : S ≃+* T) : (e.toRingHom.comp f).Etale := by
  algebraize [f, e.toRingHom.comp f]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

private theorem exists_finite_adjoin_eq_top (hfin : ModularFinite g M) :
    ∃ s : Set (modularRing g M), s.Finite ∧ Algebra.adjoin ℚ s = ⊤ := by
  obtain ⟨s, hs⟩ := hfin
  refine ⟨Subtype.val ⁻¹' (s : Set (BaseRing g)) ∪ Set.range (thetaElement M), ?_, ?_⟩
  · exact (s.finite_toSet.preimage Subtype.val_injective.injOn).union (Set.finite_range _)
  refine eq_top_iff.mpr fun r _ ↦ ?_
  have hr : r.1 ∈ (Algebra.adjoin ℚ (Subtype.val ⁻¹' (s : Set (BaseRing g)) ∪
      Set.range (thetaElement M))).map (modularRing g M).val := by
    rw [← Algebra.adjoin_image]
    have hmem : r.1 ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M)))
        (s : Set (BaseRing g)) := by
      have h := r.2
      rw [← SetLike.mem_coe, hs] at h
      exact h
    suffices h : ∀ z ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M)))
        (s : Set (BaseRing g)), z ∈ Algebra.adjoin ℚ (Subtype.val '' (Subtype.val ⁻¹' (s : Set (BaseRing g)) ∪
          Set.range (thetaElement M))) from h _ hmem
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      have hyR : y ∈ modularRing g M := by
        rw [← SetLike.mem_coe, hs]
        exact Submodule.subset_span hy
      exact Algebra.subset_adjoin ⟨⟨y, hyR⟩, Or.inl hy, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a y _ hy =>
      rw [Algebra.smul_def]
      refine mul_mem (Algebra.adjoin_mono ?_ a.2) hy
      rintro _ ⟨c, rfl⟩
      exact ⟨thetaElement M c, Or.inr ⟨c, rfl⟩, rfl⟩
  obtain ⟨r', hr', he⟩ := hr
  obtain rfl : r' = r := Subtype.ext he
  exact hr'

private theorem toField_zero : toField g M 0 = 0 := map_zero (toField g M)

private theorem toField_add (a b : modularRing g M) : toField g M (a + b) = toField g M a + toField g M b :=
  map_add (toField g M) a b

private theorem toField_mul (a b : modularRing g M) : toField g M (a * b) = toField g M a * toField g M b :=
  map_mul (toField g M) a b

private theorem toField_pow (a : modularRing g M) (k : ℕ) : toField g M (a ^ k) = toField g M a ^ k :=
  map_pow (toField g M) a k

private theorem etale_of_subsingleton {P S : Type*} [CommRing P] [CommRing S] [Subsingleton S] (φ : P →+* S) :
    φ.Etale := by
  let : Algebra P S := φ.toAlgebra
  have : IsLocalization.Away (0 : P) S :=
    IsLocalization.Away.mk 0 (isUnit_of_subsingleton _) (fun _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩)
      (fun _ _ _ ↦ ⟨1, by simp⟩)
  exact Algebra.Etale.of_isLocalizationAway (0 : P)

private theorem etale_away_of_isUnit_mul {R ι : Type*} [CommRing R] [Algebra ℚ R] {u t : R} (hu : IsUnit u)
    (x : ι → R)
    (h : (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away (u * t)).toRingHom.Etale) :
    (aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away t).toRingHom.Etale := by
  have : IsLocalization.Away (u * t) (Localization.Away t) :=
    IsLocalization.Away.of_associated (r := t) ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩
  let e₀ := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t)) (Localization.Away t)
  let e := e₀.restrictScalars ℚ
  have hcomp : e.toAlgHom.comp (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i)) =
      aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :=
    MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      exact e₀.commutes (x i)
  rw [← hcomp]
  exact etale_ringEquiv_comp h e.toRingEquiv

private theorem toField_mem_adjoin {s : Set (modularRing g M)} (hsgen : Algebra.adjoin ℚ s = ⊤)
    (t' : BaseField g) (c : modularRing g M) :
    toField g M c ∈ Algebra.adjoin ℚ (insert t' (toField g M '' s)) := by
  refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
  rw [Algebra.adjoin_image, hsgen]
  exact ⟨c, Algebra.mem_top, rfl⟩

private theorem det_jacobian_frame (f : Frame g M) :
    (Matrix.of fun a j ↦ jacobianDerivation (g := g) a (toField g M (thetaElement M (f j)))).det =
      toField g M (frameElement M f) :=
  det_jacobianDerivation fun j ↦ thetaNull M (f j)

private theorem det_updateCol_mem {s : Set (modularRing g M)} (hsgen : Algebra.adjoin ℚ s = ⊤)
    (t' : BaseField g) (f : Frame g M) (y : modularRing g M) (i : BaseIndex g) :
    ((Matrix.of fun a j ↦ jacobianDerivation (g := g) a (toField g M (thetaElement M (f j)))).updateCol i
      fun a ↦ jacobianDerivation a (toField g M y)).det ∈ Algebra.adjoin ℚ (insert t' (toField g M '' s)) := by
  have hmat : (Matrix.of fun a j ↦ jacobianDerivation (g := g) a
      (toField g M (thetaElement M (f j)))).updateCol i (fun a ↦ jacobianDerivation a (toField g M y)) =
      Matrix.of fun a j ↦ jacobianDerivation a (algebraMap (BaseRing g) (BaseField g)
        (Function.update (fun s ↦ thetaNull M (f s)) i y.1 j)) := by
    ext a j
    simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  rw [hmat, det_jacobianDerivation]
  exact toField_mem_adjoin hsgen t' ⟨_, modularJacobian_mem_modularRing y.2 f i⟩

private theorem exists_etale_away_mul (hfin : ModularFinite g M) (htr : ModularTranscendence g M)
    (f : Frame g M) (h0 : frameForm M f ≠ 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (aeval (fun i ↦ algebraMap (modularRing g M)
      (Localization.Away (algebraMap ℚ (modularRing g M) a * frameElement M f)) (thetaElement M (f i))) :
        MvPolynomial (BaseIndex g) ℚ →ₐ[ℚ] _).toRingHom.Etale := by
  have hne : toField g M (frameElement M f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (BaseRing g) (BaseField g))).mpr h0
  obtain ⟨s, hsfin, hsgen⟩ := exists_finite_adjoin_eq_top hfin
  exact SmoothFamily.exists_etale_aeval_away_of_jacobian (A := ℚ) (K := ℚ) (H := BaseField g) (toField g M)
    (toField_injective g M) s hsfin hsgen (frameElement M f) (toField g M (frameElement M f))⁻¹
    (mul_inv_cancel₀ hne) (fun i ↦ thetaElement M (f i)) (fun i ↦ jacobianDerivation i)
    (toField g M (frameElement M f))⁻¹ (Algebra.subset_adjoin (Set.mem_insert _ _))
    (by rw [det_jacobian_frame]; exact inv_mul_cancel₀ hne) (fun y _ i ↦ det_updateCol_mem hsgen _ f y i) htr

theorem etale_away_frameElement (hfin : ModularFinite g M) (htr : ModularTranscendence g M) (f : Frame g M) :
    (aeval (fun i => algebraMap (modularRing g M) (Localization.Away (frameElement M f)) (thetaElement M (f i))) :
      MvPolynomial (BaseIndex g) ℚ →ₐ[ℚ] Localization.Away (frameElement M f)).toRingHom.Etale := by
  by_cases h0 : frameForm M f = 0
  · have ht : frameElement M f = 0 := Subtype.ext h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (frameElement M f))
      (frameElement M f)
    have h1 : algebraMap (modularRing g M) (Localization.Away (frameElement M f)) (frameElement M f) = 0 :=
      (congrArg (algebraMap (modularRing g M) (Localization.Away (frameElement M f))) ht).trans (map_zero _)
    rw [h1, isUnit_zero_iff] at hu
    have := subsingleton_of_zero_eq_one hu
    exact etale_of_subsingleton _
  obtain ⟨a, ha, het⟩ := exists_etale_away_mul hfin htr f h0
  exact etale_away_of_isUnit_mul ((IsUnit.mk0 a ha).map _) _ het

private theorem exists_mul_pow_eq_of_isIntegrallyClosed {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] (hinj : Function.Injective (algebraMap R K)) {t : R} (ht : t ≠ 0)
    [IsIntegrallyClosed (Localization.Away t)] {p q : R}
    (hx : IsIntegral R (algebraMap R K p / algebraMap R K q)) :
    ∃ (k : ℕ) (c : R), algebraMap R K c = algebraMap R K p / algebraMap R K q * algebraMap R K t ^ k := by
  classical
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hunit : ∀ y : Submonoid.powers t, IsUnit (algebraMap R K y) := by
    rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    exact IsUnit.mk0 _ (by rw [map_pow]; exact pow_ne_zero k ((map_ne_zero_iff _ hinj).mpr ht))
  let l : Localization.Away t →+* K := IsLocalization.lift hunit
  have hl : ∀ r, l (algebraMap R _ r) = algebraMap R K r := IsLocalization.lift_eq hunit
  have hinjl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).mpr fun z hz ↦ ?_
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) z
    change IsLocalization.mk' _ c s = z at hcs
    subst hcs
    have h := (IsLocalization.lift_mk'_spec hunit c 0 s).mp hz
    rw [mul_zero] at h
    have hc : c = 0 := hinj (by rw [h, map_zero])
    rw [hc, IsLocalization.mk'_zero]
  let : Algebra (Localization.Away t) K := l.toAlgebra
  have : IsScalarTower R (Localization.Away t) K := IsScalarTower.of_algebraMap_eq fun r ↦ (hl r).symm
  let L := IsFractionRing.liftAlgHom (R := Localization.Away t) (K := FractionRing (Localization.Away t))
    (g := Algebra.ofId (Localization.Away t) K) hinjl
  set x' : FractionRing (Localization.Away t) :=
    algebraMap _ _ (algebraMap R (Localization.Away t) p) / algebraMap _ _ (algebraMap R (Localization.Away t) q)
    with hx'
  have hL : ∀ z : Localization.Away t, L (algebraMap _ (FractionRing (Localization.Away t)) z) = l z :=
    fun z ↦ IsFractionRing.lift_algebraMap hinjl z
  have hLx : L x' = algebraMap R K p / algebraMap R K q := by
    rw [hx', map_div₀, hL, hL]
    exact congrArg₂ (· / ·) (hl p) (hl q)
  have hxA : IsIntegral (Localization.Away t) (algebraMap R K p / algebraMap R K q) := hx.tower_top
  rw [← hLx] at hxA
  have hx'A : IsIntegral (Localization.Away t) x' := (isIntegral_algHom_iff L L.toRingHom.injective).mp hxA
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (Localization.Away t))).mp hx'A
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) y
  change IsLocalization.mk' _ c s = y at hcs
  subst hcs
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨k, c, ?_⟩
  have hly : l (IsLocalization.mk' (Localization.Away t) c s) = algebraMap R K p / algebraMap R K q := by
    rw [← hLx, ← hy, hL]
  have h := (IsLocalization.lift_mk'_spec hunit c _ s).mp hly
  rw [← hk, map_pow] at h
  rw [h, mul_comm]

private theorem isIntegrallyClosed_away (hfin : ModularFinite g M) (htr : ModularTranscendence g M)
    (f : Frame g M) (h0 : frameForm M f ≠ 0) : IsIntegrallyClosed (Localization.Away (frameElement M f)) := by
  have ht0 : frameElement M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have : IsDomain (Localization.Away (frameElement M f)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht0)
  let : Algebra (MvPolynomial (BaseIndex g) ℚ) (Localization.Away (frameElement M f)) :=
    (aeval (fun i ↦ algebraMap (modularRing g M) (Localization.Away (frameElement M f))
      (thetaElement M (f i))) : MvPolynomial (BaseIndex g) ℚ →ₐ[ℚ] _).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (BaseIndex g) ℚ) (Localization.Away (frameElement M f)) :=
    etale_away_frameElement hfin htr f
  exact AbcNumberFields.Preliminaries₃.isIntegrallyClosed_of_etale (P := MvPolynomial (BaseIndex g) ℚ)

private theorem exists_eq_div {x : BaseField g} (hx : x ∈ modularField g M) :
    ∃ p q : modularRing g M, x = toField g M p / toField g M q := by
  rw [modularField, Subfield.mem_closure_iff] at hx
  obtain ⟨p, hp, q, hq, rfl⟩ := hx
  rw [← Subalgebra.coe_toSubring, Subring.closure_eq] at hp hq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  exact ⟨⟨p', hp'⟩, ⟨q', hq'⟩, rfl⟩

private theorem isIntegral_of_modularSub {x : BaseField g} (hxi : IsIntegral (modularSub g M) x) :
    IsIntegral (modularRing g M) x := by
  let e : modularRing g M ≃ₐ[ℚ] modularSub g M := Subalgebra.equivMapOfInjective (modularRing g M)
    (IsScalarTower.toAlgHom ℚ (BaseRing g) (BaseField g)) (IsFractionRing.injective (BaseRing g) (BaseField g))
  have hcomp : (algebraMap (modularRing g M) (BaseField g)).comp e.symm.toRingHom =
      (RingHom.id (BaseField g)).comp (algebraMap (modularSub g M) (BaseField g)) := by
    ext s
    exact congrArg Subtype.val (e.apply_symm_apply s)
  exact IsIntegral.map_of_comp_eq _ _ hcomp hxi

private theorem exists_mul_pow_frameForm_mem (hfin : ModularFinite g M) (htr : ModularTranscendence g M)
    (f : Frame g M) {x : BaseField g} (hx : x ∈ modularField g M) (hxi : IsIntegral (modularSub g M) x) :
    ∃ k : ℕ, x * toField g M (frameElement M f) ^ k ∈ modularSub g M := by
  by_cases h0 : frameForm M f = 0
  · refine ⟨1, ?_⟩
    have h1 : toField g M (frameElement M f) = 0 := by
      rw [toField_apply]
      exact (congrArg _ h0).trans (map_zero _)
    rw [h1, pow_one, mul_zero]
    exact zero_mem _
  have ht0 : frameElement M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have := isIntegrallyClosed_away hfin htr f h0
  obtain ⟨p, q, rfl⟩ := exists_eq_div hx
  obtain ⟨k, c, hc⟩ := exists_mul_pow_eq_of_isIntegrallyClosed (K := BaseField g) (toField_injective g M) ht0
    (isIntegral_of_modularSub hxi)
  refine ⟨k, ?_⟩
  have hc' : toField g M c = toField g M p / toField g M q * toField g M (frameElement M f) ^ k := hc
  rw [← hc']
  exact toField_mem c

theorem exists_mul_pow_chiCombinationForm_mem (hfin : ModularFinite g M) (htr : ModularTranscendence g M)
    (hrad : TransversalRadical g M) {n : (Characteristic g 2 → Characteristic g M) → ℤ}
    (hn : ∀ σ, n σ ≠ 0 → IsParityTransversal σ) {x : BaseField g} (hx : x ∈ modularField g M)
    (hxi : IsIntegral (modularSub g M) x) :
    ∃ m : ℕ, x * algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n) ^ m ∈ modularSub g M := by
  classical
  let J : Ideal (modularRing g M) :=
    { carrier := {r | x * toField g M r ∈ modularSub g M}
      add_mem' := fun {a b} ha hb ↦ by
        change x * toField g M (a + b) ∈ modularSub g M
        rw [toField_add, mul_add]
        exact add_mem ha hb
      zero_mem' := by
        change x * toField g M 0 ∈ modularSub g M
        rw [toField_zero, mul_zero]
        exact zero_mem _
      smul_mem' := fun c r hr ↦ by
        change x * toField g M (c * r) ∈ modularSub g M
        rw [toField_mul, mul_left_comm]
        exact mul_mem (toField_mem c) hr }
  have hW : ∀ f, frameElement M f ∈ J.radical := fun f ↦ by
    obtain ⟨k, hk⟩ := exists_mul_pow_frameForm_mem hfin htr f hx hxi
    refine ⟨k, ?_⟩
    change x * toField g M (frameElement M f ^ k) ∈ modularSub g M
    rwa [toField_pow]
  have hspan : Ideal.span (Set.range fun f : Frame g M => frameElement M f) ≤ J.radical :=
    Ideal.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact hW f)
  have hT : ∀ σ, IsParityTransversal σ → transversalElement M σ ∈ J.radical := fun σ hσ ↦ by
    have h := Ideal.radical_mono hspan (hrad.1 σ hσ).1
    rwa [Ideal.radical_idem] at h
  have hsum : (⟨chiCombinationForm M n, chiCombinationForm_mem_modularRing M n⟩ : modularRing g M) =
      ∑ σ, (n σ : modularRing g M) * transversalElement M σ := by
    apply Subtype.ext
    simp [chiCombinationForm]
  have hch : (⟨chiCombinationForm M n, chiCombinationForm_mem_modularRing M n⟩ : modularRing g M) ∈ J.radical := by
    rw [hsum]
    refine Ideal.sum_mem _ fun σ _ ↦ ?_
    by_cases h : n σ = 0
    · simp [h]
    · exact Ideal.mul_mem_left _ _ (hT σ (hn σ h))
  obtain ⟨m, hm⟩ := hch
  refine ⟨m, ?_⟩
  have h : x * toField g M (⟨chiCombinationForm M n, chiCombinationForm_mem_modularRing M n⟩ ^ m) ∈ modularSub g M := hm
  rwa [toField_pow] at h

end AbcNumberFields.ThetaHeights
