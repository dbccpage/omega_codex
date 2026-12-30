import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_65

theorem mem_of_integral {A S L : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing S] [Algebra A S]
    [Algebra.Smooth A S] [Field L] [Algebra A L] (hinj : Function.Injective (algebraMap A L)) (i : S →ₐ[A] L)
    (hi : Function.Injective i) (x : L) (hx : IsIntegral A x) (hfr : ∃ s : S, ∃ d : A, d ≠ 0 ∧ i s = algebraMap A L d * x) :
    ∃ s : S, i s = x := by
  let K := FractionRing A
  let j : K →ₐ[A] L := IsFractionRing.liftAlgHom (g := Algebra.ofId A L) hinj
  let g : S ⊗[A] K →ₐ[A] L := Algebra.TensorProduct.lift i j fun _ _ => Commute.all _ _
  have form : ∀ q : S ⊗[A] K, ∃ s : S, ∃ d : A, d ≠ 0 ∧ q = s ⊗ₜ[A] (algebraMap A K d)⁻¹ := by
    intro q
    induction q with
    | zero => exact ⟨0, 1, one_ne_zero, by simp⟩
    | tmul s k =>
      obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective A k
      refine ⟨n • s, d, nonZeroDivisors.ne_zero hd, ?_⟩
      rw [TensorProduct.smul_tmul, Algebra.smul_def, div_eq_mul_inv]
    | add q r hq hr =>
      obtain ⟨s, d, hd, rfl⟩ := hq
      obtain ⟨s', d', hd', rfl⟩ := hr
      refine ⟨d' • s + d • s', d * d', mul_ne_zero hd hd', ?_⟩
      have h1 : algebraMap A K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hd
      have h2 : algebraMap A K d' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hd'
      have e1 : d' • (algebraMap A K (d * d'))⁻¹ = (algebraMap A K d)⁻¹ := by
        rw [Algebra.smul_def, map_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ h2, mul_one]
      have e2 : d • (algebraMap A K (d * d'))⁻¹ = (algebraMap A K d')⁻¹ := by
        rw [Algebra.smul_def, map_mul, mul_inv, mul_inv_cancel_left₀ h1]
      rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul, e1, e2]
  have jd : ∀ d : A, j (algebraMap A K d)⁻¹ = (algebraMap A L d)⁻¹ := fun d => by rw [map_inv₀, AlgHom.commutes]
  have ginj : Function.Injective g := (injective_iff_map_eq_zero g).2 fun q hq => by
    obtain ⟨s, d, hd, rfl⟩ := form q
    have : i s * (algebraMap A L d)⁻¹ = 0 := by simpa [g, jd] using hq
    have hs : s = 0 := hi (by simpa [(map_ne_zero_iff _ hinj).2 hd] using this)
    simp [hs]
  obtain ⟨s, d, hd, hs⟩ := hfr
  let q : S ⊗[A] K := s ⊗ₜ[A] (algebraMap A K d)⁻¹
  have hgq : g q = x := by
    simp only [g, q, Algebra.TensorProduct.lift_tmul, jd, hs]
    field_simp [(map_ne_zero_iff _ hinj).2 hd]
  have hq : IsIntegral A q := (isIntegral_algHom_iff g ginj).1 (hgq ▸ hx)
  obtain ⟨t, ht⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := S) (B := K)).2 ⟨q, hq.tower_top⟩
  have im : ∀ t : S ⊗[A] integralClosure A K, ∃ u : S, ((TensorProduct.toIntegralClosure A S K t : integralClosure S (S ⊗[A] K)) : S ⊗[A] K) = u ⊗ₜ[A] 1 := by
    intro t
    induction t with
    | zero => exact ⟨0, by simp⟩
    | tmul u c =>
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 c.2
      refine ⟨a • u, ?_⟩
      show u ⊗ₜ[A] (c : K) = _
      rw [TensorProduct.smul_tmul, ← ha, Algebra.smul_def, mul_one]
    | add t r h1 h2 =>
      obtain ⟨u, hu⟩ := h1
      obtain ⟨u', hu'⟩ := h2
      exact ⟨u + u', by simp [hu, hu', TensorProduct.add_tmul]⟩
  obtain ⟨u, hu⟩ := im t
  rw [ht] at hu
  refine ⟨u, ?_⟩
  have : g q = g (u ⊗ₜ[A] 1) := congrArg g hu
  simpa [g, hgq] using this.symm

theorem extend_normal {A Z T : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing Z] [IsDomain Z]
    [CommRing T] [IsDomain T] [Algebra A Z] [Module.Finite A Z] (hAZ : Function.Injective (algebraMap A Z))
    (φ : Z →+* T) (a : Z) (ha : φ a ≠ 0) [Algebra.Etale A (Localization.Away a)] :
    ∃ ψ : integralClosure Z (FractionRing Z) →+* integralClosure T (FractionRing T),
      ∀ z, (ψ (algebraMap Z (integralClosure Z (FractionRing Z)) z) : FractionRing T) = algebraMap T (FractionRing T) (φ z) := by
  let L := FractionRing Z
  let S := Localization.Away a
  have a0 : a ≠ 0 := fun h => ha (by simp [h])
  have hu : IsUnit (algebraMap Z L a) := isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective Z L)).2 a0)
  let i0 : S →+* L := IsLocalization.Away.lift a hu
  have hi0 : ∀ z, i0 (algebraMap Z S z) = algebraMap Z L z := fun z => IsLocalization.Away.lift_eq a hu z
  have inj : Function.Injective i0 := by
    refine (injective_iff_map_eq_zero i0).2 fun s hs => ?_
    obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj a s
    have h := congrArg i0 hz
    rw [map_mul, hs, zero_mul, hi0] at h
    rw [(map_eq_zero_iff _ (IsFractionRing.injective Z L)).1 h.symm, map_zero] at hz
    exact ((IsLocalization.Away.algebraMap_isUnit a).pow n).mul_left_eq_zero.1 hz
  have hcomm : ∀ r, i0 (algebraMap A S r) = algebraMap A L r := fun r => by
    rw [IsScalarTower.algebraMap_apply A Z S, hi0, ← IsScalarTower.algebraMap_apply]
  let iA : S →ₐ[A] L := { i0 with commutes' := hcomm }
  have hiA : ∀ s, iA s = i0 s := fun _ => rfl
  have hL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A Z L]
    exact (IsFractionRing.injective Z L).comp hAZ
  have key : ∀ x : integralClosure Z L, ∃ s : S, i0 s = x := by
    rintro ⟨x, hx⟩
    obtain ⟨z, w, hw, hxe⟩ := IsFractionRing.div_surjective Z x
    have w0 : w ≠ 0 := nonZeroDivisors.ne_zero hw
    obtain ⟨d, hd, d0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.comap_ne_bot_of_integral_mem (R := A) (I := Ideal.span {w}) w0 (Ideal.mem_span_singleton_self w) (Algebra.IsIntegral.isIntegral w))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hd)
    obtain ⟨s, hs⟩ := mem_of_integral hL iA inj x (isIntegral_trans x hx) ⟨algebraMap Z S (c * z), d, d0, by
      have w1 : algebraMap Z L w ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Z L)).2 w0
      rw [hiA, hi0, IsScalarTower.algebraMap_apply A Z L, hc, ← hxe, map_mul, map_mul]
      rw [mul_comm (algebraMap Z L w), mul_assoc, mul_div_cancel₀ _ w1]⟩
    exact ⟨s, hs⟩
  choose r hr using key
  let r' : integralClosure Z L →+* S :=
    { toFun := r
      map_one' := inj (by simp [hr])
      map_mul' := fun x y => inj (by simp [hr])
      map_zero' := inj (by simp [hr])
      map_add' := fun x y => inj (by simp [hr]) }
  have hv : IsUnit (((algebraMap T (FractionRing T)).comp φ) a) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective T (FractionRing T))).2 ha)
  let f : integralClosure Z L →+* FractionRing T := (IsLocalization.Away.lift a hv).comp r'
  have hf : ∀ z, f (algebraMap Z (integralClosure Z L) z) = algebraMap T (FractionRing T) (φ z) := fun z => by
    have : r' (algebraMap Z (integralClosure Z L) z) = algebraMap Z S z := inj (by
      show i0 (r _) = _
      rw [hr, hi0]; rfl)
    show IsLocalization.Away.lift a hv (r' _) = _
    rw [this, IsLocalization.Away.lift_eq]; rfl
  exact ⟨f.codRestrict (integralClosure T (FractionRing T)) fun x =>
    IsIntegral.map_of_comp_eq φ f (RingHom.ext fun z => (hf z).symm) (Algebra.IsIntegral.isIntegral x), hf⟩

end ArtinGaloisProofs.f6_65

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.recognitionOfClosedPoints_holds : ArtinGalois.Fam.RecognitionOfClosedPoints := by
  unfold ArtinGalois.Fam.RecognitionOfClosedPoints
  intro _ _ h64
  unfold ArtinGalois.Fam.FamilyRecognition
  intro B D c H C hC J b Z 𝔸 _ _ φ pts hpts hbot ⟨L, _, y, hgood, hker⟩
  obtain ⟨huniq, hZ⟩ := h64 B D c H C hC J b
  obtain ⟨-, hinj, hfin, ⟨J', hJ', het⟩, -⟩ := hZ Z
  have hXI : b.OccurringPointsIdeal C ≤ RingHom.ker φ := by
    intro t ht
    have : φ t ∈ sInf pts := by
      refine Submodule.mem_sInf.2 fun P hP => ?_
      obtain ⟨L', _, y', rfl, hocc⟩ := hpts P hP
      exact Submodule.mem_sInf.1 ht (RingHom.ker (y'.comp φ)) ⟨L', inferInstance, y'.comp φ, rfl, hocc⟩
    rw [hbot] at this
    exact this
  have hp : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le hXI
  have hle : Q ≤ RingHom.ker (y.comp φ) := fun t ht => by
    rw [RingHom.mem_ker, RingHom.comp_apply, show φ t = 0 from hQle ht, map_zero]
  have hπφ : RingHom.ker Z.π ≤ RingHom.ker φ :=
    (huniq L (y.comp φ) hgood).unique ⟨hQ, hle⟩ ⟨Z.comp, hker⟩ ▸ hQle
  refine ⟨hπφ, ?_⟩
  let φ' : Z.Z →+* 𝔸 := Z.π.liftOfSurjective Z.surj ⟨φ, hπφ⟩
  have hφ' : ∀ t, φ' (Z.π t) = φ t := fun t => RingHom.liftOfRightInverse_comp_apply _ _ _ _ t
  have e : (y.comp φ').comp Z.π = y.comp φ := RingHom.ext fun t => congrArg y (hφ' t)
  obtain ⟨a, haJ, hya⟩ := (hJ' L (y.comp φ')).1 (by rw [e]; exact hgood)
  have ha : φ' a ≠ 0 := fun h => hya (by simp [h])
  obtain ⟨_, _⟩ := ArtinGaloisProofs.f6_65.familyBase_isDomain_isIntegrallyClosed b
  have := het a haJ
  obtain ⟨ψ, hψ⟩ := ArtinGaloisProofs.f6_65.extend_normal hinj φ' a ha
  exact ⟨ψ, fun t => by rw [hψ, hφ']⟩
