import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Hurwitz.Coordinates
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Chart

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open MvPolynomial Hurwitz TensorProduct

variable {k A B R ι : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]

namespace Slices

structure IsTangent (t : A →ₐ[k] B) (δ : A →+ B) : Prop where
  leibniz : ∀ a b, δ (a * b) = δ a * t b + t a * δ b
  const : ∀ c, δ (algebraMap k A c) = 0

theorem IsTangent.derivation (D : Derivation k A A) : IsTangent (.id k A) D.toLinearMap.toAddMonoidHom :=
  ⟨by simp [add_comm, mul_comm], D.map_algebraMap⟩

theorem IsTangent.comp {t : A →ₐ[k] B} {δ : A →+ B} (h : IsTangent t δ) (φ : R →ₐ[k] A) :
    IsTangent (t.comp φ) (δ.comp (φ : R →+* A)) := ⟨by simp [h.leibniz], by simp [h.const]⟩

theorem IsTangent.map {t : A →ₐ[k] B} {δ : A →+ B} (h : IsTangent t δ) (φ : B →ₐ[k] R) :
    IsTangent (φ.comp t) (((φ : B →+* R) : B →+ R).comp δ) := ⟨by simp [h.leibniz], by simp [h.const]⟩

theorem IsTangent.exists_mem {t : A →ₐ[k] B} {δ : A →+ B} (h : IsTangent t δ) : ∃ l ∈ tangent t, l.toAddMonoidHom = δ :=
  ⟨⟨δ, by simp [Algebra.smul_def, h.leibniz, h.const]⟩, h.leibniz, rfl⟩

theorem exists_algHom_comp_eq {σ : R →ₐ[k] B} {θ : A →ₐ[k] B} (hσ : Function.Injective σ) (h : ∀ a, θ a ∈ σ.range) :
    ∃ η : A →ₐ[k] R, σ.comp η = θ :=
  ⟨(AlgEquiv.ofInjective σ hσ).symm.toAlgHom.comp (θ.codRestrict _ h), AlgHom.ext fun a =>
    congrArg Subtype.val ((AlgEquiv.ofInjective σ hσ).apply_symm_apply ⟨θ a, h a⟩)⟩

omit [Algebra k A] in
open Polynomial in
theorem isCoprime_map_iff {f h : A[X]} (hf : f.Monic) (φ : A →+* k) :
    IsCoprime (f.map φ) (h.map φ) ↔ φ (f.resultant h) ≠ 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := φ) (p := h))
  rw [← isUnit_resultant_iff_isCoprime (hf.map φ), ← resultant_map_map, hm, resultant_add_right_deg _ _ _ _ _ le_rfl,
    ← hf.natDegree_map φ, (hf.map φ).coeff_natDegree, one_pow, one_mul, isUnit_iff_ne_zero]

variable (k ι) in
theorem isCoordinates_X : IsCoordinates k (X : ι → MvPolynomial ι k) :=
  .of_bijective (by rw [aeval_X_left]; exact Function.bijective_id)

end Slices

namespace Hurwitz.IsCoordinates
open Slices
variable {x : ι → A} (h : IsCoordinates k x)
include h

theorem etale {φ : A →ₐ[k] B} (hφ : IsCoordinates k fun i => φ (x i)) : φ.toRingHom.Etale := by
  rw [IsCoordinates, ← comp_aeval] at hφ
  algebraize [(aeval (R := k) x).toRingHom, φ.toRingHom, φ.toRingHom.comp (aeval (R := k) x).toRingHom]
  have : Algebra.Etale (MvPolynomial ι k) A := h
  have : Algebra.Etale (MvPolynomial ι k) B := hφ
  exact Algebra.Etale.of_restrictScalars (MvPolynomial ι k) A B

theorem of_equiv {ι' : Type} (e : ι' ≃ ι) {y : ι' → A} (hy : ∀ i, ∃ c : k, c ≠ 0 ∧ y i = c • x (e i)) :
    IsCoordinates k y := by
  choose c hc hy using hy
  let σ : MvPolynomial ι' k ≃ₐ[k] MvPolynomial ι k := .ofAlgHom (aeval fun i => c i • X (e i))
    (aeval fun i => (c (e.symm i))⁻¹ • X (e.symm i)) (algHom_ext (by simp [hc])) (algHom_ext (by simp [hc]))
  convert ((isCoordinates_X k ι').comp (φ := σ.toAlgHom) (.of_bijective σ.bijective)).comp (φ := aeval x) h
  simp [σ, hy]

theorem isNoetherianRing [Finite ι] : IsNoetherianRing A :=
  have := h.smooth
  Algebra.FiniteType.isNoetherianRing k A

theorem exists_derivation [Fintype ι] (c : ι → A) : ∃ D : Derivation k A A, ∀ i, D (x i) = c i := by
  classical
  exact ⟨∑ i, c i • h.field i, by simp⟩

theorem eq_zero {t : A →ₐ[k] B} {δ : A →+ B} (hδ : IsTangent t δ) (h₀ : ∀ i, δ (x i) = 0) (a : A) : δ a = 0 := by
  obtain ⟨l, hl, rfl⟩ := hδ.exists_mem
  rw [h.separates t l hl h₀]; rfl

theorem eq_sum {κ : Type} [Fintype κ] {t : A →ₐ[k] B} {δ : A →+ B} (hδ : IsTangent t δ) (c : κ → B)
    (D : κ → Derivation k A A) (e : ∀ i, δ (x i) = ∑ l, c l * t (D l (x i))) (a : A) : δ a = ∑ l, c l * t (D l a) := by
  refine sub_eq_zero.1 (h.eq_zero (t := t) (δ := .mk' (fun a => δ a - ∑ l, c l * t (D l a)) fun a b => ?_)
    ⟨fun a b => ?_, by simp [hδ.const]⟩ (fun i => sub_eq_zero.2 (e i)) a)
  · simp [mul_add, Finset.sum_add_distrib]; ring
  · simp [hδ.leibniz, mul_add, Finset.sum_add_distrib, mul_left_comm (c _), ← Finset.mul_sum]; ring

theorem exists_isDomain_away [Fintype ι] [CharZero k] (t : A →ₐ[k] k) {a : A} (ha : t a ≠ 0) :
    ∃ r : A, t r ≠ 0 ∧ a ∣ r ∧ IsDomain (Localization.Away r) := by
  have := RingHom.ker_isPrime t
  obtain ⟨q, hmin, hm⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := RingHom.ker t))
  have hq := hmin.1.1
  obtain ⟨r, hr, h₀⟩ := h.exists_mul_eq_zero hm fun i _ => derivation_mem_minimalPrimes _ hmin
  have ht : t (a * r) ≠ 0 := by simp [ha, hr]
  refine ⟨a * r, ht, dvd_mul_right .., ?_⟩
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (.powers (a * r)) (Localization.Away (a * r)) q hq
    (Set.disjoint_left.2 fun _ ⟨n, e⟩ h => ht (hm (hq.mem_of_pow_mem n (by rwa [← e] at h))))
  rw [(Ideal.map_eq_bot_iff_le_ker _).2 fun f hf => (IsLocalization.map_eq_zero_iff (.powers (a * r)) _ f).2
    ⟨⟨_, Submonoid.mem_powers _⟩, by simp [mul_assoc, show r * f = 0 from h₀ f hf]⟩] at hp
  exact .of_bot_isPrime _

theorem exists_mul_eq {f f' : A →ₐ[k] B} (hx : ∀ i, f (x i) = f' (x i)) (t : B →ₐ[k] R) (ht : t.comp f = t.comp f') :
    ∃ e, t e = 1 ∧ ∀ a, (f' a - f a) * e = 0 := by
  algebraize [(aeval (R := k) x).toRingHom, f.toRingHom.comp (aeval (R := k) x).toRingHom]
  have : Algebra.Etale (MvPolynomial ι k) A := h
  have e : f'.comp (aeval x) = f.comp (aeval x) := algHom_ext (by simp [hx])
  let F := Algebra.TensorProduct.productMap (R := MvPolynomial ι k) ⟨f.toRingHom, fun _ => rfl⟩
    ⟨f'.toRingHom, fun p => congr($e p)⟩
  have hF (a b) : F (a ⊗ₜ b) = f a * f' b := rfl
  obtain ⟨z, hz, h₁⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := MvPolynomial ι k) (S := A)).1 inferInstance
  have (z : A ⊗[MvPolynomial ι k] A) : t (F z) = t (f (Algebra.TensorProduct.lmul' _ z)) := by
    induction z with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [hF, show t (f b) = t (f' b) from congr($ht b)]
  exact ⟨F z, by rw [this, h₁, map_one, map_one], fun a => by simpa [hF] using congrArg F (hz a)⟩

theorem hom_ext [IsDomain B] {f f' : A →ₐ[k] B} (hx : ∀ i, f (x i) = f' (x i)) (t : B →ₐ[k] k)
    (ht : t.comp f = t.comp f') : f = f' := by
  obtain ⟨e, he, h⟩ := h.exists_mul_eq hx t ht
  exact AlgHom.ext fun a => (sub_eq_zero.1 ((mul_eq_zero.1 (h a)).resolve_right fun h => by simp [h] at he)).symm

theorem exists_etaleNhd (u : A →ₐ[k] k) (t : B →ₐ[k] k) {z : ι → B} (hz : ∀ i, t (z i) = u (x i)) :
    ∃ (N : EtaleNhd t) (ψ : A →ₐ[k] N.B), N.point.comp ψ = u ∧ ∀ i, ψ (x i) = N.hom (z i) := by
  algebraize [(aeval (R := k) x).toRingHom, (aeval (R := k) z).toRingHom, (t.comp (aeval (R := k) z)).toRingHom]
  have : Algebra.Etale (MvPolynomial ι k) A := h
  have e : u.comp (aeval x) = t.comp (aeval z) := algHom_ext (by simp [hz])
  let F := Algebra.TensorProduct.productMap (R := MvPolynomial ι k) ⟨t.toRingHom, fun _ => rfl⟩
    ⟨u.toRingHom, fun p => congr($e p)⟩
  have hF (a b) : F (a ⊗ₜ b) = t a * u b := rfl
  refine ⟨⟨B ⊗[MvPolynomial ι k] A, IsScalarTower.toAlgHom k B _, F.restrictScalars k,
    RingHom.etale_algebraMap.2 inferInstance, fun a => (hF a 1).trans (by simp)⟩,
    Algebra.TensorProduct.includeRight.restrictScalars k, AlgHom.ext fun a => (hF 1 a).trans (by simp), fun i => ?_⟩
  have := Algebra.TensorProduct.tmul_one_eq_one_tmul (A := B) (B := A) (X i : MvPolynomial ι k)
  rw [show algebraMap _ B _ = z i from aeval_X z i, show algebraMap _ A _ = x i from aeval_X x i] at this
  exact this.symm

theorem exists_isDomain [CharZero k] {κ : Type} [Fintype κ] {y : κ → B} (hy : IsCoordinates k y) (u : A →ₐ[k] k)
    (t : B →ₐ[k] k) {z : ι → B} (hz : ∀ i, t (z i) = u (x i)) {a : A} (ha : u a ≠ 0) :
    ∃ (N : EtaleNhd t) (ψ : A →ₐ[k] N.B), IsDomain N.B ∧ IsUnit (ψ a) ∧ N.point.comp ψ = u ∧
      ∀ i, ψ (x i) = N.hom (z i) := by
  obtain ⟨N, ψ, rfl, hψ⟩ := h.exists_etaleNhd u t hz
  obtain ⟨r, hr, har, hd⟩ := (hy.comp N.etale).exists_isDomain_away N.point (a := ψ a) ha
  exact ⟨N.trans (.away hr), (EtaleNhd.away hr).hom.comp ψ, hd,
    IsLocalization.Away.isUnit_of_dvd r har, AlgHom.ext fun _ => (EtaleNhd.away hr).point_hom _,
    fun i => congrArg (EtaleNhd.away hr).hom (hψ i)⟩

theorem exists_trait_lift (T : Trait k) (u : A →ₐ[k] k) {z : ι → T.O} (hz : ∀ i, T.special (z i) = u (x i)) :
    ∃ ψ : A →ₐ[k] T.O, T.special.comp ψ = u ∧ ∀ i, ψ (x i) = z i := by
  obtain ⟨N, ψ, rfl, hψ⟩ := h.exists_etaleNhd u T.special hz
  obtain ⟨σ, h₁, h₂⟩ := exists_section T.K N
  exact ⟨σ.comp ψ, by rw [← h₂]; rfl, fun i => (congrArg σ (hψ i)).trans congr($h₁ (z i))⟩

theorem algebraicIndependent [Nontrivial A] : AlgebraicIndependent k x := by
  algebraize [(aeval (R := k) x).toRingHom]
  have : Algebra.Etale (MvPolynomial ι k) A := h
  exact FaithfulSMul.algebraMap_injective (MvPolynomial ι k) A

variable [IsDomain A]

theorem isAlgebraic : letI := (aeval (R := k) x).toRingHom.toAlgebra; Algebra.IsAlgebraic (MvPolynomial ι k) A := by
  algebraize [(aeval (R := k) x).toRingHom]
  have : Algebra.Etale (MvPolynomial ι k) A := h
  let := FractionRing.liftAlgebra (MvPolynomial ι k) (FractionRing A)
  have := Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (FractionRing A)
  have := Algebra.EssFiniteType.of_comp (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (FractionRing A)
  have := Algebra.FormallyUnramified.finite_of_free (FractionRing (MvPolynomial ι k)) (FractionRing A)
  exact (IsFractionRing.isAlgebraic_iff' (MvPolynomial ι k) A (FractionRing A)).2
    ((IsFractionRing.comap_isAlgebraic_iff (K := FractionRing (MvPolynomial ι k))).2 inferInstance)

theorem injective_iff {η : A →ₐ[k] B} : Function.Injective η ↔ AlgebraicIndependent k fun i => η (x i) := by
  refine ⟨h.algebraicIndependent.map', fun hη => (injective_iff_map_eq_zero η).2 fun a ha => by_contra fun h₀ => ?_⟩
  algebraize [(aeval (R := k) x).toRingHom]
  obtain ⟨p, hp, b, e⟩ := (h.isAlgebraic.1 a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero h₀)
  refine hp (hη.eq_zero_of_aeval_eq_zero p ?_)
  rw [← comp_aeval_apply, show aeval x p = _ from e, map_mul, ha, zero_mul]

theorem isTranscendenceBasis_iff [IsDomain B] {η : A →ₐ[k] B} :
    IsTranscendenceBasis k (fun i => η (x i)) ↔ Function.Injective η ∧ Algebra.IsAlgebraic η.range B := by
  refine ⟨fun hη => ⟨h.injective_iff.2 hη.1, ⟨fun b => (hη.isAlgebraic.1 b).tower_top_of_subalgebra_le
    (Algebra.adjoin_le (S := η.range) (Set.range_subset_iff.2 fun i => ⟨x i, rfl⟩))⟩⟩, fun ⟨hη, _⟩ => ?_⟩
  have : IsTranscendenceBasis k x := by
    algebraize [(aeval (R := k) x).toRingHom]
    have : Algebra.Etale (MvPolynomial ι k) A := h
    have := h.isAlgebraic
    convert (IsTranscendenceBasis.mvPolynomial ι k).algebraMap_comp (A := A)
    exact funext fun i => (aeval_X x i).symm
  exact ((AlgEquiv.ofInjective η hη).isTranscendenceBasis this).algebraMap_comp (A := B)

end Hurwitz.IsCoordinates
end MainClauses.AnabelianReciprocity.Forms.Moduli
