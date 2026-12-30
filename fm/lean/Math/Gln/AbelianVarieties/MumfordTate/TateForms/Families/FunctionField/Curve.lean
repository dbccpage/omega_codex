import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.PrimitiveElement
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.IntegralScaling
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.CurveCoordinateBounds

open Complex Matrix IntermediateField
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem coordinate_mem_polynomial_ring (i : Fin n) : yy Φ i ∈ Pol Φ K := Subring.subset_closure (.inr ⟨i, rfl⟩)
theorem denominator_mem_polynomial_ring (h : Std Φ K l) : bd Φ ∈ Pol Φ K := by
  obtain ⟨D, e, -⟩ := bd_pol h
  exact pol_range (Φ := Φ) (K := K) ▸ ⟨_, e⟩
theorem denominator_inv_mem_regularSubring : (bd Φ)⁻¹ ∈ RegK Φ K := Subring.subset_closure (.inr (by simp))
theorem denominator_mul_inv_eq_one_regular (h : Std Φ K l) :
    (⟨_, pol_le (denominator_mem_polynomial_ring h)⟩ : RegK Φ K) * ⟨_, denominator_inv_mem_regularSubring⟩ = 1 :=
  Subtype.ext (funext fun τ => mul_inv_cancel₀ (bd_ne h.fam τ))

theorem isIntegral_map_of_subring_compatible {A T R' : Type} [CommRing A] [CommRing T] [CommRing R'] [Algebra R' T]
    {R S : Subring A} (hle : R ≤ S) (φ : S →+* T) (ψ : R →+* R')
    (hψ : ∀ r, algebraMap R' T (ψ r) = φ (Subring.inclusion hle r)) {x : A} (hx : x ∈ S)
    (hi : IsIntegral R x) : IsIntegral R' (φ ⟨x, hx⟩) := by
  obtain ⟨q, hq, he⟩ := hi
  refine ⟨q.map ψ, hq.map ψ, ?_⟩
  rw [Polynomial.eval₂_map, show (algebraMap R' T).comp ψ = φ.comp (Subring.inclusion hle) from
    RingHom.ext hψ, ← Polynomial.hom_eval₂]
  have h0 : q.eval₂ (Subring.inclusion hle) ⟨x, hx⟩ = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ q (Subring.inclusion hle) S.subtype ⟨x, hx⟩
    exact h1.trans he
  rw [h0, map_zero]

theorem coe_aeval_adjoinSimple_gen₂ {p : ℕ} [Fact p.Prime] (x₁ : ℂ_[p]) (q : Polynomial ℤ) :
    ((Polynomial.aeval (AdjoinSimple.gen ℚ x₁) q : ℚ⟮x₁⟯) : ℂ_[p]) = Polynomial.aeval x₁ q := by
  have h1 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℚ⟮x₁⟯ ℂ_[p]) (AdjoinSimple.gen ℚ x₁) q
  rw [IsScalarTower.coe_toAlgHom', AdjoinSimple.algebraMap_gen] at h1
  exact h1.symm

theorem fractionRing_adjoinSimple_of_transcendental {p : ℕ} [Fact p.Prime] (x₁ : ℂ_[p]) (hx : Transcendental ℚ x₁) :
    letI : Algebra (Polynomial ℤ) ℚ⟮x₁⟯ := (Polynomial.aeval (AdjoinSimple.gen ℚ x₁)).toRingHom.toAlgebra
    IsFractionRing (Polynomial ℤ) ℚ⟮x₁⟯ := by
  letI : Algebra (Polynomial ℤ) ℚ⟮x₁⟯ := (Polynomial.aeval (AdjoinSimple.gen ℚ x₁)).toRingHom.toAlgebra
  have hco : ∀ q : Polynomial ℤ, ((algebraMap (Polynomial ℤ) ℚ⟮x₁⟯ q : ℚ⟮x₁⟯) : ℂ_[p]) =
      Polynomial.aeval x₁ q := coe_aeval_adjoinSimple_gen₂ x₁
  have hinj : Function.Injective (algebraMap (Polynomial ℤ) ℚ⟮x₁⟯) := by
    intro a b hab
    have h2 : Polynomial.aeval x₁ a = Polynomial.aeval x₁ b := by rw [← hco, ← hco, hab]
    have ht : Transcendental ℤ x₁ := hx.restrictScalars (R := ℤ) (fun a b h => Int.cast_injective h)
    exact (transcendental_iff_injective.mp ht) h2
  haveI : FaithfulSMul (Polynomial ℤ) ℚ⟮x₁⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  refine IsFractionRing.of_field (R := Polynomial ℤ) (K := ℚ⟮x₁⟯) fun z => ?_
  obtain ⟨r, t, hrt⟩ := (mem_adjoin_simple_iff (F := ℚ) (α := x₁) z.1).1 z.2
  obtain ⟨b, hb, hbr⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) r
  obtain ⟨c, hc, hct⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) t
  have e1 : Polynomial.aeval x₁ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) r) =
      (b : ℂ_[p]) * Polynomial.aeval x₁ r := by
    rw [← Polynomial.aeval_map_algebraMap (A := ℚ), hbr, Algebra.smul_def, map_mul]
    simp
  have e2 : Polynomial.aeval x₁ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) t) =
      (c : ℂ_[p]) * Polynomial.aeval x₁ t := by
    rw [← Polynomial.aeval_map_algebraMap (A := ℚ), hct, Algebra.smul_def, map_mul]
    simp
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) r * Polynomial.C c,
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) t * Polynomial.C b, Subtype.ext ?_⟩
  have hbc : (b : ℂ_[p]) * c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hb))
    (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hc))
  rw [IntermediateField.coe_div, hco, hco, hrt, map_mul, map_mul, e1, e2, Polynomial.aeval_C,
    Polynomial.aeval_C, eq_intCast, eq_intCast,
    show (b : ℂ_[p]) * Polynomial.aeval x₁ r * c = Polynomial.aeval x₁ r * (b * c) by ring,
    show (c : ℂ_[p]) * Polynomial.aeval x₁ t * b = Polynomial.aeval x₁ t * (b * c) by ring,
    mul_div_mul_right _ _ hbc]

set_option maxHeartbeats 1000000 in
theorem functionFieldCurve_holds : CurveProperty := by
  unfold CurveProperty AllF
  intro K₀ n g l _ Φ K hF hK hfin _ p _ φ₀ x₁ L hx hL hφ₀
  haveI := hfin
  haveI := hL
  have hS : Std Φ K l := ⟨hF, hK, hfin⟩
  letI iF : Algebra (Polynomial ℤ) ℚ⟮x₁⟯ := (Polynomial.aeval (AdjoinSimple.gen ℚ x₁)).toRingHom.toAlgebra
  haveI : IsFractionRing (Polynomial ℤ) ℚ⟮x₁⟯ := fractionRing_adjoinSimple_of_transcendental x₁ hx
  letI iL : Algebra (Polynomial ℤ) L := ((algebraMap ℚ⟮x₁⟯ L).comp (algebraMap (Polynomial ℤ) ℚ⟮x₁⟯)).toAlgebra
  haveI : IsScalarTower (Polynomial ℤ) ℚ⟮x₁⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI iC : Algebra (Polynomial ℤ) ℂ_[p] := ((algebraMap L ℂ_[p]).comp (algebraMap (Polynomial ℤ) L)).toAlgebra
  haveI : IsScalarTower (Polynomial ℤ) L ℂ_[p] := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hy0⟩ : ∃ y : Fin n → L, ∀ i, (y i : ℂ_[p]) = φ₀ ⟨yy Φ i, pol_le (coordinate_mem_polynomial_ring i)⟩ :=
    ⟨fun i => ⟨_, hφ₀ _⟩, fun i => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : L, (e : ℂ_[p]) = φ₀ ⟨_, denominator_inv_mem_regularSubring⟩ := ⟨⟨_, hφ₀ _⟩, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : L, (B : ℂ_[p]) = φ₀ ⟨_, pol_le (denominator_mem_polynomial_ring hS)⟩ := ⟨⟨_, hφ₀ _⟩, rfl⟩
  have hBe : B * e = 1 := Subtype.ext (by
    rw [IntermediateField.coe_mul, hB, he, ← map_mul, denominator_mul_inv_eq_one_regular hS, map_one, IntermediateField.coe_one])
  obtain ⟨u₀, u, C, ω, hu, hy, hmain⟩ := exists_repr_polynomial_degree_coeff_le (F := ℚ⟮x₁⟯) (L := L) y e (cc Φ ^ 2 + 1)
  refine ⟨u, C, ω, hu, ?_⟩
  intro N X φ s f w hφ hSz hw i
  obtain ⟨h, hh, hint, hbd⟩ := hSz
  have hφ' : ∀ r : RegK Φ K, φ (Subring.inclusion X.le r) = φ₀ r := fun r => by rw [← hφ]; rfl
  have hφy : ∀ i, φ (X.y i) = (y i : ℂ_[p]) := fun i => by
    rw [hy0]; exact hφ' ⟨yy Φ i, pol_le (coordinate_mem_polynomial_ring i)⟩
  obtain ⟨η, hηd⟩ : ∃ η : L, η = B ^ s * w := ⟨_, rfl⟩
  have hhX : h = ⟨bd Φ, X.le (pol_le (denominator_mem_polynomial_ring hS))⟩ ^ s * f := Subtype.ext (by rw [hh]; simp)
  have hη : φ h = (η : ℂ_[p]) := by
    rw [hhX, map_mul, map_pow, hw, hηd, IntermediateField.coe_mul, IntermediateField.coe_pow, hB]
    rw [← hφ' ⟨bd Φ, pol_le (denominator_mem_polynomial_ring hS)⟩]
    rfl
  have hew : η * e ^ s = w := by
    rw [hηd, show B ^ s * w * e ^ s = (B * e) ^ s * w by ring, hBe, one_pow, one_mul]
  have hbound : ∀ ι : L →+* ℂ, ‖ι η‖ ≤ (2 + ‖fun i => ι (y i)‖) ^ ((cc Φ ^ 2 + 1) * s) := by
    intro ι
    haveI : FaithfulSMul L (integralClosure L ℂ_[p]) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap L (integralClosure L ℂ_[p])).injective
    obtain ⟨ψ, -, hψ⟩ := hom_ext (R := L) (S := integralClosure L ℂ_[p]) ι ι.injective
    have hmem : ∀ x : X.S, φ x ∈ integralClosure L ℂ_[p] := fun x => by
      rw [mem_integralClosure_iff]
      exact isIntegral_map_of_subring_compatible X.le φ (φ₀.codRestrict L hφ₀) (fun r => (hφ' r).symm) x.2 (X.int x.1 x.2)
    have key : ∀ (x : X.S) (z : L), φ x = z → (ψ.comp (φ.codRestrict _ hmem)) x = ι z :=
      fun x z hz => by rw [← hψ z]; exact congrArg ψ (Subtype.ext hz)
    have h2 : (fun i => (ψ.comp (φ.codRestrict _ hmem)) (X.y i)) = fun i => ι (y i) :=
      funext fun i => key _ _ (hφy i)
    calc ‖ι η‖ = ‖(ψ.comp (φ.codRestrict _ hmem)) h‖ := by rw [key h η hη]
      _ ≤ _ := hbd _
      _ = _ := by rw [h2]
  have hint' : IsIntegral (Polynomial ℤ) (algebraMap (Polynomial ℤ) L u₀ ^ ((cc Φ ^ 2 + 1) * s) * η) := by
    have hPS : Pol Φ K ≤ X.S := (pol_le (Φ := Φ) (K := K)).trans X.le
    letI := polAlg hPS
    haveI : IsDomain X.S := isDomain_of_le_analyticSubring hF (X.an' hF)
    haveI : FaithfulSMul (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) X.S := polynomialAlgebra_faithful hF hPS
    haveI : Algebra.IsAlgebraic (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) X.S :=
      polAlg_alg hS hPS fun f hf => X.int f hf
    have hXy : ∀ i, algebraMap (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) X.S (MvPolynomial.X i) = X.y i :=
      fun i => Subtype.ext (MvPolynomial.eval₂_X _ _ _)
    have hh' : IsIntegral (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) h := (polAlg_int hPS h).2 hint
    have hM : ∀ φ' : X.S →+* ℂ, ‖φ' h‖ ≤ (2 + ‖fun i => φ' (algebraMap (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1))
        X.S (MvPolynomial.X i))‖) ^ ((cc Φ ^ 2 + 1) * s) := by
      intro φ'; simp only [hXy]; exact hbd φ'
    have hy' : ∀ i, IsIntegral (Polynomial ℤ) (algebraMap (Polynomial ℤ) ℂ_[p] u₀ *
        φ (algebraMap (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) X.S (MvPolynomial.X i))) := by
      intro i
      have h3 := (hy i).algebraMap (B := ℂ_[p])
      rw [map_mul, ← IsScalarTower.algebraMap_apply, IntermediateField.algebraMap_apply] at h3
      rw [hXy, hφy]; exact h3
    have h4 := scale_int hh' hM φ (u := algebraMap (Polynomial ℤ) ℂ_[p] u₀) isIntegral_algebraMap hy'
    rw [hη] at h4
    refine (isIntegral_algebraMap_iff (A := L) (B := ℂ_[p])).1 ?_
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, IntermediateField.algebraMap_apply]
    exact h4
  obtain ⟨P, hP, hdeg, hco⟩ := hmain s η hint' hbound i
  refine ⟨P, ?_, hdeg, hco⟩
  rw [hew] at hP
  have h5 := congrArg (fun z : ℚ⟮x₁⟯ => (z : ℂ_[p])) hP
  simp only [IntermediateField.coe_mul, IntermediateField.coe_pow] at h5
  rw [← coe_aeval_adjoinSimple_gen₂ x₁ P, ← coe_aeval_adjoinSimple_gen₂ x₁ u]
  exact h5

end MumfordTateTateForms.LG
